// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.27;

import "../src/HonkVerifier.sol";
import {vm, toWords, metaJson} from "./Common.sol";

/// Runs bb's generated non-ZK verifier on one proof and writes its intermediate
/// values to `out/reference.json`.
///
/// The generated verifier is not edited. bb keeps most of these values in
/// local variables, so this contract inherits the verifier and calls the same
/// internal functions `verify` and `verifySumcheck` call, in the same order,
/// to see each result.
contract ReferenceTest is HonkVerifier {
    using FrLib for Fr;

    function testDumpReference() external {
        bytes memory proof = vm.readFileBinary("in/proof");
        bytes32[] memory publicInputs = toWords(vm.readFileBinary("in/public_inputs"));

        require(this.verify(proof, publicInputs), "bb's verifier rejected the proof");
        this.dump(proof, publicInputs);
    }

    function dump(bytes calldata proof, bytes32[] calldata publicInputs) external {
        Honk.Proof memory p = TranscriptLib.loadProof(proof, $LOG_N);
        Transcript memory t = TranscriptLib.generateTranscript(p, publicInputs, $VK_HASH, $NUM_PUBLIC_INPUTS, $LOG_N);
        t.relationParameters.publicInputsDelta = computePublicInputDelta(
            publicInputs, p.pairingPointObject, t.relationParameters.beta, t.relationParameters.gamma, 5
        );

        string memory root = "reference";
        vm.serializeString(root, "meta", metaJson("evm-no-zk", $LOG_N, $NUM_PUBLIC_INPUTS, $VK_HASH, proof));
        vm.serializeString(root, "challenges", challengesJson(t));
        vm.serializeBytes32(root, "publicInputsDelta", b32(t.relationParameters.publicInputsDelta));
        vm.serializeString(root, "sumcheck", sumcheckJson(p, t));
        string memory json =
            vm.serializeString(root, "shplemini", shpleminiJson(opening(p, loadVerificationKey(), t)));
        vm.writeJson(json, "out/reference.json");
    }

    function challengesJson(Transcript memory t) internal returns (string memory json) {
        string memory key = "challenges";
        vm.serializeBytes32(key, "eta", b32(t.relationParameters.eta));
        vm.serializeBytes32(key, "romLogupGamma", b32(t.relationParameters.romLogupGamma));
        vm.serializeBytes32(key, "beta", b32(t.relationParameters.beta));
        vm.serializeBytes32(key, "gamma", b32(t.relationParameters.gamma));

        bytes32[] memory alphas = new bytes32[](NUMBER_OF_ALPHAS);
        for (uint256 i = 0; i < NUMBER_OF_ALPHAS; i++) {
            alphas[i] = b32(t.alphas[i]);
        }
        vm.serializeBytes32(key, "alphas", alphas);

        vm.serializeBytes32(key, "gateChallenges", firstLogN(t.gateChallenges));
        vm.serializeBytes32(key, "sumCheckUChallenges", firstLogN(t.sumCheckUChallenges));
        vm.serializeBytes32(key, "rho", b32(t.rho));
        vm.serializeBytes32(key, "geminiR", b32(t.geminiR));
        vm.serializeBytes32(key, "shplonkNu", b32(t.shplonkNu));
        json = vm.serializeBytes32(key, "shplonkZ", b32(t.shplonkZ));
    }

    /// Repeats the steps of `verifySumcheck` and records the values bb keeps
    /// only in local variables.
    function sumcheckJson(Honk.Proof memory p, Transcript memory t) internal returns (string memory json) {
        // roundTargets[i] is the target round i is checked against; the last
        // entry is the one the batched relation sum must equal.
        bytes32[] memory roundTargets = new bytes32[]($LOG_N + 1);
        Fr roundTarget;
        Fr powPartialEvaluation = ONE;
        for (uint256 round = 0; round < $LOG_N; ++round) {
            roundTargets[round] = b32(roundTarget);
            require(checkSum(p.sumcheckUnivariates[round], roundTarget), "round check failed");
            Fr roundChallenge = t.sumCheckUChallenges[round];
            roundTarget = computeNextTargetSum(p.sumcheckUnivariates[round], roundChallenge);
            powPartialEvaluation = partiallyEvaluatePOW(t.gateChallenges[round], powPartialEvaluation, roundChallenge);
        }
        roundTargets[$LOG_N] = b32(roundTarget);

        Fr[NUMBER_OF_SUBRELATIONS] memory evaluations =
            subrelations(p.sumcheckEvaluations, t.relationParameters, powPartialEvaluation);
        Fr grandHonkRelationSum = RelationsLib.scaleAndBatchSubrelations(evaluations, t.alphas);

        // bb's accumulateRelationEvaluations returns only the batched sum. The
        // 31 values written here must batch to the same number, which ties
        // them to bb's code, and that number must be the final round target.
        require(
            grandHonkRelationSum
                == RelationsLib.accumulateRelationEvaluations(
                    p.sumcheckEvaluations, t.relationParameters, t.alphas, powPartialEvaluation
                ),
            "subrelation values do not batch to bb's relation sum"
        );
        require(grandHonkRelationSum == roundTarget, "relation sum is not the final round target");

        string memory key = "sumcheck";
        vm.serializeBytes32(key, "roundTargets", roundTargets);
        vm.serializeBytes32(key, "powPartialEvaluation", b32(powPartialEvaluation));
        bytes32[] memory values = new bytes32[](NUMBER_OF_SUBRELATIONS);
        for (uint256 i = 0; i < NUMBER_OF_SUBRELATIONS; i++) {
            values[i] = b32(evaluations[i]);
        }
        vm.serializeBytes32(key, "subrelations", values);
        json = vm.serializeBytes32(key, "grandHonkRelationSum", b32(grandHonkRelationSum));
    }

    /// The relation calls of `RelationsLib.accumulateRelationEvaluations`, in
    /// bb's order and without its final batching step. bb's function returns
    /// only the batched sum, so the calls are repeated here to keep the 31
    /// values.
    function subrelations(
        Fr[NUMBER_OF_ENTITIES] memory purportedEvaluations,
        Honk.RelationParameters memory rp,
        Fr powPartialEval
    ) internal pure returns (Fr[NUMBER_OF_SUBRELATIONS] memory evaluations) {
        RelationsLib.accumulateArithmeticRelation(purportedEvaluations, evaluations, powPartialEval);
        RelationsLib.accumulatePermutationRelation(purportedEvaluations, rp, evaluations, powPartialEval);
        RelationsLib.accumulateLogDerivativeLookupRelation(purportedEvaluations, rp, evaluations, powPartialEval);
        RelationsLib.accumulateDeltaRangeRelation(purportedEvaluations, evaluations, powPartialEval);
        RelationsLib.accumulateEllipticRelation(purportedEvaluations, evaluations, powPartialEval);
        RelationsLib.accumulateMemoryRelation(purportedEvaluations, rp, evaluations, powPartialEval);
        RelationsLib.accumulateRomLogupRelation(purportedEvaluations, rp, evaluations, powPartialEval);
        RelationsLib.accumulateNnfRelation(purportedEvaluations, evaluations, powPartialEval);
        RelationsLib.accumulatePoseidonExternalRelation(purportedEvaluations, evaluations, powPartialEval);
        RelationsLib.accumulatePoseidonInternalRelation(purportedEvaluations, evaluations, powPartialEval);
    }

    /// What `verifyShplemini` computes on the way to the pairing check.
    struct Opening {
        Fr[] powersOfEvaluationChallenge;
        Fr unshiftedScalar;
        Fr shiftedScalar;
        Fr batchedEvaluation;
        Fr[] foldPosEvaluations;
        Fr constantTermAccumulator;
        Fr[] scalars;
        Honk.G1Point[] commitments;
        Honk.G1Point P0BeforeFold;
        Honk.G1Point P1BeforeFold;
        bool pairingPointsDefault;
        Fr recursionSeparator;
        Honk.G1Point P0Other;
        Honk.G1Point P1Other;
        Honk.G1Point P0;
        Honk.G1Point P1;
    }

    /// The body of bb's `verifyShplemini`, copied from the verifier bb 6.1.0
    /// generates (Copyright Aztec Labs, Apache-2.0), with its block comments
    /// removed. bb's function ends by computing the pairing points and returning
    /// the pairing result. This copy stops before that and hands everything it
    /// computed to `foldAndPair`, because bb keeps all of it in local variables.
    function opening(Honk.Proof memory proof, Honk.VerificationKey memory vk, Transcript memory tp)
        internal
        view
        returns (Opening memory o)
    {
        CommitmentSchemeLib.ShpleminiIntermediates memory mem; // stack

        // - Compute vector (r, r², ... , r²⁽ⁿ⁻¹⁾), where n = log_circuit_size
        Fr[] memory powers_of_evaluation_challenge = CommitmentSchemeLib.computeSquares(tp.geminiR, $LOG_N);

        // Arrays hold values that will be linearly combined for the gemini and shplonk batch openings
        Fr[] memory scalars = new Fr[](NUMBER_UNSHIFTED + $LOG_N + 2);
        Honk.G1Point[] memory commitments = new Honk.G1Point[](NUMBER_UNSHIFTED + $LOG_N + 2);

        mem.posInvertedDenominator = (tp.shplonkZ - powers_of_evaluation_challenge[0]).invert();
        mem.negInvertedDenominator = (tp.shplonkZ + powers_of_evaluation_challenge[0]).invert();

        mem.unshiftedScalar = mem.posInvertedDenominator + (tp.shplonkNu * mem.negInvertedDenominator);
        mem.shiftedScalar =
            tp.geminiR.invert() * (mem.posInvertedDenominator - (tp.shplonkNu * mem.negInvertedDenominator));

        scalars[0] = ONE;
        commitments[0] = proof.shplonkQ;

        mem.batchingChallenge = ONE;
        mem.batchedEvaluation = ZERO;

        mem.unshiftedScalarNeg = mem.unshiftedScalar.neg();
        mem.shiftedScalarNeg = mem.shiftedScalar.neg();
        for (uint256 i = 1; i <= NUMBER_UNSHIFTED; ++i) {
            scalars[i] = mem.unshiftedScalarNeg * mem.batchingChallenge;
            mem.batchedEvaluation = mem.batchedEvaluation + (proof.sumcheckEvaluations[i - 1] * mem.batchingChallenge);
            mem.batchingChallenge = mem.batchingChallenge * tp.rho;
        }
        // g commitments are accumulated at r
        // For each of the to be shifted commitments perform the shift in place by
        // adding to the unshifted value.
        // We do so, as the values are to be used in batchMul later, and as
        // `a * c + b * c = (a + b) * c` this will allow us to reduce memory and compute.
        // Applied to w1, w2, w3, w4 and zPerm
        for (uint256 i = 0; i < NUMBER_TO_BE_SHIFTED; ++i) {
            uint256 scalarOff = i + SHIFTED_COMMITMENTS_START;
            uint256 evaluationOff = i + NUMBER_UNSHIFTED;

            scalars[scalarOff] = scalars[scalarOff] + (mem.shiftedScalarNeg * mem.batchingChallenge);
            mem.batchedEvaluation =
                mem.batchedEvaluation + (proof.sumcheckEvaluations[evaluationOff] * mem.batchingChallenge);
            mem.batchingChallenge = mem.batchingChallenge * tp.rho;
        }

        commitments[1] = vk.s1;
        commitments[2] = vk.s2;
        commitments[3] = vk.s3;
        commitments[4] = vk.s4;
        commitments[5] = vk.id1;
        commitments[6] = vk.id2;
        commitments[7] = vk.id3;
        commitments[8] = vk.id4;
        commitments[9] = vk.lagrangeFirst;
        commitments[10] = vk.lagrangeLast;
        commitments[11] = vk.qLookup;
        commitments[12] = vk.t1;
        commitments[13] = vk.t2;
        commitments[14] = vk.t3;
        commitments[15] = vk.t4;
        commitments[16] = vk.qm;
        commitments[17] = vk.qr;
        commitments[18] = vk.qo;
        commitments[19] = vk.qc;
        commitments[20] = vk.ql;
        commitments[21] = vk.q4;
        commitments[22] = vk.qArith;
        commitments[23] = vk.qDeltaRange;
        commitments[24] = vk.qElliptic;
        commitments[25] = vk.qMemory;
        commitments[26] = vk.qNnf;
        commitments[27] = vk.qPoseidon2External;
        commitments[28] = vk.qPoseidon2Internal;

        // Accumulate proof points
        commitments[29] = proof.w1;
        commitments[30] = proof.w2;
        commitments[31] = proof.w3;
        commitments[32] = proof.w4;
        commitments[33] = proof.zPerm;
        commitments[34] = proof.lookupInverses;
        commitments[35] = proof.lookupReadCounts;
        commitments[36] = proof.lookupReadTags;


        // Compute the evaluations Aₗ(r^{2ˡ}) for l = 0, ..., $LOG_N - 1
        Fr[] memory foldPosEvaluations = CommitmentSchemeLib.computeFoldPosEvaluations(
            tp.sumCheckUChallenges,
            mem.batchedEvaluation,
            proof.geminiAEvaluations,
            powers_of_evaluation_challenge,
            $LOG_N
        );

        // Compute the Shplonk constant term contributions from A₀(±r)
        mem.constantTermAccumulator = foldPosEvaluations[0] * mem.posInvertedDenominator;
        mem.constantTermAccumulator =
            mem.constantTermAccumulator + (proof.geminiAEvaluations[0] * tp.shplonkNu * mem.negInvertedDenominator);

        mem.batchingChallenge = tp.shplonkNu.sqr();

        // Compute Shplonk constant term contributions from Aₗ(± r^{2ˡ}) for l = 1, ..., m-1;
        // Compute scalar multipliers for each fold commitment
        for (uint256 i = 0; i < $LOG_N - 1; ++i) {
            // Update inverted denominators
            mem.posInvertedDenominator = (tp.shplonkZ - powers_of_evaluation_challenge[i + 1]).invert();
            mem.negInvertedDenominator = (tp.shplonkZ + powers_of_evaluation_challenge[i + 1]).invert();

            // Compute the scalar multipliers for Aₗ(± r^{2ˡ}) and [Aₗ]
            mem.scalingFactorPos = mem.batchingChallenge * mem.posInvertedDenominator;
            mem.scalingFactorNeg = mem.batchingChallenge * tp.shplonkNu * mem.negInvertedDenominator;
            // [Aₗ] is multiplied by -v^{2l}/(z-r^{2^l}) - v^{2l+1} /(z+ r^{2^l})
            scalars[NUMBER_UNSHIFTED + 1 + i] = mem.scalingFactorNeg.neg() + mem.scalingFactorPos.neg();

            // Accumulate the const term contribution given by
            // v^{2l} * Aₗ(r^{2ˡ}) /(z-r^{2^l}) + v^{2l+1} * Aₗ(-r^{2ˡ}) /(z+ r^{2^l})
            Fr accumContribution = mem.scalingFactorNeg * proof.geminiAEvaluations[i + 1];

            accumContribution = accumContribution + mem.scalingFactorPos * foldPosEvaluations[i + 1];
            mem.constantTermAccumulator = mem.constantTermAccumulator + accumContribution;
            // Update the running power of v
            mem.batchingChallenge = mem.batchingChallenge * tp.shplonkNu * tp.shplonkNu;

            commitments[NUMBER_UNSHIFTED + 1 + i] = proof.geminiFoldComms[i];
        }

        // Finalize the batch opening claim
        commitments[NUMBER_UNSHIFTED + $LOG_N] = Honk.G1Point({x: 1, y: 2});
        scalars[NUMBER_UNSHIFTED + $LOG_N] = mem.constantTermAccumulator;

        commitments[NUMBER_UNSHIFTED + $LOG_N + 1] = proof.kzgQuotient;
        scalars[NUMBER_UNSHIFTED + $LOG_N + 1] = tp.shplonkZ; // evaluation challenge

        o.powersOfEvaluationChallenge = powers_of_evaluation_challenge;
        o.unshiftedScalar = mem.unshiftedScalar;
        o.shiftedScalar = mem.shiftedScalar;
        o.batchedEvaluation = mem.batchedEvaluation;
        o.foldPosEvaluations = foldPosEvaluations;
        o.constantTermAccumulator = mem.constantTermAccumulator;
        o.scalars = scalars;
        o.commitments = commitments;
        foldAndPair(o, proof.pairingPointObject, proof.kzgQuotient);
    }

    /// The end of bb's `verifyShplemini`: the MSM, the optional fold of the
    /// proof's own pairing points, and the pairing check. The quotient
    /// commitment is copied before it is negated, because bb negates it in
    /// place and the same point is the last entry of `commitments`.
    function foldAndPair(
        Opening memory o,
        Fr[PAIRING_POINTS_SIZE] memory pairingPointObject,
        Honk.G1Point memory kzgQuotient
    ) internal view {
        o.P0BeforeFold = batchMul(o.commitments, o.scalars);
        o.P1BeforeFold = negateInplace(Honk.G1Point({x: kzgQuotient.x, y: kzgQuotient.y}));
        o.P0 = o.P0BeforeFold;
        o.P1 = o.P1BeforeFold;

        o.pairingPointsDefault = arePairingPointsDefault(pairingPointObject);
        if (!o.pairingPointsDefault) {
            o.recursionSeparator = generateRecursionSeparator(pairingPointObject, o.P0BeforeFold, o.P1BeforeFold);
            (o.P0Other, o.P1Other) = convertPairingPointsToG1(pairingPointObject);
            rejectPointAtInfinity(o.P0Other);
            rejectPointAtInfinity(o.P1Other);
            o.P0 = mulWithSeperator(o.P0BeforeFold, o.P0Other, o.recursionSeparator);
            o.P1 = mulWithSeperator(o.P1BeforeFold, o.P1Other, o.recursionSeparator);
        }

        // bb's verify has already accepted this proof. Points computed from a
        // wrong scalar or commitment would not satisfy the same pairing check.
        require(pairing(o.P0, o.P1), "recomputed pairing points fail bb's pairing check");
    }

    function shpleminiJson(Opening memory o) internal returns (string memory json) {
        string memory key = "shplemini";
        vm.serializeBytes32(key, "powersOfEvaluationChallenge", words(o.powersOfEvaluationChallenge));
        vm.serializeBytes32(key, "unshiftedScalar", b32(o.unshiftedScalar));
        vm.serializeBytes32(key, "shiftedScalar", b32(o.shiftedScalar));
        vm.serializeBytes32(key, "batchedEvaluation", b32(o.batchedEvaluation));
        vm.serializeBytes32(key, "foldPosEvaluations", words(o.foldPosEvaluations));
        vm.serializeBytes32(key, "constantTermAccumulator", b32(o.constantTermAccumulator));
        vm.serializeBytes32(key, "scalars", words(o.scalars));
        bytes[] memory points = new bytes[](o.commitments.length);
        for (uint256 i = 0; i < points.length; i++) {
            points[i] = xy(o.commitments[i]);
        }
        vm.serializeBytes(key, "commitments", points);
        if (!o.pairingPointsDefault) {
            vm.serializeString(key, "fold", foldJson(o));
        }
        vm.serializeBool(key, "pairingPointsDefault", o.pairingPointsDefault);
        vm.serializeBytes(key, "P0", xy(o.P0));
        json = vm.serializeBytes(key, "P1", xy(o.P1));
    }

    /// Written only for a proof that carries pairing points of its own, which
    /// is the case when its circuit verifies another proof.
    function foldJson(Opening memory o) internal returns (string memory json) {
        string memory key = "fold";
        vm.serializeBytes(key, "P0BeforeFold", xy(o.P0BeforeFold));
        vm.serializeBytes(key, "P1BeforeFold", xy(o.P1BeforeFold));
        vm.serializeBytes(key, "P0Other", xy(o.P0Other));
        vm.serializeBytes(key, "P1Other", xy(o.P1Other));
        json = vm.serializeBytes32(key, "recursionSeparator", b32(o.recursionSeparator));
    }

    function words(Fr[] memory values) internal pure returns (bytes32[] memory out) {
        out = new bytes32[](values.length);
        for (uint256 i = 0; i < values.length; i++) {
            out[i] = b32(values[i]);
        }
    }

    /// A point as 64 bytes: x then y, each big-endian.
    function xy(Honk.G1Point memory point) internal pure returns (bytes memory) {
        return abi.encodePacked(point.x, point.y);
    }

    function firstLogN(Fr[CONST_PROOF_SIZE_LOG_N] memory values) internal view returns (bytes32[] memory out) {
        out = new bytes32[]($LOG_N);
        for (uint256 i = 0; i < $LOG_N; i++) {
            out[i] = b32(values[i]);
        }
    }

    function b32(Fr value) internal pure returns (bytes32) {
        return bytes32(Fr.unwrap(value));
    }
}
