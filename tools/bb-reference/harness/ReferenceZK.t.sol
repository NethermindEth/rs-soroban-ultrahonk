// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.27;

import "../src/HonkVerifier.sol";
import {vm, toWords, metaJson} from "./Common.sol";

/// Runs bb's generated ZK verifier on one proof and writes its intermediate
/// values to `out/reference.json`.
///
/// The generated verifier is not edited. bb keeps most of these values in
/// local variables, so this contract inherits the verifier and calls the same
/// internal functions `verify` and `verifySumcheck` call, in the same order,
/// to see each result.
contract ReferenceZKTest is HonkVerifier {
    using FrLib for Fr;

    function testDumpReference() external {
        bytes memory proof = vm.readFileBinary("in/proof");
        bytes32[] memory publicInputs = toWords(vm.readFileBinary("in/public_inputs"));

        require(this.verify(proof, publicInputs), "bb's verifier rejected the proof");
        this.dump(proof, publicInputs);
    }

    function dump(bytes calldata proof, bytes32[] calldata publicInputs) external {
        Honk.ZKProof memory p = ZKTranscriptLib.loadProof(proof, $LOG_N);
        ZKTranscript memory t = ZKTranscriptLib.generateTranscript(p, publicInputs, $VK_HASH, $NUM_PUBLIC_INPUTS, $LOG_N);
        t.relationParameters.publicInputsDelta = computePublicInputDelta(
            publicInputs, p.pairingPointObject, t.relationParameters.beta, t.relationParameters.gamma, 5
        );

        string memory root = "reference";
        vm.serializeString(root, "meta", metaJson("evm", $LOG_N, $NUM_PUBLIC_INPUTS, $VK_HASH, proof));
        vm.serializeString(root, "challenges", challengesJson(t));
        vm.serializeBytes32(root, "publicInputsDelta", b32(t.relationParameters.publicInputsDelta));
        vm.serializeString(root, "sumcheck", sumcheckJson(p, t));
        string memory json =
            vm.serializeString(root, "shplemini", shpleminiJson(opening(p, loadVerificationKey(), t)));
        vm.writeJson(json, "out/reference.json");
    }

    function challengesJson(ZKTranscript memory t) internal returns (string memory json) {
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
        vm.serializeBytes32(key, "libraChallenge", b32(t.libraChallenge));
        vm.serializeBytes32(key, "sumCheckUChallenges", firstLogN(t.sumCheckUChallenges));
        vm.serializeBytes32(key, "rho", b32(t.rho));
        vm.serializeBytes32(key, "geminiR", b32(t.geminiR));
        vm.serializeBytes32(key, "shplonkNu", b32(t.shplonkNu));
        json = vm.serializeBytes32(key, "shplonkZ", b32(t.shplonkZ));
    }

    /// Repeats the steps of `verifySumcheck` and records the values bb keeps
    /// only in local variables.
    function sumcheckJson(Honk.ZKProof memory p, ZKTranscript memory t) internal returns (string memory json) {
        // roundTargets[i] is the target round i is checked against; the last
        // entry is the one the masked relation sum must equal.
        bytes32[] memory roundTargets = new bytes32[]($LOG_N + 1);
        Fr roundTargetSum = t.libraChallenge * p.libraSum;
        Fr powPartialEvaluation = ONE;
        for (uint256 round = 0; round < $LOG_N; ++round) {
            roundTargets[round] = b32(roundTargetSum);
            require(
                p.sumcheckUnivariates[round][0] + p.sumcheckUnivariates[round][1] == roundTargetSum,
                "round check failed"
            );
            Fr roundChallenge = t.sumCheckUChallenges[round];
            roundTargetSum = computeNextTargetSum(p.sumcheckUnivariates[round], roundChallenge);
            powPartialEvaluation = powPartialEvaluation * (ONE + roundChallenge * (t.gateChallenges[round] - ONE));
        }
        roundTargets[$LOG_N] = b32(roundTargetSum);

        // Index 0 of the ZK evaluations is the Gemini masking polynomial; the
        // relations use the 41 that follow.
        Fr[NUMBER_OF_ENTITIES] memory relationsEvaluations;
        for (uint256 i = 0; i < NUMBER_OF_ENTITIES; i++) {
            relationsEvaluations[i] = p.sumcheckEvaluations[i + NUM_MASKING_POLYNOMIALS];
        }
        Fr[NUMBER_OF_SUBRELATIONS] memory evaluations =
            subrelations(relationsEvaluations, t.relationParameters, powPartialEvaluation);
        Fr grandHonkRelationSum = RelationsLib.scaleAndBatchSubrelations(evaluations, t.alphas);

        // bb's accumulateRelationEvaluations returns only the batched sum. The
        // 31 values written here must batch to the same number, which ties
        // them to bb's code.
        require(
            grandHonkRelationSum
                == RelationsLib.accumulateRelationEvaluations(
                    relationsEvaluations, t.relationParameters, t.alphas, powPartialEvaluation
                ),
            "subrelation values do not batch to bb's relation sum"
        );

        // rowDisablingProduct is prod_{i >= 2} (1 - u_i). The row-disabling
        // polynomial that scales the relation sum is 1 - rowDisablingProduct.
        Fr rowDisablingProduct = ONE;
        for (uint256 i = 2; i < $LOG_N; i++) {
            rowDisablingProduct = rowDisablingProduct * (ONE - t.sumCheckUChallenges[i]);
        }
        Fr maskedRelationSum =
            grandHonkRelationSum * (ONE - rowDisablingProduct) + p.libraEvaluation * t.libraChallenge;
        require(maskedRelationSum == roundTargetSum, "masked relation sum is not the final round target");

        string memory key = "sumcheck";
        vm.serializeBytes32(key, "roundTargets", roundTargets);
        vm.serializeBytes32(key, "powPartialEvaluation", b32(powPartialEvaluation));
        bytes32[] memory values = new bytes32[](NUMBER_OF_SUBRELATIONS);
        for (uint256 i = 0; i < NUMBER_OF_SUBRELATIONS; i++) {
            values[i] = b32(evaluations[i]);
        }
        vm.serializeBytes32(key, "subrelations", values);
        vm.serializeBytes32(key, "grandHonkRelationSum", b32(grandHonkRelationSum));
        vm.serializeBytes32(key, "rowDisablingProduct", b32(rowDisablingProduct));
        json = vm.serializeBytes32(key, "maskedRelationSum", b32(maskedRelationSum));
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
        Fr[NUM_SMALL_IPA_OPENING_CLAIMS] denominators;
        Fr[NUM_SMALL_IPA_OPENING_CLAIMS] batchingScalars;
        Consistency consistency;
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
    function opening(Honk.ZKProof memory proof, Honk.VerificationKey memory vk, ZKTranscript memory tp)
        internal
        view
        returns (Opening memory o)
    {
        CommitmentSchemeLib.ShpleminiIntermediates memory mem; // stack

        // - Compute vector (r, r², ... , r²⁽ⁿ⁻¹⁾), where n = log_circuit_size
        Fr[] memory powers_of_evaluation_challenge = CommitmentSchemeLib.computeSquares(tp.geminiR, $LOG_N);
        // Arrays hold values that will be linearly combined for the gemini and shplonk batch openings
        Fr[] memory scalars = new Fr[]($MSMSize);
        Honk.G1Point[] memory commitments = new Honk.G1Point[]($MSMSize);

        mem.posInvertedDenominator = (tp.shplonkZ - powers_of_evaluation_challenge[0]).invert();
        mem.negInvertedDenominator = (tp.shplonkZ + powers_of_evaluation_challenge[0]).invert();

        mem.unshiftedScalar = mem.posInvertedDenominator + (tp.shplonkNu * mem.negInvertedDenominator);
        mem.shiftedScalar =
            tp.geminiR.invert() * (mem.posInvertedDenominator - (tp.shplonkNu * mem.negInvertedDenominator));

        scalars[0] = Fr.wrap(1);
        commitments[0] = proof.shplonkQ;

        // For ZK flavors: evaluations array is [gemini_masking_poly, qm, qc, ql, qr, ...]
        // Start batching challenge at 1, not rho, to match non-ZK pattern
        mem.batchingChallenge = Fr.wrap(1);
        mem.batchedEvaluation = Fr.wrap(0);

        mem.unshiftedScalarNeg = mem.unshiftedScalar.neg();
        mem.shiftedScalarNeg = mem.shiftedScalar.neg();

        // Process all NUMBER_UNSHIFTED_ZK evaluations (includes gemini_masking_poly at index 0)
        for (uint256 i = 1; i <= NUMBER_UNSHIFTED_ZK; ++i) {
            scalars[i] = mem.unshiftedScalarNeg * mem.batchingChallenge;
            mem.batchedEvaluation = mem.batchedEvaluation
                + (proof.sumcheckEvaluations[i - NUM_MASKING_POLYNOMIALS] * mem.batchingChallenge);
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
            uint256 evaluationOff = i + NUMBER_UNSHIFTED_ZK;

            scalars[scalarOff] = scalars[scalarOff] + (mem.shiftedScalarNeg * mem.batchingChallenge);
            mem.batchedEvaluation =
                mem.batchedEvaluation + (proof.sumcheckEvaluations[evaluationOff] * mem.batchingChallenge);
            mem.batchingChallenge = mem.batchingChallenge * tp.rho;
        }

        commitments[1] = proof.geminiMaskingPoly;

        commitments[2] = vk.s1;
        commitments[3] = vk.s2;
        commitments[4] = vk.s3;
        commitments[5] = vk.s4;
        commitments[6] = vk.id1;
        commitments[7] = vk.id2;
        commitments[8] = vk.id3;
        commitments[9] = vk.id4;
        commitments[10] = vk.lagrangeFirst;
        commitments[11] = vk.lagrangeLast;
        commitments[12] = vk.qLookup;
        commitments[13] = vk.t1;
        commitments[14] = vk.t2;
        commitments[15] = vk.t3;
        commitments[16] = vk.t4;
        commitments[17] = vk.qm;
        commitments[18] = vk.qr;
        commitments[19] = vk.qo;
        commitments[20] = vk.qc;
        commitments[21] = vk.ql;
        commitments[22] = vk.q4;
        commitments[23] = vk.qArith;
        commitments[24] = vk.qDeltaRange;
        commitments[25] = vk.qElliptic;
        commitments[26] = vk.qMemory;
        commitments[27] = vk.qNnf;
        commitments[28] = vk.qPoseidon2External;
        commitments[29] = vk.qPoseidon2Internal;

        // Accumulate proof points
        commitments[30] = proof.w1;
        commitments[31] = proof.w2;
        commitments[32] = proof.w3;
        commitments[33] = proof.w4;
        commitments[34] = proof.zPerm;
        commitments[35] = proof.lookupInverses;
        commitments[36] = proof.lookupReadCounts;
        commitments[37] = proof.lookupReadTags;


        // Add contributions from A₀(r) and A₀(-r) to constant_term_accumulator:
        // Compute the evaluations Aₗ(r^{2ˡ}) for l = 0, ..., $LOG_N - 1
        Fr[] memory foldPosEvaluations = CommitmentSchemeLib.computeFoldPosEvaluations(
            tp.sumCheckUChallenges,
            mem.batchedEvaluation,
            proof.geminiAEvaluations,
            powers_of_evaluation_challenge,
            $LOG_N
        );

        mem.constantTermAccumulator = foldPosEvaluations[0] * mem.posInvertedDenominator;
        mem.constantTermAccumulator =
            mem.constantTermAccumulator + (proof.geminiAEvaluations[0] * tp.shplonkNu * mem.negInvertedDenominator);

        mem.batchingChallenge = tp.shplonkNu.sqr();
        uint256 boundary = NUMBER_UNSHIFTED_ZK + 1;

        // Compute Shplonk constant term contributions from Aₗ(± r^{2ˡ}) for l = 1, ..., m-1;
        // Compute scalar multipliers for each fold commitment
        for (uint256 i = 0; i < $LOG_N - 1; ++i) {
            bool dummy_round = i >= ($LOG_N - 1);

            if (!dummy_round) {
                // Update inverted denominators
                mem.posInvertedDenominator = (tp.shplonkZ - powers_of_evaluation_challenge[i + 1]).invert();
                mem.negInvertedDenominator = (tp.shplonkZ + powers_of_evaluation_challenge[i + 1]).invert();

                // Compute the scalar multipliers for Aₗ(± r^{2ˡ}) and [Aₗ]
                mem.scalingFactorPos = mem.batchingChallenge * mem.posInvertedDenominator;
                mem.scalingFactorNeg = mem.batchingChallenge * tp.shplonkNu * mem.negInvertedDenominator;
                scalars[boundary + i] = mem.scalingFactorNeg.neg() + mem.scalingFactorPos.neg();

                // Accumulate the const term contribution given by
                // v^{2l} * Aₗ(r^{2ˡ}) /(z-r^{2^l}) + v^{2l+1} * Aₗ(-r^{2ˡ}) /(z+ r^{2^l})
                Fr accumContribution = mem.scalingFactorNeg * proof.geminiAEvaluations[i + 1];
                accumContribution = accumContribution + mem.scalingFactorPos * foldPosEvaluations[i + 1];
                mem.constantTermAccumulator = mem.constantTermAccumulator + accumContribution;
            }
            // Update the running power of v
            mem.batchingChallenge = mem.batchingChallenge * tp.shplonkNu * tp.shplonkNu;

            commitments[boundary + i] = proof.geminiFoldComms[i];
        }

        boundary += $LOG_N - 1;

        // Denominators 1/(z - point_i) for the five opening points {r, g*r, r, 1, r}.
        mem.denominators[0] = ONE.div(tp.shplonkZ - tp.geminiR);
        mem.denominators[1] = ONE.div(tp.shplonkZ - SUBGROUP_GENERATOR * tp.geminiR);
        mem.denominators[2] = mem.denominators[0];
        mem.denominators[SMALL_IPA_BOUNDARY_OPENING_IDX] = ONE.div(tp.shplonkZ - ONE);
        mem.denominators[NUM_SMALL_IPA_OPENING_CLAIMS - 1] = mem.denominators[0];

        // Iterate the opening claims in three segments — the inner loops can't be merged without an extra induction
        // variable, which pushes us into stack-too-deep.
        for (uint256 i = 0; i < SMALL_IPA_BOUNDARY_OPENING_IDX; i++) {
            Fr scalingFactor = mem.denominators[i] * mem.batchingChallenge;
            mem.batchingScalars[i] = scalingFactor.neg();
            mem.batchingChallenge = mem.batchingChallenge * tp.shplonkNu;
            mem.constantTermAccumulator = mem.constantTermAccumulator + scalingFactor * proof.libraPolyEvals[i];
        }

        // Boundary slot: claimed value is hardcoded 0, so no constantTermAccumulator contribution.
        {
            Fr scalingFactor = mem.denominators[SMALL_IPA_BOUNDARY_OPENING_IDX] * mem.batchingChallenge;
            mem.batchingScalars[SMALL_IPA_BOUNDARY_OPENING_IDX] = scalingFactor.neg();
            mem.batchingChallenge = mem.batchingChallenge * tp.shplonkNu;
        }

        for (uint256 i = SMALL_IPA_BOUNDARY_OPENING_IDX + 1; i < NUM_SMALL_IPA_OPENING_CLAIMS; i++) {
            Fr scalingFactor = mem.denominators[i] * mem.batchingChallenge;
            mem.batchingScalars[i] = scalingFactor.neg();
            mem.batchingChallenge = mem.batchingChallenge * tp.shplonkNu;
            mem.constantTermAccumulator = mem.constantTermAccumulator + scalingFactor * proof.libraPolyEvals[i - 1];
        }

        // Group per-claim batching scalars by commitment: [G], [A] (three openings), [Q].
        scalars[boundary] = mem.batchingScalars[0];
        scalars[boundary + 1] =
            mem.batchingScalars[1] + mem.batchingScalars[2] + mem.batchingScalars[SMALL_IPA_BOUNDARY_OPENING_IDX];
        scalars[boundary + 2] = mem.batchingScalars[NUM_SMALL_IPA_OPENING_CLAIMS - 1];

        for (uint256 i = 0; i < LIBRA_COMMITMENTS; i++) {
            commitments[boundary++] = proof.libraCommitments[i];
        }

        commitments[boundary] = Honk.G1Point({x: 1, y: 2});
        scalars[boundary++] = mem.constantTermAccumulator;

        commitments[boundary] = proof.kzgQuotient;
        scalars[boundary] = tp.shplonkZ; // evaluation challenge

        o.powersOfEvaluationChallenge = powers_of_evaluation_challenge;
        o.unshiftedScalar = mem.unshiftedScalar;
        o.shiftedScalar = mem.shiftedScalar;
        o.batchedEvaluation = mem.batchedEvaluation;
        o.foldPosEvaluations = foldPosEvaluations;
        o.constantTermAccumulator = mem.constantTermAccumulator;
        o.scalars = scalars;
        o.commitments = commitments;
        o.denominators = mem.denominators;
        o.batchingScalars = mem.batchingScalars;
        o.consistency =
            consistency(proof.libraPolyEvals, tp.geminiR, tp.sumCheckUChallenges, proof.libraEvaluation);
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

    /// What `checkEvalsConsistency` computes before it compares.
    struct Consistency {
        Fr vanishingPolyEval;
        Fr challengePolyEval;
        Fr lagrangeFirst;
        Fr lagrangeLast;
    }

    /// The body of bb's `checkEvalsConsistency`, copied from the same generated
    /// verifier. bb returns whether the difference is zero. This copy requires
    /// it and returns the values the difference is built from.
    function consistency(
        Fr[LIBRA_EVALUATIONS] memory libraPolyEvals,
        Fr geminiR,
        Fr[CONST_PROOF_SIZE_LOG_N] memory uChallenges,
        Fr libraEval
    ) internal view returns (Consistency memory c) {
        Fr one = Fr.wrap(1);
        Fr vanishingPolyEval = geminiR.pow(SUBGROUP_SIZE) - one;
        require(vanishingPolyEval != Fr.wrap(0), Errors.GeminiChallengeInSubgroup());

        SmallSubgroupIpaIntermediates memory mem;
        mem.challengePolyLagrange[0] = one;
        for (uint256 round = 0; round < $LOG_N; round++) {
            uint256 currIdx = 1 + LIBRA_UNIVARIATES_LENGTH * round;
            mem.challengePolyLagrange[currIdx] = one;
            for (uint256 idx = currIdx + 1; idx < currIdx + LIBRA_UNIVARIATES_LENGTH; idx++) {
                mem.challengePolyLagrange[idx] = mem.challengePolyLagrange[idx - 1] * uChallenges[round];
            }
        }

        mem.rootPower = one;
        mem.challengePolyEval = Fr.wrap(0);
        for (uint256 idx = 0; idx < SUBGROUP_SIZE; idx++) {
            mem.denominators[idx] = mem.rootPower * geminiR - one;
            mem.denominators[idx] = mem.denominators[idx].invert();
            mem.challengePolyEval = mem.challengePolyEval + mem.challengePolyLagrange[idx] * mem.denominators[idx];
            mem.rootPower = mem.rootPower * SUBGROUP_GENERATOR_INVERSE;
        }

        Fr numerator = vanishingPolyEval * Fr.wrap(SUBGROUP_SIZE).invert();
        mem.challengePolyEval = mem.challengePolyEval * numerator;
        mem.lagrangeFirst = mem.denominators[0] * numerator;
        mem.lagrangeLast = mem.denominators[SUBGROUP_SIZE - 1] * numerator;

        mem.diff = mem.lagrangeFirst * libraPolyEvals[2];

        mem.diff = mem.diff + (geminiR - SUBGROUP_GENERATOR_INVERSE)
            * (libraPolyEvals[1] - libraPolyEvals[2] - libraPolyEvals[0] * mem.challengePolyEval);
        mem.diff = mem.diff + mem.lagrangeLast * (libraPolyEvals[2] - libraEval) - vanishingPolyEval * libraPolyEvals[3];

        require(mem.diff == Fr.wrap(0), "consistency check failed");
        c.vanishingPolyEval = vanishingPolyEval;
        c.challengePolyEval = mem.challengePolyEval;
        c.lagrangeFirst = mem.lagrangeFirst;
        c.lagrangeLast = mem.lagrangeLast;
    }

    function consistencyJson(Consistency memory c) internal returns (string memory json) {
        string memory key = "consistency";
        vm.serializeBytes32(key, "vanishingPolyEval", b32(c.vanishingPolyEval));
        vm.serializeBytes32(key, "challengePolyEval", b32(c.challengePolyEval));
        vm.serializeBytes32(key, "lagrangeFirst", b32(c.lagrangeFirst));
        json = vm.serializeBytes32(key, "lagrangeLast", b32(c.lagrangeLast));
    }

    function shpleminiJson(Opening memory o) internal returns (string memory json) {
        string memory key = "shplemini";
        vm.serializeBytes32(key, "powersOfEvaluationChallenge", words(o.powersOfEvaluationChallenge));
        vm.serializeBytes32(key, "unshiftedScalar", b32(o.unshiftedScalar));
        vm.serializeBytes32(key, "shiftedScalar", b32(o.shiftedScalar));
        vm.serializeBytes32(key, "batchedEvaluation", b32(o.batchedEvaluation));
        vm.serializeBytes32(key, "foldPosEvaluations", words(o.foldPosEvaluations));
        vm.serializeBytes32(key, "constantTermAccumulator", b32(o.constantTermAccumulator));
        bytes32[] memory five = new bytes32[](NUM_SMALL_IPA_OPENING_CLAIMS);
        for (uint256 i = 0; i < NUM_SMALL_IPA_OPENING_CLAIMS; i++) {
            five[i] = b32(o.denominators[i]);
        }
        vm.serializeBytes32(key, "denominators", five);
        for (uint256 i = 0; i < NUM_SMALL_IPA_OPENING_CLAIMS; i++) {
            five[i] = b32(o.batchingScalars[i]);
        }
        vm.serializeBytes32(key, "batchingScalars", five);
        vm.serializeString(key, "consistency", consistencyJson(o.consistency));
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
