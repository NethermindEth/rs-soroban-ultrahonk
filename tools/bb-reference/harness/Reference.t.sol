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
        string memory json = vm.serializeString(root, "sumcheck", sumcheckJson(p, t));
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
