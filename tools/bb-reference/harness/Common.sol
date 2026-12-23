// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.27;

/// The Foundry cheatcodes the harness uses. They are declared here, so the
/// tool does not need a forge-std checkout.
interface Vm {
    function envString(string calldata name) external view returns (string memory);
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function serializeBytes32(string calldata objectKey, string calldata valueKey, bytes32 value)
        external
        returns (string memory json);
    function serializeBytes32(string calldata objectKey, string calldata valueKey, bytes32[] calldata values)
        external
        returns (string memory json);
    function serializeUint(string calldata objectKey, string calldata valueKey, uint256 value)
        external
        returns (string memory json);
    function serializeString(string calldata objectKey, string calldata valueKey, string calldata value)
        external
        returns (string memory json);
    function serializeBytes(string calldata objectKey, string calldata valueKey, bytes calldata value)
        external
        returns (string memory json);
    function serializeBytes(string calldata objectKey, string calldata valueKey, bytes[] calldata values)
        external
        returns (string memory json);
    function serializeBool(string calldata objectKey, string calldata valueKey, bool value)
        external
        returns (string memory json);
    function writeJson(string calldata json, string calldata path) external;
}

Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

/// Splits a file of concatenated 32-byte values into words.
function toWords(bytes memory data) pure returns (bytes32[] memory words) {
    require(data.length % 32 == 0, "length is not a multiple of 32");
    words = new bytes32[](data.length / 32);
    for (uint256 i = 0; i < words.length; i++) {
        bytes32 word;
        assembly {
            word := mload(add(add(data, 0x20), mul(i, 0x20)))
        }
        words[i] = word;
    }
}

/// Builds the `meta` object, which records the inputs the values in the file
/// were computed from.
function metaJson(string memory flavour, uint256 logN, uint256 numPublicInputs, uint256 vkHash, bytes memory proof)
    returns (string memory json)
{
    string memory key = "meta";
    vm.serializeString(key, "circuit", vm.envString("REF_CIRCUIT"));
    vm.serializeString(key, "bbVersion", vm.envString("REF_BB_VERSION"));
    vm.serializeString(key, "flavour", flavour);
    vm.serializeUint(key, "logN", logN);
    vm.serializeUint(key, "numPublicInputs", numPublicInputs);
    vm.serializeBytes32(key, "vkHash", bytes32(vkHash));
    vm.serializeBytes32(key, "proofSha256", sha256(proof));
    vm.serializeBytes32(key, "vkSha256", sha256(vm.readFileBinary("in/vk")));
    json = vm.serializeBytes32(key, "publicInputsSha256", sha256(vm.readFileBinary("in/public_inputs")));
}
