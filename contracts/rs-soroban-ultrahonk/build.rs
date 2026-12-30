//! Sets the Wasm stack to 128 KiB instead of the linker's 1 MiB default. The host charges
//! for the whole initial linear memory on every call. The stack sits below the data, so an
//! overflow traps instead of overwriting it.

/// Stack size in bytes for the contract's Wasm build.
const WASM_STACK_BYTES: u32 = 128 * 1024;

fn main() {
    if std::env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("wasm32") {
        println!("cargo:rustc-link-arg-cdylib=-zstack-size={WASM_STACK_BYTES}");
    }
}
