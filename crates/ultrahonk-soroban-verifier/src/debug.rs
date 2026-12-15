/// Prints its arguments when both `trace` and `std` are enabled, and expands to nothing otherwise.
#[macro_export]
macro_rules! trace {
    ($($arg:tt)*) => {
        #[cfg(all(feature = "trace", feature = "std"))]
        {
            println!($($arg)*);
        }
    };
}

/// Zero-allocation Display wrapper for formatting byte slices as lower-case hex.
pub struct Hex<'a>(pub &'a [u8]);

impl core::fmt::Display for Hex<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        for &b in self.0 {
            write!(f, "{:02x}", b)?;
        }
        Ok(())
    }
}
