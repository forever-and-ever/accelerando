/// Construct once per string. A rescan uses the same CPU features.
#[derive(Clone, Copy)]
pub struct Native(());

impl Native {
    #[inline]
    pub fn get() -> Option<Self> {
        use core::sync::atomic::{AtomicU8, Ordering};
        // No other state is published. Two threads may make the same decision.
        static NATIVE: AtomicU8 = AtomicU8::new(0);
        #[cold]
        fn detect() -> bool {
            let enabled = std::is_x86_feature_detected!("avx2")
                && std::is_x86_feature_detected!("bmi2")
                && std::is_x86_feature_detected!("avx512bw")
                && std::is_x86_feature_detected!("avx512vl");
            NATIVE.store(if enabled { 1 } else { 2 }, Ordering::Relaxed);
            enabled
        }
        match NATIVE.load(Ordering::Relaxed) {
            1 => {}
            0 if detect() => {}
            _ => return None,
        }
        Some(Self(()))
    }

    /// First byte requiring a JSON escape, or the slice length.
    #[inline(always)]
    pub fn first_escape(self, bytes: &[u8]) -> usize {
        if bytes.len() < 32 {
            let offset: usize;
            // SAFETY: Native witnesses CPU and OS support. The predicate
            // enables exactly this slice. Zero lanes supply a miss sentinel.
            unsafe {
                core::arch::asm!(
                    include_str!("short.S"),
                    in("rdx") bytes.as_ptr(), in("rcx") bytes.len(),
                    lateout("rax") offset, lateout("k1") _,
                    lateout("xmm16") _, lateout("xmm17") _, lateout("xmm18") _, lateout("xmm19") _,
                    options(pure,readonly,nostack,att_syntax,raw)
                );
            }
            return offset;
        }
        extern "C" {
            fn accelerando_json_prefix(bytes: *const u8, n: usize) -> usize;
        }
        // SAFETY: Native witnesses CPU and OS support. No padding or
        // alignment beyond the Rust slice contract is required.
        unsafe { accelerando_json_prefix(bytes.as_ptr(), bytes.len()) }
    }
}

core::arch::global_asm!(include_str!("scan.S"), options(att_syntax, raw));
