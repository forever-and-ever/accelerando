//! Hold high-byte volume fixed while varying burst length.
use std::ffi::{CString, c_char};
use std::hint::black_box;
use std::io::Write;
use std::path::Path;
use std::{slice, str};

unsafe extern "C" {
    fn prepare() -> i32;
    fn finish();
    fn tick();
    fn tock(tag: *const c_char);
    fn permute(indices: *mut u32, count: u32);
    fn pages(bytes: usize, large: bool) -> *mut u8;
    fn backing(p: *const u8) -> usize;
    fn release(p: *mut u8);
    fn linear(p: *const u8, n: usize) -> u64;
    fn one(p: *const u8, n: usize) -> u64;
    fn two(p: *const u8, n: usize) -> u64;
    fn four(p: *const u8, n: usize) -> u64;
    fn eight(p: *const u8, n: usize) -> u64;
    fn look(p: *const u8, n: usize) -> u64;
    fn prior_auto(p: *const u8, n: usize) -> u64;
    fn simdutf_validate_utf8(p: *const u8, n: usize) -> bool;
}

type Reader = unsafe extern "C" fn(*const u8, usize) -> u64;

enum Action {
    Xor(Reader),
    Check(fn(&[u8]) -> bool),
}

impl Action {
    #[inline(never)]
    fn read(&self, bytes: &[u8]) -> u64 {
        match self {
            Self::Xor(f) => {
                assert!(bytes.len().is_multiple_of(512));
                // SAFETY: assigned readers take any 512-byte multiple with AVX2.
                unsafe { f(bytes.as_ptr(), bytes.len()) }
            }
            Self::Check(f) => u64::from(f(bytes)),
        }
    }

    fn expected(&self, checksum: u64) -> u64 {
        match self {
            Self::Xor(_) => checksum,
            Self::Check(_) => 1,
        }
    }
}

use Action::{Check, Xor};

const PANEL: &[(&str, Action)] = &[
    ("linear", Xor(linear)),
    ("one", Xor(one)),
    ("two", Xor(two)),
    ("four", Xor(four)),
    ("eight", Xor(eight)),
    ("look", Xor(look)),
    ("std", Check(|b| str::from_utf8(b).is_ok())),
    ("basic", Check(|b| simdutf8::basic::from_utf8(b).is_ok())),
    (
        "cpp",
        Check(|b| {
            // SAFETY: simdutf takes unpadded data with its own dispatch.
            unsafe { simdutf_validate_utf8(b.as_ptr(), b.len()) }
        }),
    ),
    (
        "old",
        Check(|b| {
            // SAFETY: startup checks AVX2, the old entry accepts any slice.
            unsafe { prior_auto(b.as_ptr(), b.len()) == 1 }
        }),
    ),
    ("auto", Check(accelerando_utf8::is_valid)),
];

fn accent(region: &mut [u8]) {
    for pair in region[..96].chunks_exact_mut(2) {
        pair.copy_from_slice("é".as_bytes());
    }
}

fn fill(data: &mut [u8], mode: &str) {
    data.fill(b' ');
    match mode {
        "plain" => {}
        "page" => data.chunks_exact_mut(4096).for_each(accent),
        "jitter" => {
            let text = "京都南極•🚀𐀀 Ελληνικά Bogotá".as_bytes();
            let mut state = 174239_u32;
            let mut at = 0;
            let mut draw = || {
                state = state.wrapping_mul(1664525).wrapping_add(1013904223);
                (state >> 8) as usize
            };
            while at < data.len() {
                let end = (at + 48 + draw() % 96).min(data.len());
                if draw() % 100 < 25 {
                    for chunk in data[at..end].chunks_exact_mut(text.len()) {
                        chunk.copy_from_slice(text);
                    }
                }
                at = end;
            }
        }
        k => {
            let count = k.parse::<usize>().unwrap();
            let stride = 64 * count * 256;
            assert!(data.len().is_multiple_of(stride));
            for group in data.chunks_exact_mut(stride) {
                for i in 0..count {
                    accent(&mut group[352 + i * 256..]);
                }
            }
        }
    }
}

fn sample(label: &str, storage: &mut [u8], measure: bool, dump: Option<&Path>) {
    let mut fields = label.split_whitespace();
    let size: usize = fields.next().unwrap().parse().unwrap();
    let offset: usize = fields.next().unwrap().parse().unwrap();
    let mode = fields.next().unwrap();
    let data = &mut storage[offset..offset + size];
    fill(data, mode);
    if let Some(dir) = dump {
        let path = dir.join(format!("{size}-{offset}-{mode}"));
        std::fs::File::create_new(path)
            .unwrap()
            .write_all(data)
            .unwrap();
    }
    let check = data.chunks_exact(8).fold(0_u64, |x, word| {
        x ^ u64::from_le_bytes(word.try_into().unwrap())
    });
    for (name, action) in PANEL {
        assert_eq!(action.read(data), action.expected(check), "{name} {label}");
    }
    if !measure {
        return;
    }
    let calls = (4_194_304 / size).max(1);
    let mut order = vec![0_u32; PANEL.len()];
    for round in 0..15 {
        // SAFETY: order has exactly PANEL.len() writable slots.
        unsafe { permute(order.as_mut_ptr(), order.len() as u32) }
        for &k in &order {
            let (name, action) = &PANEL[k as usize];
            let tag = CString::new(format!(
                "{}\t{name}\t{round}\t{calls}",
                label.replace(' ', "\t")
            ))
            .unwrap();
            black_box(action.read(data));
            // SAFETY: one worker, one live counter group, no nested timings.
            unsafe { tick() }
            let mut sum = 0_u64;
            for _ in 0..calls {
                sum = sum.wrapping_add(action.read(black_box(data)));
            }
            black_box(sum);
            // SAFETY: tag remains live throughout the synchronous report.
            unsafe { tock(tag.as_ptr()) }
            assert_eq!(sum, action.expected(check).wrapping_mul(calls as u64));
        }
    }
}

fn main() {
    assert!(std::is_x86_feature_detected!("avx2"));
    let mode = std::env::args().nth(1);
    let measure = matches!(mode.as_deref(), None | Some("reverse"));
    assert!(measure || mode.as_deref() == Some("check"));
    let dump = std::env::args_os().nth(2).map(std::path::PathBuf::from);
    let mut panel: Vec<_> = include_str!(env!("REFLUX_CASES")).lines().collect();
    if mode.as_deref() == Some("reverse") {
        panel.reverse();
    }
    const SPACE: usize = 26 << 20;
    // SAFETY: pages returns SPACE initialized bytes, owned until release.
    let p = unsafe { pages(SPACE, false) };
    // SAFETY: mapping metadata for this live allocation.
    assert_eq!(unsafe { backing(p) }, 0);
    // SAFETY: exclusive use of this allocation in this worker.
    let storage = unsafe { slice::from_raw_parts_mut(p, SPACE) };
    if measure {
        // SAFETY: only this process owns the counters.
        unsafe { prepare() };
        println!("cpu\tbytes\toffset\tburst\tarm\tround\tcalls\tcycles\tinstructions\tns");
    }
    for label in panel {
        sample(label, storage, measure, dump.as_deref());
    }
    if measure {
        // SAFETY: the measurements are complete.
        unsafe { finish() }
    }
    // SAFETY: no readers retain pointers.
    unsafe { release(p) }
}
