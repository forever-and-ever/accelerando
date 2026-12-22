//! One link for the validator, all rivals and the actual prost callers.
use std::ffi::{CString, c_char};
use std::hint::black_box;
use std::{slice, str};

unsafe extern "C" {
    fn prepare() -> i32;
    fn finish();
    fn tick();
    fn tock(tag: *const c_char);
    fn permute(indices: *mut u32, count: u32);
    fn pages(bytes: usize, large: bool) -> *mut u8;
    fn backing(p: *mut u8) -> usize;
    fn release(p: *mut u8);
    fn accelerando_utf8(data: *const u8, n: usize) -> u64;
    fn accelerando_utf8_auto(data: *const u8, n: usize) -> u64;
    fn simdutf_validate_utf8(data: *const u8, n: usize) -> bool;
}

type Reader = fn(&[u8], &mut String) -> bool;
type Arm = (&'static str, Reader);

macro_rules! read {
    ($name:ident, $b:ident, $body:expr) => {
        // SAFETY: unique link names allow inspection of the actual caller.
        #[unsafe(no_mangle)]
        #[inline(never)]
        fn $name($b: &[u8], _: &mut String) -> bool {
            $body
        }
    };
}

read!(raw_read, b, {
    // SAFETY: startup checks AVX2; the live slice needs no padding.
    unsafe { accelerando_utf8(b.as_ptr(), b.len()) == 1 }
});
read!(guard_read, b, {
    // SAFETY: same contract as the general entry.
    unsafe { accelerando_utf8_auto(b.as_ptr(), b.len()) == 1 }
});
read!(cpp_read, b, {
    // SAFETY: simdutf takes an unpadded slice and performs its own dispatch.
    unsafe { simdutf_validate_utf8(b.as_ptr(), b.len()) }
});
read!(std_read, b, str::from_utf8(b).is_ok());
read!(basic_read, b, simdutf8::basic::from_utf8(b).is_ok());
read!(compat_read, b, simdutf8::compat::from_utf8(b).is_ok());
read!(auto_read, b, accelerando_utf8::is_valid(b));
read!(dense_read, b, accelerando_utf8::is_valid_dense(b));
read!(detail_read, b, accelerando_utf8::from_utf8(b).is_ok());

const READ: &[Arm] = &[
    ("raw", raw_read),
    ("guard", guard_read),
    ("cpp", cpp_read),
    ("std", std_read),
    ("basic", basic_read),
    ("compat", compat_read),
    ("auto", auto_read),
    ("dense", dense_read),
    ("detail", detail_read),
];

macro_rules! prost {
    ($($tag:literal: $arm:ident, $merge:ident, $decode:ident);+ $(;)?) => {
        $(
            // SAFETY: each macro arm defines distinct link names.
            #[unsafe(no_mangle)]
            #[inline(never)]
            fn $merge(b: &[u8], out: &mut String) -> bool {
                out.clear();
                $arm::Message::merge(out, b).is_ok()
            }

            // SAFETY: each macro arm defines distinct link names.
            #[unsafe(no_mangle)]
            #[inline(never)]
            fn $decode(b: &[u8], out: &mut String) -> bool {
                let Ok(value) = <String as $arm::Message>::decode(b) else {
                    return false;
                };
                *out = value;
                true
            }
        )+
        const MERGE: &[Arm] = &[$(($tag, $merge)),+];
        const DECODE: &[Arm] = &[$(($tag, $decode)),+];
    };
}

prost! {
    "std": prost_std, std_merge, std_decode;
    "basic": prost_basic, basic_merge, basic_decode;
    "compat": prost_compat, compat_merge, compat_decode;
    "auto": prost_auto, auto_merge, auto_decode;
    "detail": prost_detail, detail_merge, detail_decode;
}

fn fill(buf: &mut [u8], family: &str) {
    let text: &[u8] = match family {
        "ascii" | "early" | "late" => b"GET /item?id=445 HTTP/1.1\r\n",
        "mixed" => "Montréal • 東京: order=6328 🦀; ".as_bytes(),
        "dense" => "漢字仮名交じり文Ω🍁".as_bytes(),
        _ => unreachable!(),
    };
    let mut pieces = buf.chunks_exact_mut(text.len());
    for part in &mut pieces {
        part.copy_from_slice(text);
    }
    let tail = pieces.into_remainder();
    let cut = str::from_utf8(text)
        .unwrap()
        .floor_char_boundary(tail.len());
    tail[..cut].copy_from_slice(&text[..cut]);
    tail[cut..].fill(b'a');
    match family {
        "early" => buf[1] = 0xfe,
        "late" => buf[buf.len() - 1] = 0xe0,
        _ => {}
    }
}

fn prefix(mut n: usize) -> Vec<u8> {
    let mut key = vec![10];
    while n >= 128 {
        key.push((n as u8) | 128);
        n >>= 7;
    }
    key.push(n as u8);
    key
}

struct Field<'a> {
    bytes: &'a [u8],
    payload: &'a [u8],
    valid: bool,
}

fn pack<'a>(mut buffer: &'a mut [u8], task: &str, family: &str, size: usize) -> Vec<Field<'a>> {
    let mut fields = Vec::new();
    let count = if size == 0 { 128 } else { 1 };
    for i in 0..count {
        let n = if size == 0 {
            9 + (i * 811 % 1031)
        } else {
            size
        };
        let kind = if family == "varied" {
            [
                "mixed", "dense", "ascii", "ascii", "mixed", "ascii", "dense",
            ][i % 7]
        } else {
            family
        };
        let head = if task == "read" { vec![] } else { prefix(n) };
        let (b, rest) = buffer.split_at_mut(head.len() + n);
        buffer = rest;
        let (header, body) = b.split_at_mut(head.len());
        header.copy_from_slice(&head);
        fill(body, kind);
        let valid = str::from_utf8(body).is_ok();
        assert_eq!(valid, !matches!(kind, "early" | "late"));
        fields.push(Field {
            bytes: b,
            payload: &b[head.len()..],
            valid,
        });
    }
    fields
}

#[inline(never)]
fn time(arm: Reader, fields: &[Field], cycles: usize, output: &mut String, tag: &CString) {
    let mut accepted = 0;
    // SAFETY: prepare installed the counters on this single worker.
    unsafe { tick() };
    for _ in 0..cycles {
        for f in fields {
            accepted += usize::from(arm(f.bytes, output));
        }
    }
    black_box((accepted, &*output));
    // SAFETY: the label lives through the synchronous print.
    unsafe { tock(tag.as_ptr()) };
    assert_eq!(accepted, cycles * fields.iter().filter(|f| f.valid).count());
}

fn trial(label: &str) {
    let keys: Vec<_> = label.split_whitespace().collect();
    let task = keys[0];
    let arms = match task {
        "read" => READ,
        "merge" => MERGE,
        "decode" => DECODE,
        _ => unreachable!(),
    };
    let n = keys[2].parse::<usize>().unwrap();
    let offset = keys[3].parse::<usize>().unwrap();
    let cold = keys[4] != "reuse";
    let size = if cold { 128 << 20 } else { 2 << 20 };
    // SAFETY: pages returns a live, exclusive, initialized region of size bytes.
    let ptr = unsafe { pages(size, keys[4] == "huge") };
    // SAFETY: keep the allocation live until the last read below.
    let storage = unsafe { slice::from_raw_parts_mut(ptr, size) };
    let fields = pack(&mut storage[offset..], task, keys[1], n);
    // SAFETY: reads mapping metadata only.
    let kib = unsafe { backing(ptr) };
    let bytes: usize = fields.iter().map(|f| f.payload.len()).sum();
    let cycles = if cold {
        1
    } else {
        (2_097_152 / bytes).max(512 / fields.len())
    };
    let calls = cycles * fields.len();
    let mut order = vec![0_u32; arms.len()];
    for &(name, arm) in arms {
        for f in &fields {
            let mut out = String::from("before");
            assert_eq!(arm(f.bytes, &mut out), f.valid, "{name} {label}");
            if task != "read" && f.valid {
                assert_eq!(out.as_bytes(), f.payload);
            }
            if task == "merge" && !f.valid {
                assert!(out.is_empty());
            }
        }
    }
    for round in 0..15 {
        // SAFETY: the slice contains exactly count writable u32 slots.
        unsafe { permute(order.as_mut_ptr(), arms.len() as u32) };
        for &i in &order {
            let (name, arm) = arms[i as usize];
            let tag = CString::new(format!(
                "{}\t{kib}\t{round}\t{name}\t{calls}\t{}",
                keys.join("\t"),
                bytes * cycles
            ))
            .unwrap();
            let mut out = String::new();
            if !cold {
                for f in &fields {
                    black_box(arm(f.bytes, &mut out));
                }
            }
            time(arm, &fields, cycles, &mut out, &tag);
        }
    }
    // SAFETY: the arena is no longer borrowed and was allocated by pages.
    unsafe { release(ptr) };
}

fn main() {
    assert!(std::is_x86_feature_detected!("avx2"));
    // SAFETY: a single worker owns the meter from prepare until finish.
    unsafe { prepare() };
    println!(
        "cpu\ttask\tfamily\tn\toffset\tpages\thuge_kib\tround\tarm\tcalls\tbytes\tcycles\tinstructions\tns"
    );
    for row in include_str!(env!("UTF8_CASES")).lines() {
        trial(row);
    }
    // SAFETY: no further timings after this call.
    unsafe { finish() };
}
