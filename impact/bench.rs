mod nibble;
#[path = "strike.rs"]
mod validator;

use base64::Engine as _;
use base64::engine::{
    Simd,
    general_purpose::{PAD, STANDARD},
};
use perf_event::events::Hardware;
use perf_event::{Builder, Counter};
use serde_core::Serializer;
use serde_json::Value;
use serde_with::{SerializeAs, hex::Hex, ser::SerializeAsWrap};
use std::fs::read_to_string;
use std::hint::black_box;
use std::io::{self, Write};
use std::str::from_utf8;
use std::time::Instant;

struct Wide;
struct Fast;

impl<T: AsRef<[u8]>> SerializeAs<T> for Wide {
    fn serialize_as<S: Serializer>(source: &T, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&nibble::encode(source))
    }
}

impl<T: AsRef<[u8]>> SerializeAs<T> for Fast {
    fn serialize_as<S: Serializer>(source: &T, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&const_hex::encode(source))
    }
}

fn ids<const N: usize>(counter: &mut Counter) {
    let x = std::array::from_fn::<u8, N, _>(|i| (i * 137 + i / 7) as u8);
    race(
        counter,
        &format!("fixed-{N}"),
        N,
        &[
            &|| hex::encode(black_box(x)),
            &|| const_hex::encode(black_box(x)),
            &|| nibble::encode(black_box(x)),
        ],
    );
    race(
        counter,
        &format!("wire-{N}"),
        N,
        &[
            &|| serde_json::to_vec(&SerializeAsWrap::<_, Hex>::new(black_box(&x))).unwrap(),
            &|| serde_json::to_vec(&SerializeAsWrap::<_, Fast>::new(black_box(&x))).unwrap(),
            &|| serde_json::to_vec(&SerializeAsWrap::<_, Wide>::new(black_box(&x))).unwrap(),
        ],
    );
}

fn race<T: Eq>(counter: &mut Counter, name: &str, bytes: usize, arms: &[&dyn Fn() -> T]) {
    let reference = arms[0]();
    for arm in &arms[1..] {
        assert!(arm() == reference, "wrong result for {name}");
    }
    drop(reference);
    let orders: &[&[usize]] = match arms.len() {
        2 => &[&[0, 1], &[1, 0]],
        3 => &[
            &[0, 1, 2],
            &[2, 1, 0],
            &[1, 2, 0],
            &[0, 2, 1],
            &[2, 0, 1],
            &[1, 0, 2],
        ],
        _ => panic!("expected two or three arms"),
    };
    let reps = (4_194_304 / bytes).clamp(2, 65_536);
    for round in 0..18 {
        for &arm in orders[round % orders.len()] {
            let work = arms[arm];
            for _ in 0..(reps / 10).max(1) {
                drop(black_box(work()));
            }
            let start = counter.read_count_and_time().unwrap();
            let clock = Instant::now();
            for _ in 0..reps {
                drop(black_box(work()));
            }
            let ns = clock.elapsed().as_nanos();
            let end = counter.read_count_and_time().unwrap();
            assert_eq!(
                end.time_enabled - start.time_enabled,
                end.time_running - start.time_running
            );
            let cycles = end.count.checked_sub(start.count).unwrap();
            assert!(cycles > 0);
            println!("{name}\t{bytes}\t{round}\t{arm}\t{reps}\t{cycles}\t{ns}");
        }
    }
}

struct Trace {
    writes: Vec<Vec<u8>>,
    budget: usize,
}

impl Write for Trace {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if self.writes.len() == self.budget {
            return Err(io::ErrorKind::BrokenPipe.into());
        }
        self.writes.push(buf.to_vec());
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[repr(align(4096))]
struct Aligned<const N: usize>([u8; N]);

unsafe extern "C" {
    fn eight(page: *const u8) -> u8;
    fn mul4(dst: *mut u8, src: *const u8);
    fn mul8(dst: *mut u8, src: *const u8);
    fn shift8(dst: *mut u8, src: *const u8);
}

fn blocks(mut counter: Option<&mut Counter>) {
    assert!(is_x86_feature_detected!("avx2"));
    let mut src = Aligned([b'a'; 4128]);
    for offset in [0, 16] {
        let data = &mut src.0[offset..offset + 4096];
        // SAFETY: 4096 readable bytes at a multiple of 16 in both cases.
        for f in [eight, validator::fold16, validator::fold32] {
            assert_eq!(unsafe { f(data.as_ptr()) }, 1);
            for byte in 0..4096 {
                data[byte] |= 128;
                assert_eq!(unsafe { f(data.as_ptr()) }, 0);
                data[byte] &= 127;
            }
        }
        if let Some(c) = counter.as_deref_mut() {
            race(
                c,
                &format!("builtin-{offset}"),
                4096,
                &[&|| black_box(&*data).is_ascii(), &|| unsafe {
                    validator::fold16(black_box(data.as_ptr())) != 0
                }],
            );
            race(
                c,
                &format!("ascii-{offset}"),
                4096,
                &[
                    &|| unsafe { eight(black_box(data.as_ptr())) },
                    &|| unsafe { validator::fold16(black_box(data.as_ptr())) },
                    &|| unsafe { validator::fold32(black_box(data.as_ptr())) },
                ],
            );
            race(
                c,
                &format!("validate-{offset}"),
                4096,
                &[
                    &|| from_utf8(black_box(data)),
                    &|| validator::compat(black_box(data)),
                    &|| validator::strike(black_box(data)),
                ],
            );
        }
    }
    let data = &mut src.0[..4096];
    let mut dst = Aligned([0u8; 8192]);
    // SAFETY: 4 KiB aligned, disjoint buffers of exactly the required size.
    for k in 0..=255u8 {
        for (i, byte) in data.iter_mut().enumerate() {
            *byte = (i as u8).wrapping_mul(137).wrapping_add(k);
        }
        let expected = hex::encode(&*data);
        for f in [mul4, mul8, shift8] {
            dst.0.fill(0);
            unsafe { f(dst.0.as_mut_ptr(), data.as_ptr()) };
            assert_eq!(dst.0, expected.as_bytes());
        }
    }
    if let Some(c) = counter {
        let out = dst.0.as_mut_ptr();
        race(
            c,
            "tile",
            4096,
            &[
                &|| unsafe { mul4(out, data.as_ptr()) },
                &|| unsafe { mul8(out, data.as_ptr()) },
                &|| unsafe { shift8(out, data.as_ptr()) },
            ],
        );
    }
}

fn check() {
    let data: Vec<u8> = (0..9000).map(|i| (i * 137) as u8).collect();
    for offset in 0..32 {
        for len in (0..=128).chain([255, 256, 257, 4095, 4096, 4097]) {
            let bytes = &data[offset..offset + len];
            assert_eq!(nibble::encode(bytes), hex::encode(bytes));
        }
    }
    for i in 0..=255u8 {
        let x = [i; 16];
        assert_eq!(nibble::encode(x), hex::encode(x));
    }
    for len in 0..=129 {
        for byte in 0..128u8 {
            let s = format!(
                "{}{chr}λ{}\\!",
                "x".repeat(len),
                "z".repeat(129 - len),
                chr = char::from(byte)
            );
            assert_eq!(serde_json::to_vec(&s).unwrap(), veto::to_vec(&s).unwrap());
        }
    }
    let s = format!("{}{}", "漢字™é🦀\u{001f}\\\"".repeat(12), "p".repeat(129));
    for budget in 0..90 {
        let mut a = Trace {
            writes: vec![],
            budget,
        };
        let mut b = Trace {
            writes: vec![],
            budget,
        };
        assert_eq!(
            serde_json::to_writer(&mut a, &s).is_ok(),
            veto::to_writer(&mut b, &s).is_ok()
        );
        assert_eq!(a.writes, b.writes);
    }
    for n in [4095, 4096, 4097, 8191, 8192] {
        let s = format!("{}π🦀", "p".repeat(n));
        assert_eq!(validator::strike(s.as_bytes()), Ok(s.as_str()));
    }
    for len in [0, 1, 63, 64, 128, 255, 256, 257, 511, 512, 4096, 4112, 8192] {
        let mut x = vec![b'z'; len + 32];
        for offset in 0..32 {
            let bytes = &mut x[offset..offset + len];
            assert_eq!(validator::strike(bytes), from_utf8(bytes));
            for i in 0..len {
                bytes[i] = 0xff;
                assert_eq!(validator::strike(bytes), from_utf8(bytes));
                bytes[i] = b'z';
            }
        }
    }
    for tail in [
        &b"\xed\xa0\x80"[..],
        b"\xf0\x9f",
        b"\xc0\x80",
        b"\xf4\x90\x80\x80",
    ] {
        let mut x = vec![b'x'; 8191];
        x.extend_from_slice(tail);
        assert_eq!(validator::strike(&x), from_utf8(&x));
    }
}

fn json(counter: &mut Counter, name: &str, data: &Value) {
    let n = serde_json::to_vec(data).unwrap().len();
    race(
        counter,
        &format!("json-{name}"),
        n,
        &[
            &|| serde_json::to_vec(black_box(data)).unwrap(),
            &|| portable::to_vec(black_box(data)).unwrap(),
            &|| veto::to_vec(black_box(data)).unwrap(),
        ],
    );
}

fn text(counter: &mut Counter, name: &str, s: &String) {
    let x = s.as_bytes();
    race(
        counter,
        &format!("utf8-{name}"),
        x.len(),
        &[
            &|| from_utf8(black_box(x)),
            &|| validator::compat(black_box(x)),
            &|| validator::strike(black_box(x)),
        ],
    );
    let wire = prost::Message::encode_to_vec(s);
    race(
        counter,
        &format!("prost-{name}"),
        s.len(),
        &[
            &|| <String as prost::Message>::decode(black_box(wire.as_slice())).unwrap(),
            &|| <String as compat::Message>::decode(black_box(wire.as_slice())).unwrap(),
            &|| <String as strike::Message>::decode(black_box(wire.as_slice())).unwrap(),
        ],
    );
}

fn main() {
    check();
    if std::env::args().nth(1).as_deref() != Some("measure") {
        blocks(None);
        return;
    }
    assert!(is_x86_feature_detected!("avx2"));
    let mut cycles = Builder::new().kind(Hardware::CPU_CYCLES).build().unwrap();
    cycles.enable().unwrap();
    println!("case\tbytes\tround\tarm\tcalls\tcycles\tns");
    blocks(Some(&mut cycles));
    for name in ["twitter", "citm_catalog", "canada"] {
        let file = read_to_string(format!("{name}.json")).unwrap();
        let doc = serde_json::from_str(&file).unwrap();
        json(&mut cycles, name, &doc);
        text(&mut cycles, name, &file);
        if name == "twitter" {
            let tweets: Vec<Value> = doc["statuses"]
                .as_array()
                .unwrap()
                .iter()
                .map(|s| s["text"].clone())
                .collect();
            let strings: Vec<_> = tweets
                .iter()
                .map(|t| t.as_str().unwrap().to_owned())
                .collect();
            let wires: Vec<_> = strings.iter().map(prost::Message::encode_to_vec).collect();
            let bytes = strings.iter().map(String::len).sum();
            race(
                &mut cycles,
                "prost-texts",
                bytes,
                &[
                    &|| {
                        black_box(&wires)
                            .iter()
                            .map(|w| <String as prost::Message>::decode(w.as_slice()).unwrap())
                            .collect::<Vec<_>>()
                    },
                    &|| {
                        black_box(&wires)
                            .iter()
                            .map(|w| <String as compat::Message>::decode(w.as_slice()).unwrap())
                            .collect::<Vec<_>>()
                    },
                    &|| {
                        black_box(&wires)
                            .iter()
                            .map(|w| <String as strike::Message>::decode(w.as_slice()).unwrap())
                            .collect::<Vec<_>>()
                    },
                ],
            );
            json(&mut cycles, "texts", &Value::Array(tweets));
        }
    }
    for len in [16, 128, 4096] {
        let name = len.to_string();
        let s = "a".repeat(len);
        text(&mut cycles, &name, &s);
        json(&mut cycles, &name, &Value::String(s));
    }
    text(&mut cycles, "multi", &"λ東京🦀".repeat(512));
    text(&mut cycles, "late", &format!("{}é", "a".repeat(4094)));
    json(&mut cycles, "dense", &Value::String("\\\n\" ".repeat(1024)));
    json(
        &mut cycles,
        "sparse",
        &Value::String(format!("{}\n", "a".repeat(63)).repeat(64)),
    );
    ids::<8>(&mut cycles);
    ids::<16>(&mut cycles);
    ids::<32>(&mut cycles);
    let simd = Simd::standard(PAD);
    for n in [16, 32, 128, 1024, 4096, 65_536] {
        let data: Vec<u8> = (0..n).map(|i| (i * 137 + i / 7) as u8).collect();
        let x = data.as_slice();
        let encoded = STANDARD.encode(x);
        race(
            &mut cycles,
            &format!("b64-enc-{n}"),
            n,
            &[&|| STANDARD.encode(black_box(x)), &|| {
                simd.encode(black_box(x))
            }],
        );
        race(
            &mut cycles,
            &format!("b64-dec-{n}"),
            n,
            &[&|| STANDARD.decode(black_box(&encoded)).unwrap(), &|| {
                simd.decode(black_box(&encoded)).unwrap()
            }],
        );
        race(
            &mut cycles,
            &format!("hex-{n}"),
            n,
            &[
                &|| hex::encode(black_box(x)),
                &|| const_hex::encode(black_box(x)),
                &|| nibble::encode(black_box(x)),
            ],
        );
    }
}
