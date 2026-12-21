//! Decoding and dropping complete telemetry batches with interchangeable validators.
use logs_std::Request;
use logs_std::common::v1::{AnyValue, InstrumentationScope, KeyValue, any_value::Value};
use logs_std::logs::v1::{LogRecord, ResourceLogs, ScopeLogs};
use logs_std::resource::v1::Resource;
use prost_std::Message;
use std::ffi::{CString, c_char};
use std::hint::black_box;
use std::str;

unsafe extern "C" {
    fn prepare() -> i32;
    fn finish();
    fn permute(indices: *mut u32, count: u32);
    fn tick();
    fn tock(tag: *const c_char);
}

fn value(v: Value) -> AnyValue {
    AnyValue { value: Some(v) }
}

fn pair(k: &str, v: Value) -> KeyValue {
    KeyValue {
        key: k.into(),
        value: Some(value(v)),
    }
}

fn label(k: &str, text: &str) -> KeyValue {
    pair(k, Value::StringValue(text.into()))
}

fn body(family: &str, n: usize, seq: usize) -> String {
    let text = match family {
        "mixed" => "Montréal → 東京 • status=denied, queued 🦀; ",
        "dense" => "処理完了：転送中のデータを受信しました。🍁",
        "ascii" | "early" | "late" => {
            "upstream timed out waiting for headers; retrying after backoff; "
        }
        _ => unreachable!(),
    };
    let mut out = format!("log:{seq:08} ");
    while out.len() < n {
        out.push_str(text);
    }
    out.truncate(out.floor_char_boundary(n));
    out.extend(std::iter::repeat_n(' ', n - out.len()));
    out
}

fn record(seq: usize, text: &str) -> LogRecord {
    LogRecord {
        time_unix_nano: 1_749_551_940_000_000_000 + 7919 * seq as u64,
        observed_time_unix_nano: 1_749_551_940_000_040_000 + 7951 * seq as u64,
        severity_number: 13,
        severity_text: "WARN".into(),
        body: Some(value(Value::StringValue(text.into()))),
        attributes: vec![
            label("http.request.method", "GET"),
            label("http.route", "/account/{id}/billing"),
            pair("server.port", Value::IntValue(443)),
            pair("rpc.retry", Value::BoolValue(seq % 3 != 0)),
        ],
        flags: 1,
        trace_id: (0..16).map(|i| (seq * 97 + i * 31) as u8).collect(),
        span_id: (0..8).map(|i| (seq * 17 + i * 79) as u8).collect(),
        event_name: "proxy.response".into(),
        ..LogRecord::default()
    }
}

fn request(log_records: Vec<LogRecord>) -> Vec<u8> {
    Request {
        resource_logs: vec![ResourceLogs {
            resource: Some(Resource {
                attributes: vec![
                    label("service.name", "gateway"),
                    label("deployment.environment.name", "production"),
                ],
                ..Resource::default()
            }),
            scope_logs: vec![ScopeLogs {
                scope: Some(InstrumentationScope {
                    name: "http".into(),
                    version: "1.3.4".into(),
                    ..InstrumentationScope::default()
                }),
                log_records,
                ..ScopeLogs::default()
            }],
            ..ResourceLogs::default()
        }],
    }
    .encode_to_vec()
}

fn population(family: &str, size: usize) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    let mut blobs = Vec::new();
    let mut requests = Vec::new();
    let varied = family == "blend";
    for i in 0..if varied { 100 } else { 12 } {
        let nominal = if varied {
            match (i * 43) % 100 {
                0..=74 => 96,
                75..=94 => 384,
                95..=98 => 4096,
                _ => 32768,
            }
        } else {
            size
        };
        let mut batch = Vec::new();
        for j in 0..8 {
            let seq = i * 8 + j;
            let style = if varied {
                match (seq * 17 + 11) % 20 {
                    0..=14 => "ascii",
                    15..=18 => "mixed",
                    _ => "dense",
                }
            } else {
                family
            };
            let n = nominal * (75 + (seq * 31 + 9) % 51) / 100;
            let text = body(style, n, seq);
            batch.push(record(seq, &text));
            blobs.push(text.into_bytes());
        }
        let mut wire = request(batch);
        if matches!(family, "early" | "late") {
            for text in blobs.iter_mut().rev().take(8) {
                let start = wire.windows(12).position(|key| key == &text[..12]).unwrap();
                let at = if family == "early" { 1 } else { text.len() - 1 };
                assert_eq!(&wire[start..start + text.len()], text);
                text[at] = 0xff;
                wire[start + at] = 0xff;
            }
        }
        requests.push(wire);
    }
    (blobs, requests)
}

type Reader = fn(&[u8]) -> bool;
type Arm = (&'static str, Reader);

macro_rules! consumers {
    ($($tag:literal: $prost:ident, $schema:ident, $decode:ident, $read:ident, $call:path);+ $(;)?) => {
        $(
            // SAFETY: each arm has a unique name in the linked binary.
            #[unsafe(no_mangle)]
            #[inline(never)]
            fn $decode(b: &[u8]) -> bool {
                black_box(<$schema::Request as $prost::Message>::decode(b)).is_ok()
            }

            // SAFETY: each arm has a unique name in the linked binary.
            #[unsafe(no_mangle)]
            #[inline(never)]
            fn $read(b: &[u8]) -> bool {
                $call(b).is_ok()
            }
        )+
        const DECODERS: &[Arm] = &[$(($tag,$decode)),+];
        const READERS: &[Arm] = &[$(($tag,$read)),+];

        fn verify(b: &[u8], valid: bool) {
            let expected = Request::decode(b).map(|x|x.encode_to_vec()).map_err(|e|e.to_string());
            assert_eq!(expected.is_ok(),valid);
            if valid {
                assert_eq!(expected.as_deref().unwrap(),b);
            }
            $(
                let actual = <$schema::Request as $prost::Message>::decode(b)
                    .map(|x|$prost::Message::encode_to_vec(&x)).map_err(|e|e.to_string());
                assert_eq!(actual,expected);
            )+
        }
    };
}

consumers! {
    "std": prost_std, logs_std, std_decode, std_read, str::from_utf8;
    "basic": prost_basic, logs_basic, basic_decode, basic_read, simdutf8::basic::from_utf8;
    "compat": prost_compat, logs_compat, compat_decode, compat_read, simdutf8::compat::from_utf8;
    "auto": prost_auto, logs_auto, auto_decode, auto_read, accelerando_utf8::basic::from_utf8;
    "detail": prost_detail, logs_detail, detail_decode, detail_read, accelerando_utf8::from_utf8;
}

#[inline(never)]
fn measure(f: Reader, packets: &[Vec<u8>], valid: bool, repeats: usize, tag: &CString) {
    for b in packets {
        assert_eq!(f(b), valid);
    }
    let mut passed = 0;
    // SAFETY: startup installed the counters, used on one thread.
    unsafe { tick() };
    for _ in 0..repeats {
        for b in packets {
            passed += usize::from(f(b));
        }
    }
    black_box(passed);
    // SAFETY: the label is live until printing completes.
    unsafe { tock(tag.as_ptr()) };
    assert_eq!(passed, usize::from(valid) * repeats * packets.len());
}

fn panel(family: &str, n: usize) {
    let valid = !matches!(family, "early" | "late");
    let (bodies, requests) = population(family, n);
    for b in &requests {
        verify(b, valid);
    }
    for (task, arms, packets) in [("read", READERS, bodies), ("decode", DECODERS, requests)] {
        let group_bytes: usize = packets.iter().map(Vec::len).sum();
        let repeats = (4_194_304 / group_bytes).max(2);
        let total = packets.len() * repeats;
        let bytes = group_bytes * repeats;
        let mut order = vec![0_u32; arms.len()];
        for r in 0..15 {
            // SAFETY: exactly count writable slots.
            unsafe { permute(order.as_mut_ptr(), arms.len() as u32) };
            for &i in &order {
                let (name, f) = arms[i as usize];
                let tag = CString::new(format!(
                    "{}\t{task}\t{family}\t{n}\t{r}\t{name}\t{total}\t{bytes}",
                    env!("OTLP_ARCH")
                ))
                .unwrap();
                measure(f, &packets, valid, repeats, &tag);
            }
        }
    }
}

fn main() {
    assert!(std::is_x86_feature_detected!("avx2"));
    // SAFETY: one prepare/finish pair per worker.
    unsafe { prepare() };
    println!("cpu\tbuild\ttask\tfamily\tn\tround\tarm\tcalls\tbytes\tcycles\tinstructions\tns");
    panel("blend", 0);
    for n in [96, 384, 4096, 32768] {
        for family in ["ascii", "mixed", "dense", "early", "late"] {
            panel(family, n);
        }
    }
    // SAFETY: the counters are not reused.
    unsafe { finish() };
}
