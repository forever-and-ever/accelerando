use perf_event::events::Hardware;
use perf_event::{Builder, Counter};
use serde_json::Value;
use std::fs::read_to_string;
use std::hint::black_box;
use std::time::Instant;

fn race<T: Eq>(counter: &mut Counter, name: &str, bytes: usize, arms: &[&dyn Fn() -> T; 4]) {
    let reference = arms[0]();
    for arm in &arms[1..] {
        assert!(arm() == reference, "wrong result for {name}");
    }
    drop(reference);
    // Six cyclic classes, four rotations each: every permutation once.
    let orders = [
        [0, 1, 2, 3],
        [2, 1, 0, 3],
        [1, 2, 0, 3],
        [0, 2, 1, 3],
        [2, 0, 1, 3],
        [1, 0, 2, 3],
    ];
    let reps = (4_194_304 / bytes).clamp(2, 65_536);
    for round in 0..24 {
        let mut order = orders[round / 4];
        order.rotate_left(round % 4);
        for arm in order {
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

fn json(counter: &mut Counter, name: &str, data: &Value) {
    let n = serde_json::to_vec(data).unwrap().len();
    race(
        counter,
        &format!("json-{name}"),
        n,
        &[
            &|| serde_json::to_vec(black_box(data)).unwrap(),
            &|| portable::to_vec(black_box(data)).unwrap(),
            &|| sink::to_vec(black_box(data)).unwrap(),
            &|| candidate::to_vec(black_box(data)).unwrap(),
        ],
    );
}

fn main() {
    assert!(
        is_x86_feature_detected!("avx2")
            && is_x86_feature_detected!("bmi2")
            && is_x86_feature_detected!("avx512bw")
            && is_x86_feature_detected!("avx512vl"),
        "the native JSON benchmark requires AVX2, BMI2, AVX-512BW and AVX-512VL"
    );
    let mut cycles = Builder::new().kind(Hardware::CPU_CYCLES).build().unwrap();
    cycles.enable().unwrap();
    println!("case\tbytes\tround\tarm\tcalls\tcycles\tns");
    for name in ["twitter", "citm_catalog", "canada"] {
        let file = read_to_string(format!("{name}.json")).unwrap();
        let doc = serde_json::from_str(&file).unwrap();
        json(&mut cycles, name, &doc);
        if name == "twitter" {
            let tweets: Vec<Value> = doc["statuses"]
                .as_array()
                .unwrap()
                .iter()
                .map(|s| s["text"].clone())
                .collect();
            json(&mut cycles, "texts", &Value::Array(tweets));
        }
    }
    for len in [16, 128, 4096] {
        json(
            &mut cycles,
            &len.to_string(),
            &Value::String("a".repeat(len)),
        );
    }
    json(&mut cycles, "dense", &Value::String("\\\n\" ".repeat(1024)));
    json(
        &mut cycles,
        "sparse",
        &Value::String(format!("{}\n", "a".repeat(63)).repeat(64)),
    );
}
