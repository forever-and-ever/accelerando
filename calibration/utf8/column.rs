//! Whole-span checks and complete Apache Arrow column construction.
use arrow_buffer::Buffer;
use arrow_schema::{ArrowError, DataType};
use std::ffi::{CString, c_char};
use std::hint::black_box;

unsafe extern "C" {
    fn prepare() -> i32;
    fn finish();
    fn tick();
    fn tock(tag: *const c_char);
    fn permute(indices: *mut u32, count: u32);
    fn advise(ptr: *mut u8, bytes: usize, huge: bool);
    fn backing(ptr: *const u8) -> usize;
    fn pad_one(ptr: *const u8, bytes: usize) -> u64;
    fn pad_one_dual(ptr: *const u8, bytes: usize) -> u64;
    fn sentinel(ptr: *const u8, bytes: usize) -> u64;
}

struct Column {
    offsets: Buffer,
    values: Buffer,
    rows: usize,
    span: std::ops::Range<usize>,
}

impl Column {
    fn new(offsets: Vec<i32>, values: Buffer) -> Self {
        let first = offsets[0] as usize;
        let last = *offsets.last().unwrap() as usize;
        Self {
            rows: offsets.len() - 1,
            offsets: Buffer::from_vec(offsets),
            values,
            span: first..last,
        }
    }

    fn input(&self) -> &[u8] {
        &self.values.as_slice()[self.span.clone()]
    }
}

type Output = (usize, *const u8, *const u8);
type Construct = fn(&Column) -> Result<Output, ArrowError>;
type Read = fn(&[u8]) -> u64;

macro_rules! contenders {
    ($($tag:literal, $library:ident, $build:ident, $span:ident, $valid:path);+ $(;)?) => {
        $(
            // SAFETY: distinct export names for the linked call-site audit.
            #[unsafe(no_mangle)]
            #[inline(never)]
            fn $build(c: &Column) -> Result<Output, ArrowError> {
                let a = $library::ArrayData::try_new(
                    DataType::Utf8, c.rows, None, 0,
                    vec![c.offsets.clone(), c.values.clone()], Vec::new(),
                )?;
                black_box(&a);
                Ok((a.len(), a.buffers()[0].as_ptr(), a.buffers()[1].as_ptr()))
            }

            // SAFETY: each isolated entry is unique in this executable.
            #[unsafe(no_mangle)]
            #[inline(never)]
            fn $span(bytes: &[u8]) -> u64 {
                u64::from($valid(bytes).is_ok())
            }
        )+
        const ARMS: &[(&str, Construct, Read)] = &[$(($tag, $build, $span)),+];
    };
}

contenders! {
    "stock", array_stock, stock_array, stock_span, str::from_utf8;
    "basic", array_basic, basic_array, basic_span, simdutf8::basic::from_utf8;
    "compat", array_compat, compat_array, compat_span, simdutf8::compat::from_utf8;
    "cpp", array_cpp, cpp_array, cpp_span, foreign::cpp;
    "single", array_single, single_array, single_span, foreign::single;
    "auto", array_auto, auto_array, auto_span, accelerando_utf8::basic::from_utf8;
    "dense", array_dense, dense_array, dense_span, accelerando_utf8::basic::from_utf8_dense;
}

fn agree(c: &Column) -> bool {
    let reference = stock_array(c).map_err(|e| e.to_string());
    if let Ok(out) = reference {
        assert_eq!(out, (c.rows, c.offsets.as_ptr(), c.values.as_ptr()));
    }
    for (tag, build, _) in ARMS {
        assert_eq!(reference, build(c).map_err(|e| e.to_string()), "{tag}");
    }
    reference.is_ok()
}

fn boundaries() {
    let data = Buffer::from_vec(b"\xffa\xc3\xa9b\xff".to_vec());
    for (offsets, ok) in [
        (vec![1, 2, 4, 5], true),
        (vec![1, 2, 2, 5], true),
        (vec![1], true),
        (vec![1, 3, 5], false),
        (vec![1, 5, 4], false),
        (vec![1, -1, 5], false),
        (vec![5, 4], false),
        (vec![1, 7], false),
        (vec![0, 5], false),
        (vec![1, 6], false),
    ] {
        assert_eq!(agree(&Column::new(offsets, data.clone())), ok);
    }
}

fn fill(payload: &mut [u8], family: &str, width: usize, offset: usize) -> Vec<i32> {
    let mut offsets = vec![offset as i32];
    let mut start = 0;
    let mut seed = 174239_u32;
    while start < payload.len() {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let end = (start + width / 2 + (seed >> 8) as usize % width).min(payload.len());
        let text = match (family, seed % 8) {
            ("ascii", _) | ("mixed", 0..=5) => "upstream-cache.example 304 ref=1342; ",
            ("multi", _) | (_, 6) => "東京駅から新宿へ • Αθήνα 🚌 ",
            _ => "Crème brûlée à Montréal; ",
        };
        let mut row = &mut payload[start..end];
        while row.len() >= text.len() {
            let (here, rest) = row.split_at_mut(text.len());
            here.copy_from_slice(text.as_bytes());
            row = rest;
        }
        let cut = text.floor_char_boundary(row.len());
        row[..cut].copy_from_slice(&text.as_bytes()[..cut]);
        row[cut..].fill(b'0' + (seed % 10) as u8);
        offsets.push((end + offset) as i32);
        start = end;
    }
    match family {
        "early" => payload[1] = 0xff,
        "late" => payload[payload.len() - 1] = 0xff,
        _ => {}
    }
    offsets
}

fn create(label: &str) -> Column {
    let fields: Vec<_> = label.split_whitespace().collect();
    let n = fields[1].parse::<usize>().unwrap();
    let width = fields[2].parse().unwrap();
    let offset = fields[3].parse::<usize>().unwrap();
    let block = 2 << 20;
    let alloc = (n + offset + 1).next_multiple_of(block);
    let mut bytes = vec![0_u8; alloc + block];
    let align = bytes.as_ptr().align_offset(block);
    let area = &mut bytes[align..align + alloc];
    // SAFETY: a page-aligned mutable region of whole pages.
    unsafe { advise(area.as_mut_ptr(), alloc, fields[4] == "huge") };
    area.fill(0xff);
    let offsets = fill(&mut area[offset..offset + n], fields[0], width, offset);
    let values = Buffer::from_vec(bytes).slice_with_length(align, n + offset + 1);
    Column::new(offsets, values)
}

fn xor(bytes: &[u8]) -> u64 {
    bytes.chunks_exact(8).fold(0, |acc, word| {
        acc ^ u64::from_ne_bytes(word.try_into().unwrap())
    })
}

type Sensor = unsafe extern "C" fn(*const u8, usize) -> u64;

enum Task {
    Build(Construct),
    Span(Read),
    Sensor(Sensor),
}

impl Task {
    #[inline(never)]
    fn run(&self, c: &Column) -> u64 {
        match self {
            Self::Build(call) => u64::from(black_box(call(c)).is_ok()),
            Self::Span(call) => call(c.input()),
            Self::Sensor(call) => {
                let bytes = c.input();
                assert!(bytes.len() >= 32768 && bytes.len().is_multiple_of(256));
                // SAFETY: the fixed sensor set accepts this length and AVX2 was checked.
                unsafe { call(bytes.as_ptr(), bytes.len()) }
            }
        }
    }
}

fn trial(label: &str) {
    let c = create(label);
    let b = c.input();
    let good = !label.starts_with("early") && !label.starts_with("late");
    assert_eq!(str::from_utf8(b).is_ok(), good);
    assert_eq!(agree(&c), good);
    // SAFETY: reads only mapping metadata for a live allocation.
    let kib = unsafe { backing(c.values.as_ptr()) };
    let mut tasks = Vec::new();
    for &(tag, build, read) in ARMS {
        tasks.push(("array", tag, Task::Build(build), u64::from(good)));
        tasks.push(("span", tag, Task::Span(read), u64::from(good)));
    }
    let warm = label.ends_with("reuse");
    if !warm && c.span.start == 0 && good {
        let sum = xor(b);
        let at = (b.len() - 3584) / 2;
        let seam = xor(&b[at..at + 64]);
        tasks.push(("sensor", "pad", Task::Sensor(pad_one), sum));
        tasks.push(("sensor", "pad2", Task::Sensor(pad_one_dual), sum ^ seam));
        tasks.push(("sensor", "four", Task::Sensor(sentinel), sum));
    }
    for (_, tag, task, expected) in &tasks {
        assert_eq!(task.run(&c), *expected, "{label} {tag}");
    }
    let calls = (2_097_152 / b.len()).max(1);
    let mut order = vec![0_u32; tasks.len()];
    for round in 0..15 {
        // SAFETY: the slice holds exactly this many writable indices.
        unsafe { permute(order.as_mut_ptr(), order.len() as u32) };
        for &idx in &order {
            let (task, arm, run, expected) = &tasks[idx as usize];
            let tag = CString::new(format!(
                "{}\t{}\t{kib}\t{task}\t{arm}\t{round}\t{calls}",
                label.replace(' ', "\t"),
                c.rows
            ))
            .unwrap();
            if warm {
                black_box(run.run(&c));
            }
            let mut sum = 0_u64;
            // SAFETY: this worker owns the counters; no nested reads.
            unsafe { tick() };
            for _ in 0..calls {
                sum = sum.wrapping_add(run.run(black_box(&c)));
            }
            black_box(sum);
            // SAFETY: the label remains valid through the synchronous print.
            unsafe { tock(tag.as_ptr()) };
            assert_eq!(sum, expected.wrapping_mul(calls as u64));
        }
    }
}

fn main() {
    assert!(std::is_x86_feature_detected!("avx2"));
    boundaries();
    let panel = include_str!(env!("COLUMN_CASES"));
    if std::env::args().nth(1).as_deref() == Some("check") {
        for label in panel.lines().filter(|row| row.ends_with("reuse")) {
            let c = create(label);
            let expected = str::from_utf8(c.input()).is_ok();
            assert_eq!(agree(&c), expected);
            for (_, _, read) in ARMS {
                assert_eq!(read(c.input()), u64::from(expected));
            }
        }
        return;
    }
    // SAFETY: this process is the sole user of the counters.
    unsafe { prepare() };
    println!(
        "cpu\tfamily\tbytes\twidth\toffset\tpages\trows\thuge_kib\ttask\tarm\tround\tcalls\tcycles\tinstructions\tns"
    );
    for label in panel.lines() {
        trial(label);
    }
    // SAFETY: all readings are complete.
    unsafe { finish() };
}
