//! Hosted Linux AArch64 worker. Every arm sees the same bytes and allocation.
mod reader;

use std::hint::black_box;
use std::io::{self, Write};

use prost_std::Message;
use reader::{DECODERS, MERGERS, Reader, SCANS, VALIDATORS, verify};

unsafe extern "C" {
    fn open_counters();
    fn read_counters(out: *mut u64);
    fn close_counters();
}

struct Meter;

impl Meter {
    fn open() -> Self {
        // SAFETY: this single worker opens exactly one group.
        unsafe { open_counters() };
        Self
    }

    fn sample(&self) -> [u64; 5] {
        let mut out = [0; 5];
        // SAFETY: read_counters fills exactly five u64s and keeps no pointer.
        unsafe { read_counters(out.as_mut_ptr()) };
        out
    }
}

impl Drop for Meter {
    fn drop(&mut self) {
        // SAFETY: ownership of the live group ends here.
        unsafe { close_counters() };
    }
}

fn next(state: &mut u64) -> usize {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
    (*state >> 32) as usize
}

fn shuffle<T>(values: &mut [T], state: &mut u64) {
    for i in (1..values.len()).rev() {
        values.swap(i, next(state) % (i + 1));
    }
}

struct Record {
    backing: Vec<u8>,
    start: usize,
    size: usize,
}

impl Record {
    fn new(n: usize, offset: usize, kind: &str, wire: bool, seed: &mut u64) -> Self {
        let mut message: Vec<_> = (0..n).map(|_| (next(seed) & 127) as u8).collect();
        match kind {
            "a" => {}
            "dense" => {
                for chunk in message.chunks_exact_mut(8) {
                    chunk[..2].copy_from_slice("é".as_bytes());
                }
            }
            "first" => message[..2].copy_from_slice("é".as_bytes()),
            "last" => message[n - 2..].copy_from_slice("é".as_bytes()),
            "mid" => message[n / 2..n / 2 + 2].copy_from_slice("é".as_bytes()),
            "bad" => message[0] = 255,
            _ => unreachable!(),
        }
        if wire {
            message = String::from_utf8(message).unwrap().encode_to_vec();
        }
        let size = message.len();
        let mut backing = vec![0; size + 64];
        let start = offset.wrapping_sub(backing.as_ptr().addr()) & 63;
        backing[start..start + size].copy_from_slice(&message);
        Self {
            backing,
            start,
            size,
        }
    }

    fn bytes(&self) -> &[u8] {
        &self.backing[self.start..self.start + self.size]
    }
}

struct Cell {
    name: String,
    reader: Reader,
    inputs: usize,
    decode: bool,
    calls: usize,
    answer: bool,
}

fn cases() -> (Vec<Vec<Record>>, Vec<Cell>) {
    let mut sets = Vec::new();
    let mut cells = Vec::new();
    let mut out = String::with_capacity(1 << 20);
    for row in include_str!(env!("SIEVE_CASES")).lines() {
        let fields: Vec<_> = row.split_whitespace().collect();
        let [name, task, kind, size, offset, reps] = fields[..] else {
            unreachable!()
        };
        let n: usize = size.parse().unwrap();
        let offset: usize = offset.parse().unwrap();
        let calls: usize = reps.parse().unwrap();
        let wire = matches!(task, "merge" | "decode");
        let arms: &[Reader] = match task {
            "scan" => &SCANS,
            "read" => &VALIDATORS,
            "merge" => &MERGERS,
            "decode" => &DECODERS,
            _ => unreachable!(),
        };
        assert!(task != "scan" || n >= 2816);
        let mut seed = 722491;
        let mut records = if n == 0 {
            (0..128)
                .map(|i| {
                    let len = 2816 + next(&mut seed) % 13569;
                    Record::new(len, i % 64, kind, wire, &mut seed)
                })
                .collect::<Vec<_>>()
        } else {
            vec![Record::new(n, offset, kind, wire, &mut seed)]
        };
        shuffle(&mut records, &mut seed);
        assert!(calls.is_multiple_of(records.len()));
        let answer = if task == "scan" {
            kind == "a"
        } else {
            kind != "bad"
        };
        for (i, &reader) in arms.iter().enumerate() {
            for input in &records {
                let b = input.bytes();
                assert_eq!(reader(b, &mut out), answer);
                if wire {
                    let reference = <String as Message>::decode(b).unwrap();
                    assert_eq!(out, reference);
                }
            }
            cells.push(Cell {
                name: format!("{name}_{i}"),
                reader,
                inputs: sets.len(),
                decode: task == "decode",
                calls,
                answer,
            });
        }
        sets.push(records);
    }
    (sets, cells)
}

#[inline(never)]
fn burst(cell: &Cell, inputs: &[Record], count: usize, out: &mut String) -> usize {
    let mut total = 0;
    for j in 0..count {
        let record = &inputs[j & (inputs.len() - 1)];
        total += (cell.reader)(record.bytes(), out) as usize;
    }
    black_box(out);
    total
}

fn main() -> io::Result<()> {
    verify();
    let (inputs, cells) = cases();
    let mut reused = String::with_capacity(1 << 20);
    let mut fresh = String::new();
    let fixed = reused.as_ptr();
    let mut samples = Vec::with_capacity(27 * cells.len());
    let mut order: Vec<_> = (0..cells.len()).collect();
    let mut state = 161803;
    {
        let meter = Meter::open();
        let origin = meter.sample()[0];
        for round in 0..27 {
            shuffle(&mut order, &mut state);
            for &i in &order {
                let cell = &cells[i];
                let batch = &inputs[cell.inputs];
                let out = if cell.decode { &mut fresh } else { &mut reused };
                black_box(burst(cell, batch, 128, out));
                let before = meter.sample();
                let expected = if cell.answer { cell.calls } else { 0 };
                let actual = burst(cell, batch, cell.calls, out);
                let after = meter.sample();
                assert_eq!(actual, expected);
                samples.push((
                    round,
                    i,
                    before[0] - origin,
                    std::array::from_fn::<_, 5, _>(|j| after[j] - before[j]),
                ));
            }
        }
    }
    assert_eq!(fixed, reused.as_ptr());
    let offset = fixed.addr() % 64;
    let mut output = io::BufWriter::new(io::stdout().lock());
    writeln!(
        output,
        "round\tvariant\treused_mod64\tcalls\tstart\tns\tcycles\tinstructions\tenabled\trunning"
    )?;
    for (round, i, start, [ns, cycles, insns, enabled, running]) in samples {
        let cell = &cells[i];
        writeln!(
            output,
            "{round}\t{}\t{offset}\t{}\t{start}\t{ns}\t{cycles}\t{insns}\t{enabled}\t{running}",
            cell.name, cell.calls
        )?;
    }
    output.flush()
}
