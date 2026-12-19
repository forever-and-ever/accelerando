use serde_core::Serialize;
use std::fs::read;
use std::io::{self, ErrorKind, Write};

#[derive(Debug, PartialEq)]
struct Recorder {
    calls: Vec<Vec<u8>>,
    fail_at: usize,
}

impl Write for Recorder {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.calls.push(bytes.to_vec());
        if self.calls.len() == self.fail_at {
            return Err(ErrorKind::BrokenPipe.into());
        }
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

// A callback and its arguments become one distinguishable write. Also
// record the default formatter: matching final bytes alone misses errors.
struct Tokens;

macro_rules! observer {
    ($name:ident, $json:ident) => {
        impl $json::ser::Formatter for Tokens {
            fn begin_string<W: ?Sized + Write>(&mut self, w: &mut W) -> io::Result<()> {
                w.write_all(b"begin")
            }
            fn end_string<W: ?Sized + Write>(&mut self, w: &mut W) -> io::Result<()> {
                w.write_all(b"end")
            }
            fn write_string_fragment<W: ?Sized + Write>(
                &mut self,
                w: &mut W,
                s: &str,
            ) -> io::Result<()> {
                w.write_all(format!("literal:{s}").as_bytes())
            }
            fn write_char_escape<W: ?Sized + Write>(
                &mut self,
                w: &mut W,
                kind: $json::ser::CharEscape,
            ) -> io::Result<()> {
                use $json::ser::CharEscape::*;
                let token = match kind {
                    Quote => [0, 0],
                    ReverseSolidus => [1, 0],
                    Solidus => [2, 0],
                    Backspace => [3, 0],
                    FormFeed => [4, 0],
                    LineFeed => [5, 0],
                    CarriageReturn => [6, 0],
                    Tab => [7, 0],
                    AsciiControl(c) => [8, c],
                };
                w.write_all(&token)
            }
        }

        fn $name(
            value: &impl Serialize,
            fail_at: usize,
            custom: bool,
        ) -> (Recorder, Option<ErrorKind>) {
            let mut out = Recorder {
                calls: vec![],
                fail_at,
            };
            let result = if custom {
                value.serialize(&mut $json::Serializer::with_formatter(&mut out, Tokens))
            } else {
                $json::to_writer(&mut out, value)
            };
            (
                out,
                result
                    .err()
                    .map(|e| e.io_error_kind().expect("expected a writer error")),
            )
        }
    };
}
observer!(stock, serde_json);
observer!(patched, candidate);

fn check(value: &impl Serialize, fail: bool) {
    let expected = serde_json::to_vec(value).unwrap();
    assert_eq!(expected, sink::to_vec(value).unwrap());
    assert_eq!(expected, candidate::to_vec(value).unwrap());
    assert_eq!(expected, candidate::to_string(value).unwrap().as_bytes());
    for custom in [false, true] {
        let good = stock(value, 0, custom);
        assert_eq!(good, patched(value, 0, custom));
        if fail {
            for n in 1..=good.0.calls.len() {
                let expected = stock(value, n, custom);
                assert_eq!(expected.1, Some(ErrorKind::BrokenPipe));
                assert_eq!(expected.0.calls.len(), n);
                assert_eq!(expected, patched(value, n, custom));
            }
        }
    }
}

fn main() {
    for name in ["twitter", "citm_catalog", "canada"] {
        let source = read(format!("{name}.json")).unwrap();
        let doc: serde_json::Value = serde_json::from_slice(&source).unwrap();
        check(&doc, false);
    }
    for n in 0..=130 {
        check(&"x".repeat(n), false);
        for c in 0..=127u8 {
            let s = format!(
                "{}{}π{}\\!",
                "x".repeat(n),
                char::from(c),
                "z".repeat(130 - n)
            );
            check(&s, false);
            let short = format!("{}{}", "x".repeat(n), char::from(c));
            check(&short, false);
        }
    }
    // Serialization fails after the sink has accepted the opening brace.
    let invalid = std::collections::BTreeMap::from([(vec![1u8, 2], 0)]);
    let error = serde_json::to_vec(&invalid).unwrap_err().to_string();
    assert_eq!(error, candidate::to_vec(&invalid).unwrap_err().to_string());
    assert_eq!(error, sink::to_vec(&invalid).unwrap_err().to_string());

    let controls: String = (0..32u8).map(char::from).collect();
    let long = "漢字™é🦀".repeat(19);
    for start in ["", "a", "abcdefg", "abcdefgh", &long] {
        check(&format!("{start}\"{long}\n{controls}\\{long}\u{1f}"), true);
    }
}
