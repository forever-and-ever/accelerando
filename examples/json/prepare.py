"""Prepare a local serde_json 1.0.157 for Cargo's [patch.crates-io]."""

import argparse
import tarfile
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from shutil import copyfile

ROOT = Path(__file__).resolve().parents[2]
KERNEL = ROOT / "kernels/json"
PLATFORM = 'all(feature = "std", target_arch = "x86_64", target_os = "linux", target_pointer_width = "64")'
NAME = "serde_json-1.0.157"
ARCHIVE = (
    Path.home() / f".cargo/registry/cache/index.crates.io-1949cf8c6b5b557f/{NAME}.crate"
)
DIGEST = "debc07d7854b58dfc9e9b75c1ed833dbc8fa7e5a1458fc0c7e33d217567eb9cc"


def unpack(archive: Path, dest: Path) -> None:
    data = archive.read_bytes()
    if sha256(data).hexdigest() != DIGEST:
        raise ValueError(f"{archive}: expected the crates.io release {NAME}")
    dest.mkdir(parents=True)
    with tarfile.open(fileobj=BytesIO(data)) as tar:
        for item in tar:
            item.name = str(Path(item.name).relative_to(NAME))
            tar.extract(item, dest, filter="data")


def integrate(dest: Path) -> None:
    src = dest / "src"
    for name in ("scan.S", "short.S", "scan.rs"):
        copyfile(KERNEL / name, src / name)
    ser = src / "ser.rs"
    text = ser.read_text()
    start = text.index("fn format_escaped_str<W, F>")
    head = text.index("fn format_escaped_str_contents")
    stop = text.index("const BB:", head)
    body = text[head:stop]
    header = Path(__file__).with_name("writer.rs").read_text()
    runs = body.replace(
        "fn format_escaped_str_contents<",
        "#[inline(never)]\nfn runs<const WIDE: bool, ",
    )
    runs = runs.replace("    value: &str,", "    value: &str,\n    mut i: usize,")
    runs = runs.replace(
        "    writer: &mut W,", "    native: scan::Native,\n    writer: &mut W,"
    )
    runs = runs.replace("    let mut i = 0;\n", "")
    runs = runs.replace(
        "        i = 0;",
        """        i = if WIDE && string_run.len() >= 8 && rest.len() >= 32 {
            native.first_escape(rest)
        } else {
            0
        };""",
    )
    runs = runs.replace(
        "formatter.write_string_fragment(writer, string_run));",
        "literal::<WIDE, _, _>(writer, formatter, string_run));",
    )
    if runs.count("native.first_escape") != 1 or runs.count("literal::<") != 1:
        raise ValueError("unexpected serde_json scan loop")
    stock = (
        text[start:stop]
        .replace("format_escaped_str_contents", "stock_contents")
        .replace("fn format_escaped_str<", "fn stock_string<")
    )
    (src / "writer.rs").write_text(header + "\n" + runs + stock)
    ser.write_text(
        text[:start]
        + f'#[cfg({PLATFORM})]\ninclude!("writer.rs");\n\n'
        + f"#[cfg(not({PLATFORM}))]\n"
        + text[start:head]
        + f"#[cfg(not({PLATFORM}))]\n"
        + text[head:]
    )


def buffer(dest: Path) -> None:
    src = dest / "src"
    ser = src / "ser.rs"
    text = ser.read_text()
    call = "    tri!(to_writer(&mut writer, value));"
    if text.count(call) != 1:
        raise ValueError("unexpected serde_json::to_vec")
    copyfile(Path(__file__).with_name("sink.rs"), src / "sink.rs")
    ser.write_text(
        text.replace(
            call,
            f"    #[cfg({PLATFORM})]\n    tri!(to_writer(Sink(&mut writer), value));\n"
            + f"    #[cfg(not({PLATFORM}))]\n"
            + call,
        )
        + f'\n#[cfg({PLATFORM})]\ninclude!("sink.rs");\n'
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest", type=Path)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    args = parser.parse_args()
    unpack(args.archive, args.dest)
    integrate(args.dest)
    buffer(args.dest)


if __name__ == "__main__":
    main()
