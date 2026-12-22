"""Cross-check the isolated Rust caller against complete OTLP log requests."""

import json
import os
from functools import partial
from hashlib import sha256
from pathlib import Path
from subprocess import check_output, run

import rustbench
from gate import BULK, ROOT
from utf8bench import CALLS
from utf8proof import HERE, LIB, RAW, linked

SCHEMA = "opentelemetry-proto-0.31.0"
MACRO = "prost-derive-0.14.4"
ARCHIVES = {
    **rustbench.ARCHIVES,
    SCHEMA: "a7175df06de5eaee9909d4805a3d07e28bb752c34cab57fa9cff549da596b30f",
    MACRO: "b570b25f7617e43d59005d0990ccb79e950a423952cea19671b7a876da390adf",
}
TARGETS = ("x86-64", "znver2")


def derive(tmp: Path) -> Path:
    records = check_output(
        [
            "cargo",
            f"+{rustbench.RUST}",
            "build",
            "--frozen",
            "--manifest-path",
            tmp / MACRO / "Cargo.toml",
            "--lib",
            "--message-format=json-render-diagnostics",
        ],
        text=True,
    )
    for line in records.splitlines():
        row = json.loads(line)
        if (
            row["reason"] == "compiler-artifact"
            and row["target"]["name"] == "prost_derive"
        ):
            [name] = row["filenames"]
            return Path(name)
    raise ValueError("prost-derive artifact missing")


def worker(
    tmp: Path, target: str, out: Path, code: bytes, *, guarded: bool = False
) -> dict[str, str]:
    if target not in TARGETS:
        raise ValueError(f"unknown CPU {target}")
    rustbench.archives(tmp, ARCHIVES)
    macro = derive(tmp)
    flags = rustbench.options(tmp, "x86-64", rustbench.AMD64)
    flags[flags.index("-Ctarget-cpu=x86-64")] = f"-Ctarget-cpu={target}"
    flags.extend(("-L", f"dependency={macro.parent}"))
    lib = partial(rustbench.library, flags, tmp)
    lib("bytes", tmp / "bytes-1.11.1/src/lib.rs", std=False)
    lib("simdutf8", tmp / "simdutf8-0.1.5/src/lib.rs", edition=2018)
    lib(RAW, LIB / "lib.rs", edition=2024)
    src = tmp / "prost-0.14.4/src"
    path = src / "encoding.rs"
    stock = path.read_bytes()
    names = ["simdutf8", RAW]
    generated = str(tmp / SCHEMA / "src/proto/tonic")
    for tag, call in CALLS.items():
        path.write_bytes(stock)
        deps = ["bytes"]
        if tag != "std":
            rustbench.decoder(path, call)
            deps.append(call.split(":")[0])
        if guarded and tag in ("std", "basic", "compat"):
            orig = f"match {call}(drop_guard.0)"
            text = path.read_text()
            if text.count(orig) != 1:
                raise ValueError("expected one string validation site")
            check = """if drop_guard.0.len() < 32 && drop_guard.0.is_ascii() {
                mem::forget(drop_guard);
                return Ok(());
            }"""
            path.write_text(text.replace(orig, f"{check}\n            {orig}"))
        name = f"prost_{tag}"
        types = f"logs_{tag}"
        lib(
            name,
            src / "lib.rs",
            *deps,
            features=("derive",),
            extra=("--extern", f"prost_derive={macro}"),
        )
        run(
            [
                *flags,
                "--edition=2021",
                "--crate-type=rlib",
                "--crate-name",
                types,
                "--extern",
                f"prost={tmp / f'lib{name}.rlib'}",
                HERE / "logs.rs",
                "-o",
                tmp / f"lib{types}.rlib",
            ],
            check=True,
            env={**os.environ, "OTLP_TYPES": generated},
        )
        names.extend((name, types))
    obj = tmp / "counter.o"
    run(
        [
            *BULK,
            "cc",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-O3",
            "-c",
            HERE / "counter.c",
            "-o",
            obj,
        ],
        check=True,
    )
    run(
        [
            *flags,
            "--edition=2024",
            "-Dwarnings",
            "-Clto=fat",
            f"-Clink-arg={obj}",
            *rustbench.links(tmp, tuple(names)),
            HERE / "otlp.rs",
            "-o",
            out,
        ],
        env={**os.environ, "OTLP_ARCH": target},
        check=True,
    )
    image = linked(out, code)
    return {
        f"{tag}_{task}": sha256(image.function(f"{tag}_{task}")).hexdigest()
        for tag in CALLS
        for task in ("read", "decode")
    }


def inputs() -> dict[str, str]:
    return {
        str(f.relative_to(ROOT)): sha256(f.read_bytes()).hexdigest()
        for f in [
            HERE / "logs.rs",
            HERE / "otlp.rs",
            ROOT / "tools/telemetry.py",
        ]
    }
