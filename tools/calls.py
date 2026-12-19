"""Full-symbol receipts. Region validation cohorts keep their own boundaries."""

import json
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path

import gate
import neoverse as nv
from contract import rules
from gate import EVIDENCE, ROOT
from linked import Image


@dataclass(frozen=True, slots=True)
class Model:
    id: str
    digest: str
    price: str
    proof: str


@dataclass(frozen=True, slots=True)
class Seal:
    receipt: dict[str, object]
    costs: dict[str, int]

    def report(self, target: str) -> None:
        r = self.receipt
        print(f"{r['result']}  {r['abi']} function  {r['instructions']} instructions")
        print("Projected execution; hardware and memory correspondence assumed.")
        for model, cost in self.costs.items():
            if f"/{target}/" in model:
                print(f"{model}  lower = upper = {cost} {r['unit']}")


@dataclass(frozen=True, slots=True)
class Function:
    result: str
    title: str
    isa: str
    abi: str
    symbol: str
    source: Path
    specification: str
    execution: str
    proof: str
    unit: str
    models: tuple[Model, ...]
    receipt: Path
    # A fixed path permits publishing one set of dynamic counts.
    region_ops: str | None = None

    def seal(self, tmp: Path, image: Image) -> Seal:
        code = image.function(self.symbol)
        spec, impl = self.specification, self.execution
        facts = (
            f"{impl}.correct",
            f"{impl}.replacement",
            f"{spec}.transfer",
            *(m.proof for m in self.models),
        )
        if self.region_ops:
            bytes_term = f"{impl}.symbol.bytes"
            run = f"({impl}.run {impl}.symbol)"
            stats = (
                f"counts {spec}.contract {run} {impl}.trace {impl}.correct "
                f"{self.region_ops}"
            )
        else:
            bytes_term = f"{impl}.image"
            run = f"({impl}.run {impl}.image)"
            stats = f"[{impl}.path.length + 1]"
        endpoints = ",\n  ".join(
            f"endpoint {spec}.contract {spec}.Admitted {run} ({m.price}) {m.proof}"
            for m in self.models
        )
        proof = tmp / "Function.lean"
        proof.write_text(
            (ROOT / "tools/FunctionSeal.lean").read_text()
            + f"\nexample : {bytes_term} = {list(code)} := by decide +kernel\n"
            + "".join(f"#print axioms {fact}\n" for fact in facts)
            + f"#eval report ({stats} ++ [{endpoints}])\n"
        )
        *lines, row = gate.lean(proof).splitlines()
        axioms = gate.check_axioms(lines, facts)
        bounds = list(map(int, row.split()))
        n, *bounds = bounds
        if self.region_ops:
            reads, writes, *bounds = bounds
            counts = {"instructions": n, "reads": reads, "writes": writes}
        else:
            # The number of sectors depends on addresses; the decoded path is fixed.
            if n * 4 != len(code):
                raise ValueError("straight-line A64 path length differs from symbol")
            counts = {"instructions": n}
        costs = {m.id: bound for m, bound in zip(self.models, bounds, strict=True)}
        return Seal(
            {
                "format": "accelerando/function/v1",
                "result": self.result,
                "isa": self.isa,
                "abi": self.abi,
                "symbol": {
                    "name": self.symbol,
                    "source": str(self.source.relative_to(ROOT)),
                    "bytes": len(code),
                    "sha256": sha256(code).hexdigest(),
                },
                "objective": "worst case, first instruction through return",
                "unit": self.unit,
                "specification": f"Accelerando.{spec}.contract",
                "competitors": f"Accelerando.{spec}.Admitted",
                "correctness": f"Accelerando.{impl}.correct",
                "substitution": f"Accelerando.{impl}.replacement",
                "transfer": f"Accelerando.{spec}.transfer",
                "proof": f"Accelerando/Results/{self.proof}.lean",
                "contract": self.title,
                "contract_sha256": sha256(
                    (ROOT / "semantics.md").read_bytes()
                ).hexdigest(),
                "rules": rules(self.title, self.abi),
                **counts,
                "models": [
                    {
                        "id": m.id,
                        "model_sha256": m.digest,
                        "lower": costs[m.id],
                        "upper": costs[m.id],
                        "theorem": f"Accelerando.{m.proof}",
                    }
                    for m in self.models
                ],
                "axioms": axioms,
                "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
            },
            costs,
        )


def zen() -> Function:
    ns = "Raid5.Zen.Function"
    return Function(
        "raid5",
        "Page function",
        "x86_64",
        "System V AMD64",
        "rebuild",
        gate.KERNEL / "rebuild.S",
        ns,
        ns,
        "Raid5/ZenCall",
        "model cycles",
        (
            Model(
                f"{gate.TARGET}/hot-v4",
                gate.clock_digest(4),
                "Zen2.HotV4.price",
                f"{ns}.optimalV4",
            ),
        ),
        EVIDENCE / "function.json",
        "id",
    )


def arm() -> Function:
    ns = "Raid5.Arm.Function"
    return Function(
        "raid5",
        "Page function",
        "aarch64",
        "AAPCS64",
        nv.WITNESS,
        nv.WIDE,
        ns,
        ns,
        "Raid5/ArmCall",
        "model cycles",
        tuple(
            Model(
                nv.model_id(i, nv.LATEST),
                nv.clock_digest(nv.LATEST),
                f"Neoverse.Rendezvous.price Neoverse.v{3 - i}",
                f"{ns}.optimalV{3 - i}",
            )
            for i in range(2)
        ),
        nv.RECORD / "function.json",
        "(fun t => t.ops)",
    )


def sad() -> Function:
    digest = sha256((ROOT / "Accelerando/Bounds/Sector.lean").read_bytes()).hexdigest()
    return Function(
        "sad16",
        "Motion function",
        "aarch64",
        "AAPCS64",
        "accelerando_sad16",
        ROOT / "kernels/sad/sad16.S",
        "Sad",
        "Sad.Neon",
        "SadKernel",
        "16-byte read transfers",
        (
            Model(
                "accelerando/aarch64/read16-v1",
                digest,
                "List.length",
                "Sad.Neon.optimal",
            ),
        ),
        EVIDENCE / "sad16.json",
    )


def certify(tmp: Path, target: str, path: Path | None, *, as_json: bool) -> None:
    if target == "zen2":
        call, image = zen(), Image.read(path or gate.assemble(tmp))
    else:
        call = sad() if target == "aarch64" else arm()
        image = Image.read(path or nv.assemble(tmp, call.source), machine=183)
    seal = call.seal(tmp, image)
    if as_json:
        print(json.dumps(seal.receipt, indent=2))
    else:
        seal.report(target)


def replay(tmp: Path, x86: Image) -> None:
    for call in (zen(), arm(), sad()):
        image = (
            x86
            if call.isa == "x86_64"
            else Image.read(nv.assemble(tmp, call.source), machine=183)
        )
        if call.seal(tmp, image).receipt != json.loads(call.receipt.read_text()):
            raise ValueError(f"{call.receipt}: full-symbol receipt mismatch")
