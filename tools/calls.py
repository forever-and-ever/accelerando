"""Full-symbol receipts. Region validation cohorts keep their own boundaries."""

import json
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from subprocess import run as command

import gate
import neoverse as nv
import serializer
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
    costs: dict[str, int | str]

    def report(self, target: str) -> None:
        r = self.receipt
        detail = r.get("profile") or f"{r['instructions']} instructions"
        print(f"{r['result']}  {r['abi']} function  {detail}")
        print("Projected execution; hardware and memory correspondence assumed.")
        for model, cost in self.costs.items():
            if f"/{target}/" in model:
                print(f"{model}  lower = upper = {cost} {r['unit']}")


@dataclass(frozen=True, slots=True)
class PrefixProfile:
    """One optimum per length and first-match offset."""

    width: int
    overhead: int
    index: str
    competitors: str
    transfer: str
    region: str

    @property
    def formula(self) -> str:
        return f"{self.overhead} + ⌈d/{self.width}⌉"

    def check(self, model: Model, spec: str, impl: str, inline: bytes) -> str:
        formula = f"{self.overhead} + (min n (i + 1) + {self.width - 1}) / {self.width}"
        return f"""
example : ProfileOptimal {spec}.contract {self.competitors} ({model.price})
    ({impl}.run {impl}.symbol) {self.index}
    (fun (n,i) => {formula}) := by
  have eq : (fun (n,i) => {formula}) = {spec}.cost := by
    funext ⟨n,i⟩
    simp only [{spec}.cost,Scan.extent,pressure]
    omega
  rw [eq]
  exact {model.proof}

example : {impl}.Inline.image = {list(inline)} := by decide +kernel
example : ProfileOptimal {impl}.Inline.spec.contract
    ({impl}.Inline.spec.allowed {self.width}) ({model.price})
    ({impl}.Inline.run {impl}.Inline.image) {impl}.Inline.spec.index
    (Scan.Region.cost {self.width}) := {impl}.Inline.optimal
example : ∀ {{s t tr}}, {impl}.Inline.spec.contract.pre s →
    ({impl}.Inline.run {impl}.Inline.image).returns s t tr →
    tr.length = if {impl}.Inline.size s.1 = 0 then 0 else 1 :=
  {impl}.Inline.exactCost
"""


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
    # A fixed path has one instruction count. An indexed path does not.
    path: str | PrefixProfile | None = None

    def seal(self, tmp: Path, image: Image) -> Seal:
        code = image.function(self.symbol)
        spec, impl = self.specification, self.execution
        profile = self.path if isinstance(self.path, PrefixProfile) else None
        transfer = profile.transfer if profile else f"{spec}.transfer"
        rivals = profile.competitors if profile else f"{spec}.Admitted"
        facts = (
            f"{impl}.correct",
            f"{impl}.replacement",
            transfer,
            *(
                (
                    f"{impl}.exactCost",
                    f"{impl}.stack",
                    f"{impl}.Inline.optimal",
                    f"{impl}.Inline.exactCost",
                    f"{impl}.Inline.replacement",
                    "Scan.Region.localReads",
                )
                if profile
                else ()
            ),
            *(m.proof for m in self.models),
        )
        bytes_term = f"{impl}.symbol.bytes" if self.path else f"{impl}.image"
        proof = tmp / "Function.lean"
        base = (
            (ROOT / "tools/FunctionSeal.lean").read_text()
            + f"\nexample : {bytes_term} = {list(code)} := by decide +kernel\n"
            + "".join(f"#print axioms {fact}\n" for fact in facts)
        )
        counts: dict[str, int | str | dict[str, int | str]]
        costs: dict[str, int | str]
        if profile:
            (model,) = self.models
            inline, _ = image.inline(profile.region)
            proof.write_text(base + profile.check(model, spec, impl, inline))
            axioms = gate.check_axioms(gate.lean(proof).splitlines(), facts)
            counts = {
                "profile": "n = length, i = first escape or n, d = min(n, i + 1)",
                "index": f"Accelerando.{profile.index}",
                "exact_cost": f"Accelerando.{impl}.exactCost",
                "stack": f"Accelerando.{impl}.stack",
                "inline": {
                    "source": str(self.source.with_name("short.S").relative_to(ROOT)),
                    "bytes": len(inline),
                    "sha256": sha256(inline).hexdigest(),
                    "objective": "entry to fall-through",
                    "lower": "0 if n = 0, else 1",
                    "upper": "0 if n = 0, else 1",
                    "proof": f"Accelerando/Results/{spec}/Inline.lean",
                    "specification": f"Accelerando.{impl}.Inline.spec.contract",
                    "competitors": f"Accelerando.{impl}.Inline.spec.allowed {profile.width}",
                    "optimal": f"Accelerando.{impl}.Inline.optimal",
                    "exact_cost": f"Accelerando.{impl}.Inline.exactCost",
                    "substitution": f"Accelerando.{impl}.Inline.replacement",
                    "transfer": "Accelerando.Scan.Region.localReads",
                },
            }
            costs = {model.id: profile.formula}
        else:
            if self.path:
                kernel = f"({impl}.run {impl}.symbol)"
                stats = f"counts {spec}.contract {kernel} {impl}.trace {impl}.correct {self.path}"
            else:
                kernel = f"({impl}.run {impl}.image)"
                stats = f"[{impl}.path.length + 1]"
            endpoints = ",\n  ".join(
                f"endpoint {spec}.contract {rivals} {kernel} ({m.price}) {m.proof}"
                for m in self.models
            )
            proof.write_text(base + f"#eval report ({stats} ++ [{endpoints}])\n")
            *lines, row = gate.lean(proof).splitlines()
            axioms = gate.check_axioms(lines, facts)
            n, *bounds = map(int, row.split())
            counts = {"instructions": n}
            if self.path:
                reads, writes, *bounds = bounds
                counts.update(reads=reads, writes=writes)
            elif n * 4 != len(code):
                raise ValueError("straight-line A64 path length differs from symbol")
            costs = {m.id: bound for m, bound in zip(self.models, bounds, strict=True)}
        return Seal(
            {
                "format": "accelerando/function-profile/v1"
                if profile
                else "accelerando/function/v1",
                "result": self.result,
                "isa": self.isa,
                "abi": self.abi,
                "symbol": {
                    "name": self.symbol,
                    "source": str(self.source.relative_to(ROOT)),
                    "bytes": len(code),
                    "sha256": sha256(code).hexdigest(),
                },
                "objective": "worst case per profile, first instruction through return"
                if profile
                else "worst case, first instruction through return",
                "unit": self.unit,
                "specification": f"Accelerando.{spec}.contract",
                "competitors": f"Accelerando.{rivals}",
                "correctness": f"Accelerando.{impl}.correct",
                "substitution": f"Accelerando.{impl}.replacement",
                "transfer": f"Accelerando.{transfer}",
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


def scanner() -> Function:
    digest = sha256(
        (ROOT / "Accelerando/Bounds/ReadWindow.lean").read_bytes()
    ).hexdigest()
    return Function(
        "json-prefix",
        "JSON prefix function",
        "x86_64",
        "System V AMD64",
        "accelerando_json_prefix",
        ROOT / "kernels/json/scan.S",
        "Json",
        "Json",
        "Json/Optimal",
        "32-byte read windows",
        (
            Model(
                "accelerando/x86_64/read-window32-v1",
                digest,
                "List.length",
                "Json.optimal",
            ),
        ),
        EVIDENCE / "json-prefix.json",
        PrefixProfile(
            32,
            1,
            "Json.index",
            "Json.allowed",
            "X86.SysV.Slice.localReads",
            "json",
        ),
    )


def scan_image(tmp: Path, *, guard: bool) -> Image:
    source = scanner().source
    out = tmp / "json-scan"
    example = ROOT / "examples/json"
    command(
        [
            *gate.BULK,
            "gcc",
            "-O2",
            "-I",
            source.parent,
            example / "guard.c",
            example / "guard.S",
            source,
            "-o",
            out,
        ],
        check=True,
    )
    if guard:
        command([*gate.BULK, out], check=True)
    return Image.read(out)


def certify(tmp: Path, target: str, path: Path | None, *, as_json: bool) -> None:
    if target == "x86_64":
        call = scanner()
        image = Image.read(path) if path else scan_image(tmp, guard=False)
    elif target == "zen2":
        call, image = zen(), Image.read(path or gate.assemble(tmp))
    else:
        call = sad() if target == "aarch64" else arm()
        image = Image.read(path or nv.assemble(tmp, call.source), machine=183)
    seal = call.seal(tmp, image)
    if as_json:
        print(json.dumps(seal.receipt, indent=2))
    else:
        seal.report(target)
        if target == "x86_64":
            code, copies = image.inline("json")
            print(
                f"Inline: {copies} × {len(code)} bytes; 0 reads at n = 0, 1 at n = 1–31"
            )


def replay(tmp: Path, x86: Image) -> None:
    for call in (zen(), arm(), sad(), scanner()):
        if call.isa == "aarch64":
            image = Image.read(nv.assemble(tmp, call.source), machine=183)
        else:
            image = x86 if call.result == "raid5" else scan_image(tmp, guard=True)
        if call.result == "json-prefix":
            serializer.replay(
                sha256(image.function(call.symbol)).hexdigest(),
                sha256(image.inline("json")[0]).hexdigest(),
            )
        if call.seal(tmp, image).receipt != json.loads(call.receipt.read_text()):
            raise ValueError(f"{call.receipt}: full-symbol receipt mismatch")
