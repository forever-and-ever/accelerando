"""Independent trace producer for the straight-line and counted-loop probes."""

import json
from dataclasses import asdict, dataclass, replace

from capstone import CS_AC_READ, CS_AC_WRITE, CS_ARCH_X86, CS_MODE_64, Cs
from capstone.x86 import X86_OP_IMM, X86_OP_MEM, X86_OP_REG

from linked import Image

# Shared register identities with Zen2.service. Memory definitions start at 64.
AX, DI, FLAGS, V0, V1, V2, V3, R9, SI, DX, CX, R8 = range(12)
REGS = {
    "rax": AX,
    "eax": AX,
    "rdi": DI,
    "eflags": FLAGS,
    "rflags": FLAGS,
    "r9": R9,
    "r9d": R9,
    "r9b": R9,
    "rsi": SI,
    "rdx": DX,
    "rcx": CX,
    "r8": R8,
    **{f"{width}mm{i}": V0 + i for width in "xy" for i in range(4)},
}
MOVES = {"mov", "movzx", "vmovdqa", "movdqa"}
PAGE = 4096
ENTRY = {SI: 0, DX: PAGE, CX: 2 * PAGE, R8: 3 * PAGE, DI: 4 * PAGE}
CLEANUP = bytes.fromhex("c5 f8 77 c3")  # vzeroupper; ret
type Registers = dict[int, int]


@dataclass(frozen=True, slots=True)
class Event:
    bytes: int
    pipe: str
    reads: int
    writes: int
    indexed: bool
    address: tuple[int, ...]
    data: tuple[int, ...]
    destinations: tuple[int, ...]
    vectorOperand: bool
    compare: bool
    branchSite: int | None
    writers: tuple[int, ...] = ()


@dataclass(frozen=True, slots=True)
class Address:
    terms: tuple[tuple[int, int], ...]
    disp: int
    size: int

    def value(self, regs: Registers) -> int:
        return self.disp + sum(regs[key] * scale for key, scale in self.terms)


@dataclass(frozen=True, slots=True)
class Instruction:
    event: Event
    mnemonic: str
    memory: Address | None
    immediate: int | None

    def advance(
        self, regs: Registers, zero: bool | None, pc: int
    ) -> tuple[int, bool | None]:
        e = self.event
        pc += e.bytes
        if self.mnemonic == "jne":
            if zero is None or self.immediate is None:
                raise ValueError(
                    "conditional jump on unknown flags or to unknown target"
                )
            return (pc if zero else self.immediate), zero
        if e.vectorOperand:
            return pc, zero
        if FLAGS in e.destinations:
            zero = None
        dst = next((k for k in e.destinations if k != FLAGS), None)
        result = None
        if self.mnemonic == "xor" and not e.data and not e.reads:
            result, zero = 0, True
        elif self.mnemonic == "mov" and not e.reads:
            result = regs.get(e.data[0])
        elif self.mnemonic == "lea" and self.memory is not None:
            result = self.memory.value(regs)
        elif self.mnemonic in {"add", "sub", "cmp"} and self.immediate is not None:
            value = regs[e.data[0]]
            result = value + (
                self.immediate if self.mnemonic == "add" else -self.immediate
            )
            zero = result == 0
        if dst is not None:
            if result is None:
                regs.pop(dst, None)
            else:
                regs[dst] = result
        return pc, zero


def decode(body: bytes) -> dict[int, Instruction]:
    decoder = Cs(CS_ARCH_X86, CS_MODE_64)
    decoder.detail = True
    instructions: dict[int, Instruction] = {}
    for insn in decoder.disasm(body, 0):
        mn = insn.mnemonic
        if mn not in MOVES | {
            "lea",
            "xor",
            "pxor",
            "vpxor",
            "cmp",
            "jne",
            "add",
            "sub",
        }:
            raise ValueError(f"unsupported instruction: {mn}")
        read, written = (
            {REGS[insn.reg_name(r)] for r in group if insn.reg_name(r) != "ds"}
            for group in insn.regs_access()
        )
        pointers: set[int] = set()
        store = load = indexed = False
        memory = immediate = None
        operands = insn.operands
        for i, arg in enumerate(operands):
            if arg.type == X86_OP_MEM:
                if memory is not None:
                    raise ValueError("multiple memory operands")
                addr = arg.mem
                terms = tuple(
                    (REGS[insn.reg_name(r)], scale)
                    for r, scale in ((addr.base, 1), (addr.index, addr.scale))
                    if r
                )
                memory = Address(terms, addr.disp, arg.size)
                if mn != "lea":
                    pointers.update(r for r, _ in terms)
                    # Capstone misclassifies some vector stores as loads.
                    load = i != 0 if mn in MOVES else bool(arg.access & CS_AC_READ)
                    store = i == 0 if mn in MOVES else bool(arg.access & CS_AC_WRITE)
                    indexed = store and bool(addr.index)
            elif arg.type == X86_OP_REG:
                key = REGS[insn.reg_name(arg.reg)]
                if key in written and (
                    arg.size < 4 or (V0 <= key <= V3 and not mn.startswith("v"))
                ):
                    read.add(key)
            elif arg.type == X86_OP_IMM:
                immediate = arg.imm
            else:
                raise ValueError(f"unknown operand: {insn.op_str}")
        if (
            mn in {"xor", "sub", "pxor", "vpxor"}
            and all(a.type == X86_OP_REG for a in operands)
            and operands[-1].reg == operands[-2].reg
        ):
            read.discard(REGS[insn.reg_name(operands[-1].reg)])
        vector = any(V0 <= key <= V3 for key in read | written)
        pipe = (
            "branch"
            if mn == "jne"
            else "move"
            if mn in MOVES
            else "vector"
            if vector
            else "integer"
        )
        event = Event(
            insn.size,
            pipe,
            int(load),
            int(store),
            indexed,
            tuple(sorted(pointers)),
            tuple(sorted(read - pointers)),
            tuple(sorted(written)),
            vector,
            mn == "cmp",
            insn.address if pipe == "branch" else None,
        )
        instructions[insn.address] = Instruction(event, mn, memory, immediate)
    if sum(i.event.bytes for i in instructions.values()) != len(body):
        raise ValueError("incomplete disassembly")
    modified = {k for i in instructions.values() for k in i.event.destinations}
    return {
        pc: replace(
            i,
            event=replace(
                i.event, address=tuple(k for k in i.event.address if k in modified)
            ),
        )
        for pc, i in instructions.items()
    }


def trace(body: bytes) -> list[Event]:
    code = decode(body)
    regs = ENTRY.copy()
    events: list[Event] = []
    last: dict[int, int] = {}
    last_use: dict[int, int] = {}
    pc, zero = 0, None
    while pc != len(body):
        if len(events) >= 100_000:
            raise ValueError("nonterminating or oversized trace")
        instr = code[pc]
        event = instr.event
        if (event.reads or event.writes) and instr.memory is not None:
            start = instr.memory.value(regs)
            end = start + instr.memory.size
            if not (4 * PAGE if event.writes else 0) <= start < end <= 5 * PAGE:
                raise ValueError(f"invalid memory range: {start}..{end}")
            sectors = (end - 1) // 32 - start // 32 + 1
            area = range(start, end)
            writers = (
                tuple(sorted({last[i] for i in area if i in last}))
                if event.reads
                else ()
            )
            last_use.update(dict.fromkeys(writers, len(events)))
            if event.writes:
                last.update(dict.fromkeys(area, len(events)))
            if sectors > 1 or writers:
                event = replace(
                    event,
                    reads=event.reads * sectors,
                    writes=event.writes * sectors,
                    writers=writers,
                )
        events.append(event)
        pc, zero = instr.advance(regs, zero, pc)
    for r in (SI, DX, CX, R8):
        if regs[r] != ENTRY[r]:
            raise ValueError("input base not restored")
    # Recycle memory dependency identifiers after their final use. Direct
    # store indices would keep every historical definition in each clock.
    active: dict[int, int] = {}
    free: list[int] = []
    for i, event in enumerate(events):
        if not event.writers and i not in last_use:
            continue
        deps = tuple(active[w] for w in event.writers)
        for w in event.writers:
            if last_use[w] == i:
                free.append(active.pop(w))
        dest = event.destinations
        if i in last_use:
            tag = free.pop() if free else 64 + len(active)
            active[i] = tag
            dest = (*dest, tag)
        events[i] = replace(event, writers=deps, destinations=dest)
    return events


def linked_trace(image: Image, name: str) -> list[Event]:
    code = image.function(name)
    if not code.endswith(CLEANUP):
        raise ValueError(f"{name}: wrong call wrapper")
    label = name + "_lo"
    lo = image.offset(name, label) if label in image.symbols else 0
    return trace(code[lo : -len(CLEANUP)])


def sample(image: Image, name: str) -> str:
    events = linked_trace(image, name)
    table = dict.fromkeys(events)
    indices = {op: i for i, op in enumerate(table)}
    return json.dumps(
        {
            "name": name,
            "table": [asdict(op) for op in table],
            "path": [indices[op] for op in events],
        }
    )
