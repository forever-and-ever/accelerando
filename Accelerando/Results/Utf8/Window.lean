import Accelerando.Results.Utf8.Passage

namespace Accelerando.Utf8
open X86 X86.Vex X86.SysV X86.Packed

/-- Address normal form for a group reading off a single base.
    Each instance must be justified against the issued-address log. -/
def group (base distance : Nat) (ops : List Op) : List Event :=
  ops.map fun op => ⟨op, match op with
    | .load _ a | .memory _ _ _ a => .read (base + a.disp.toNat - (-a.disp).toNat)
    | .hint _ => .fetch (base+distance)
    | _ => .none⟩

def lead (n : Nat) := if n < 1600 then 0 else 1536

def header (p : Nat) := code Text.setup ++ group p 0 Text.first

def roundLog (p n : Nat) :=
  group p (lead n) Text.left ++ group (p+64) 0 Text.right ++ code [Text.again]

def ending (p : Nat) := group p 0 Text.finish ++ code [.ret]

/-- Exactly the constant registers consumed by a window. -/
structure Tables (s : Vex.State) : Prop where
  hi : s.cpu.v 9 = table high
  lo : s.cpu.v 10 = table low
  cur : s.cpu.v 11 = table current
  nib : s.cpu.v 12 = fill 15
  ones : s.cpu.v 13 = fill 255
  top : s.cpu.v 14 = fill 240
  limit : s.cpu.v 15 = fill 239

namespace Buffer
variable {e : Slice.Entry} {s : Vex.State}
section Window
variable {minimum distance : Nat} {d : Buffer e minimum}

structure Fixed (d : Buffer e minimum) (s : Vex.State) (distance : Nat := 64) : Prop where
  same : s.mem = d.mem
  zero : gpr s.cpu 0 = 0
  stop : gpr s.cpu 8 = d.ptr+d.n-distance
  tables : Tables s

def constantRegs := [9,10,11,12,13,14,15]

theorem Fixed.through {ops : List Op} (h : d.Fixed s distance)
    (safe : Frozen [0,8] constantRegs ops) : d.Fixed (act s ops) distance where
  same := safe.mem.trans h.same
  zero := (safe.g (by decide : 0 ∈ [0,8])).trans h.zero
  stop := (safe.g (by decide : 8 ∈ [0,8])).trans h.stop
  tables :=
    ⟨(safe.v (by decide : 9 ∈ constantRegs)).trans h.tables.hi,
     (safe.v (by decide : 10 ∈ constantRegs)).trans h.tables.lo,
     (safe.v (by decide : 11 ∈ constantRegs)).trans h.tables.cur,
     (safe.v (by decide : 12 ∈ constantRegs)).trans h.tables.nib,
     (safe.v (by decide : 13 ∈ constantRegs)).trans h.tables.ones,
     (safe.v (by decide : 14 ∈ constantRegs)).trans h.tables.top,
     (safe.v (by decide : 15 ∈ constantRegs)).trans h.tables.limit⟩

structure Loaded (d : Buffer e minimum) (s : Vex.State) (i : Nat) (δ : Int) (reg : Nat := 7) : Prop where
  safe : ∀ j : Nat, j ≤ 3 → Read e s.cpu {base := reg,disp := δ-j} 32
  value : ∀ j : Nat, j ≤ 3 →
    Block.read32 s.mem (Addr.value {base := reg,disp := δ-j} s.cpu) = load d.bytes (i-j)

theorem loadAt (d : Buffer e minimum) (s : Vex.State) {p reg : Nat} (mem : s.mem = d.mem)
    (loc : gpr s.cpu reg = p) (i : Nat) (δ : Int) (whereAt : (p : Int) + δ = ↑(d.ptr+i))
    (past : 3 ≤ i) (last : i+32 ≤ d.n) : d.Loaded s i δ reg := by
  have address (j : Nat) (short : j ≤ 3) :
      Addr.value {base := reg,disp := δ-j} s.cpu = d.ptr+(i-j) := by
    simp only [Addr.value,Addr.top,Option.map_none,Option.getD_none,Nat.add_zero,loc]
    omega
  constructor
  · intro j hj
    apply d.read _ (address j hj) (by omega) (by omega)
    simp only [Addr.top,Option.map_none,Option.getD_none,Nat.add_zero,loc]
    omega
  intro j hj
  rw [address j hj,mem]
  funext k
  simp only [Block.read32,Block.readBytes,bytes,load,Nat.add_assoc]

theorem Loaded.safeWindow {i reg : Nat} {δ : Int} (x : d.Loaded s i δ reg) :
    Safe e s (Text.window δ reg) := by
  have here := x.safe 0 (by decide)
  rw [Int.ofNat_zero,Int.sub_zero] at here
  exact ⟨here,x.safe 1 (by decide),x.safe 2 (by decide),x.safe 3 (by decide),trivial⟩

end Window

theorem install {d : Buffer e} (ready : d.Ready s) :
    ∃ t, Path e 22 s (code Text.setup) 31 t ∧ d.Ready t ∧ d.Fixed t ∧ gpr t.cpu 2 = 1536 := by
  have big := d.long
  have fits := d.fits
  have range : Addr.Live ⟨7,-64,some 6⟩ s.cpu := by
    change 64 ≤ gpr s.cpu 7 + gpr s.cpu 6 ∧ gpr s.cpu 7 + gpr s.cpu 6 - 64 < 2^64
    rw [ready.origin,ready.count]; omega
  have ok : Safe e s Text.setup :=
    ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,range,trivial⟩
  let t := act s Text.setup
  have keep : d.Ready t := ⟨ready.same,ready.origin,ready.count,ready.zero,ready.clean⟩
  have stop : gpr t.cpu 8 = d.ptr+d.n-64 := by
    change (BitVec.ofNat 64 (gpr s.cpu 7 + gpr s.cpu 6 - 64)).toNat = _
    rw [ready.origin,ready.count,exactWord (by omega)]
  exact ⟨t,line (pc:=22) (by decide) ok,keep,
    ⟨ready.same,ready.zero,stop,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,rfl⟩

end Buffer
end Accelerando.Utf8
