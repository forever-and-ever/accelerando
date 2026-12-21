import Accelerando.ISA.X86.Arithmetic
import Accelerando.ISA.X86.Preserve
import Accelerando.Results.Utf8.Text

namespace Accelerando.Utf8
open ISA X86 X86.Vex X86.SysV

abbrev Path (e : Slice.Entry) := (cursor e Text.constants).Track observe Text.program
abbrev Safe (e : Slice.Entry) := (cursor e Text.constants).Safe
def act (s : Vex.State) (ops : List Op) := ops.foldl (step Text.constants) s
def trace (s : Vex.State) (ops : List Op) := Cursor.log (step Text.constants) observe s ops
def code (ops : List Op) : List Event := ops.map fun i => ⟨i,.none⟩

variable {e : Slice.Entry} {s : Vex.State} {ops : List Op} {pc j : Nat} {op : Op}

theorem line (found : Cursor.Linear linear Text.program pc ops) (ok : Safe e s ops) :
    Path e pc s (trace s ops) (pc+ops.length) (act s ops) :=
  (found.run (straight e Text.constants) ok).track

theorem jumpTo {cc : Cond} {dst : Nat} {wide : Bool}
    (found : Text.program[pc]? = some (Op.branch cc dst wide))
    (live : s.cpu.carry.isSome)
    (go : (if cc.holds s.cpu then dst else pc+1) = j) :
    Path e pc s (code [.branch cc dst wide]) j s := by
  rw [← go]
  exact Cursor.Track.one (c:=cursor e Text.constants) (s:=s) (observe:=observe) found
    (by simp [cursor]) live

/-- The complete readable range after the short-input prologue. -/
structure Buffer (e : Slice.Entry) where
  ptr : Nat
  n : Nat
  mem : Memory
  long : 128 ≤ n
  fits : ptr + n < 2^64
  inside : Input e ptr n ∨ Private e ptr n

namespace Buffer
variable (d : Buffer e)

def bytes : Stream := fun i => d.mem (d.ptr+i)

def Sound := Valid (Stencil.block d.n d.bytes) ↔
  Valid (Stencil.block (Slice.size e) fun i => e.data (Slice.base e+i))

theorem read {a : Addr} {addr n : Nat} (positive : (-a.disp).toNat ≤ a.top s.cpu)
    (whereAt : a.value s.cpu = addr) (lo : d.ptr ≤ addr) (hi : addr+n ≤ d.ptr+d.n) :
    Read e s.cpu a n := by
  have := d.fits
  refine ⟨⟨positive,by omega⟩,?_⟩
  rcases d.inside with input|stack
  · left; unfold Input at *; omega
  right; unfold Private at *; omega

structure Ready (s : Vex.State) : Prop where
  same : s.mem = d.mem
  origin : gpr s.cpu 7 = d.ptr
  count : gpr s.cpu 6 = d.n
  zero : gpr s.cpu 0 = 0
  clean : s.cpu.v 0 = Packed.fill 0

end Buffer
end Accelerando.Utf8
