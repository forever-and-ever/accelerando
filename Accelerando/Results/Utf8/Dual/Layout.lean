import Accelerando.Results.Utf8.Dual.Text
import Accelerando.Results.Utf8.Vanguard

namespace Accelerando.Utf8.Dual
open X86 X86.SysV X86.Vex X86.Packed ISA Stencil

abbrev Path (e : Slice.Entry) := (cursor e Text.constants).Track observe program
abbrev Trip (e : Slice.Entry) := (cursor e Text.constants).From observe program

theorem segment {image : List Op} {s : Vex.State} {e : Slice.Entry} {pc : Nat} {ops : List Op}
    (hit : Cursor.Linear linear image pc ops) (ok : Safe e s ops) :
    (cursor e Text.constants).Track observe image pc s (trace s ops) (pc+ops.length) (act s ops) :=
  (hit.run (straight e Text.constants) ok).track

theorem walk {s : Vex.State} {e : Slice.Entry} {pc : Nat} {ops : List Op}
    (hit : Cursor.Linear linear program pc ops) (ok : Safe e s ops) :
    Path e pc s (trace s ops) (pc+ops.length) (act s ops) :=
  segment hit ok

def depth (n : Nat) := (n-3521)/128
def seam (n : Nat) := n-3584-64*depth n
def low (i : Nat) := 64+64*i
def high (n i : Nat) := seam n+64*i

/-- RDX stays on the second stream, then advances by two lines. -/
def lead (n i : Nat) (z : Pitch := .h28) :=
  if i+z.lead < depth n then high n (i+z.lead)
  else n-3584+128*(i+z.lead-depth n)

def ahead (n i : Nat) (z : Pitch := .h28) := if i+z.lead < depth n then low (i+z.lead) else lead n i z
def next (n i : Nat) (z : Pitch := .h28) := if i+z.lead < depth n then lead n i z else lead n i z+64

def exposed (p y i : Nat) : Nat → List Event
  | 0 => []
  | m+1 => ⟨.hint {base := 7,disp := 64*(i : Int)},.fetch (p+64*i)⟩ ::
      ⟨.hint {base := 1,disp := 64*(i : Int)-64},.fetch (p+y+64*i-64)⟩ ::
      exposed p y (i+1) m

def start (p n : Nat) (z : Pitch := .h28) :=
  code (point z) ++ exposed p (seam n) 0 (z.lead+1) ++ code Text.tables ++ group p 0 head

def record (p n i : Nat) :=
  group (p+low i) 0 first ++ group (p+low i) (ahead n i-low i) second ++
    group (p+high n i) (next n i-high n i) third ++ group (p+high n i) 0 fourth ++ code [loop]

def rounds (p n i : Nat) : Nat → List Event
  | 0 => []
  | m+1 => record p n i ++ rounds p n (i+1) m

def resume (p n : Nat) :=
  code reset ++ code [tail] ++ Utf8.rounds p n (n-3584) 56 ++ ending (p+n-64)

def direct (p n : Nat) := code entry ++ start p n ++ rounds p n 0 (depth n) ++ resume p n

/-- Tests only refer to input offsets. Neither display order nor
    multiple visits to the overlap can change their conjunction. -/
def surveyed (v : Stream) (n i : Nat) :=
  Seen v (low i) ∧ Band (good v) (seam n) (64*i)

variable {n i : Nat} {v : Stream}

theorem frontier :
    ((surveyed v n i ∧ Band (good v) (low i) 64) ∧ Band (good v) (high n i) 64) ↔
      surveyed v n (i+1) := by
  have left : (Seen v (low i) ∧ Band (good v) (low i) 64) ↔ Seen v (low (i+1)) := by
    unfold Seen
    rw [show low (i+1) = low i+64 by unfold low; omega]
    exact cover (Nat.le_refl _) (Nat.le_add_right ..)
  rw [surveyed,surveyed,high,Nat.mul_succ,← adjacent,← left]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨⟨a,b⟩,c⟩,d⟩⟩

theorem reunite (big : 32768 ≤ n) : surveyed v n (depth n) ↔ Seen v (n-3584) := by
  have meet : seam n ≤ low (depth n) := by unfold seam low depth; omega
  have stop : low (depth n) ≤ seam n + 64*depth n := by unfold seam low depth; omega
  have full : seam n + 64*depth n = n-3584 := by unfold seam depth; omega
  unfold surveyed Seen
  rw [cover meet stop,full]

structure Flow {e : Slice.Entry} (d : Buffer e) (s : Vex.State) (i : Nat) (z : Pitch := .h28) : Prop
    extends d.Fixed s where
  size : 32768 ≤ d.n
  left : gpr s.cpu 7 = d.ptr + low i
  right : gpr s.cpu 1 = d.ptr + high d.n i
  count : gpr s.cpu 6 = 64*(depth d.n-i)
  far : i+z.lead < depth d.n → gpr s.cpu 9 = d.ptr + low (i+z.lead)
  hint : gpr s.cpu 2 = d.ptr + lead d.n i z
  checked : Clear (s.cpu.v 0) ↔ surveyed d.bytes d.n i

theorem aim (big : 32768 ≤ n) (z : Pitch := .h28) : next n i z+64 = lead n (i+1) z := by
  have := z.bounds
  unfold next lead high seam depth
  (repeat' split) <;> omega

theorem range (big : 32768 ≤ n) (more : i < depth n) (z : Pitch := .h28) :
    3 ≤ low i ∧ low i+64 ≤ n ∧ 3 ≤ high n i ∧ high n i+64 ≤ n ∧
    low i ≤ ahead n i z ∧ ahead n i z+1 ≤ n ∧ high n i ≤ next n i z ∧ next n i z+64 ≤ n ∧
    lead n i z+64 < n := by
  have := z.bounds
  by_cases live : i+z.lead < depth n <;>
    simp only [ahead,next,lead,live,if_true,if_false,high,low,seam] <;>
    unfold depth at * <;> omega

end Accelerando.Utf8.Dual
