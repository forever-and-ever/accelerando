import Accelerando.ISA.AArch64.Lift

namespace Accelerando.Widen
open AArch64.Extend
open AArch64.Stencil (Reg)

def edge (m : Mode) : List Insn := [.load m 0 0 0 none,.masked 0 0 2 m.b]

def entry (m : Mode) : List Insn :=
  [.extract 3 2 m.b (4-m.b),.literal 4 m.lanes,.core (.minus 3 4 3),
   .whilelo 0 3 m.b,.ptrue 1 m.b] ++ edge m ++
  [.scaled 0 0 3 m.a,.scaled 2 2 3 m.b,.core (.minus 1 1 3),
   .core (.sub 1 1 (8*m.lanes+1))] ++
  ((List.range 7).map fun i => .literal (i+3) ((i+1)*m.lanes)) ++
  [.low 10 1 (4-m.b),.core (.add 10 10 1),.whilelo 0 10 m.b]

def get (m : Mode) (i : Nat) : Insn :=
  .load m i 1 0 (if i = 0 then none else some (i+2))

def pair (m : Mode) (i : Nat) := [get m i,get m (i+1),.pair i (i+1) 2 i]

def bump (m : Mode) (n : Nat) : List Insn :=
  [.core (.add 0 0 (n*m.stride)),.core (.add 2 2 (16*n))]

def one (m : Mode) := [get m 0,.write 0 2 0] ++ bump m 1
def two (m : Mode) := pair m 0 ++ bump m 2
def four (m : Mode) := pair m 0 ++ pair m 2 ++ bump m 4
def eight (m : Mode) := pair m 0 ++ pair m 2 ++ pair m 4 ++ pair m 6 ++ bump m 8
def turn (m : Mode) := eight m ++ [.core (.subs 1 1 (8*m.lanes)),.core (.again 15)]

def test (m : Mode) (k : Nat) (body : List Insn) :=
  Insn.core (.skip 1 (4-m.b+k) (1+body.length))

def suffix (m : Mode) (enabled : Nat → Bool) :=
  let gate := fun k group => test m k group :: (if enabled k then group else [])
  gate 2 (four m) ++ gate 1 (two m) ++ gate 0 (one m) ++ edge m

def picked (r k : Nat) := decide (r / 2^k % 2 = 1)
def exit (m : Mode) (r : Nat) := suffix m (picked r) ++ [ret]

def image (m : Mode) := entry m ++ turn m ++ suffix m (fun _ => true) ++ [ret]
def program (m : Mode) := bytes (image m)

def trace (m : Mode) (k r : Nat) :=
  entry m ++ (List.replicate k (turn m)).flatten ++ exit m r

def canonical : Mode := ⟨.bh,false⟩
def price (code : List Insn) := code.flatMap Insn.ops
def path (k r : Nat) := price (trace canonical k r)

theorem checked (m : Mode) :
    (image m).all Insn.valid ∧ (image m).all Insn.scratch ∧ (program m).length = 240 := by
  obtain ⟨sz,signed⟩ := m
  cases sz <;> cases signed <;> decide +kernel

/-- The twelve price paths are identical, including dependencies. -/
theorem erase (m : Mode) (k r : Nat) : price (trace m k r) = path k r := by
  have same : price (List.replicate k (turn m)).flatten =
      price (List.replicate k (turn canonical)).flatten := by
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold price at *
      rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons,
        List.flatMap_append,List.flatMap_append,ih]
      rfl
  have ends : price (exit m r) = price (exit canonical r) := by
    have gate (i : Nat) (g : Mode → List Insn)
        (h : price (g m) = price (g canonical)) :
        price (if picked r i then g m else []) =
          price (if picked r i then g canonical else []) := by
      split <;> first | exact h | rfl
    have big := gate 2 four rfl
    have mid := gate 1 two rfl
    have low := gate 0 one rfl
    unfold price at *
    simp only [exit,suffix,List.flatMap_append,List.flatMap_cons,big,mid,low]
    rfl
  unfold price at *
  simp only [path,price,trace,List.flatMap_append,same,ends]
  rfl

end Accelerando.Widen
