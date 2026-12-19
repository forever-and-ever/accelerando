import Accelerando.Core.Calling
import Accelerando.ISA.AArch64.Execution

namespace Accelerando.AArch64

private theorem kept {x : Memory} {s : State} {i : Insn} (ok : legal s i)
    {r : Nat} (lo : 8 ≤ r) (hi : r < 16) : (advance x s i).v r = s.v r := by
  cases i <;> simp only [legal, advance, replace, allowed] at ok ⊢
  all_goals repeat' first | rfl | omega | split

private theorem body_kept {x : Memory} {s : State} {path : List Insn} (ok : safe x s path)
    {r : Nat} (lo : 8 ≤ r) (hi : r < 16) : (run x path s).v r = s.v r := by
  induction path generalizing s with
  | nil => rfl
  | cons _ _ ih => exact (ih ok.2).trans (kept ok.1 lo hi)

theorem Executes.preserved {code : List Nat} {x : Memory} {s t : State} {path : List Insn}
    (ran : Executes code x s t path) {r : Nat} (lo : 8 ≤ r) (hi : r < 16) :
    t.v r = s.v r := by
  obtain ⟨p,_,_,loop,_⟩ := ran
  suffices ∀ {a b n}, ISA.Loop (fun u => safe x u p.body) (run x p.body) done a n b →
      b.v r = a.v r from this (a := advance x s (.init p.count)) loop
  intro a b n h
  induction h with
  | exit legal _ => exact body_kept legal lo hi
  | taken legal _ _ ih => exact ih.trans (body_kept legal lo hi)

namespace AAPCS64

abbrev Word := BitVec 64

/-- Base PCS. Control contains only the FPCR fields owed to this caller.
    Private stack and volatile state unrelated to this slice are projected out. -/
structure Registers where
  x : Nat → Word
  v : Nat → Memory
  sp : Word
  pc : Word
  control : Nat
  nep : Bool

structure View where
  pc : Word
  sp : Word
  x : Fin 11 → Word
  d : Fin 8 → Fin 8 → BitVec 8
  control : Nat
  nep : Bool

def view (r : Registers) (pc : Word) : View :=
  ⟨pc, r.sp, fun i => r.x (19 + i.val), fun i j => r.v (8 + i.val) j.val, r.control, r.nep⟩

def abi : ABI Registers View where
  ready r := r.sp.toNat % 16 = 0 ∧ r.nep = false
  expect r := view r (r.x 30)
  observe r := view r r.pc

def ret : List Nat := [0xc0, 0x03, 0x5f, 0xd6]
def resume (r : Registers) := {r with pc := r.x 30}

theorem epilogue {M : Type} :
    Uniform (ABI.tail ret ret resume) (abi.epilogue (M := M)) () :=
  abi.tail_correct ret resume (fun _ _ => rfl)

end AAPCS64
end Accelerando.AArch64
