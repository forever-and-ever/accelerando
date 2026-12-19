import Accelerando.ISA.AArch64.Execution
import Accelerando.Models.NeoverseV3.Lower

namespace Accelerando.AArch64

/-- Shared by cores with the same 16-byte sector accounting. The original
    projection is part of the v1 clock digest. It contains no timing data. -/
abbrev service16 := NeoverseV3.service

/-- A memory history matters even when the register graph is identical.
    Chronological sector numbers are relative to the single output base. -/
structure Trace where
  ops : List Op
  stores : List Nat

def sectors (s : State) : Insn → List Nat
  | .store _ _ b off => [(s.offset b + off) / 16]
  | .storePair _ _ b off =>
    let k := (s.offset b + off) / 16
    [k,k+1]
  | _ => []

def zero : State := ⟨fun _ => 0, 0, fun _ _ => 0, fun _ => 0⟩

local instance (s : State) (i : Insn) : Decidable (legal s i) := by
  cases i <;> unfold legal <;> simp only [allowed, access] <;> infer_instance

/-- Check addresses before applying the constant-transfer rules. No input
    information is needed for these addressing modes. -/
def scan : State → List Insn → Option (List Nat)
  | _, [] => some []
  | s, i::is => if legal s i then
      (scan (advance (fun _ => 0) s i) is).map (sectors s i ++ ·)
    else none

def lower (path : List Insn) : Option Trace := do
  return ⟨path.map service16, ← scan zero path⟩

/-- Erase all memory and vector contents, including the arbitrary initial
    output. Safety is independent of the choice erased. -/
theorem scan_safe {s t : State} {path : List Insn} {keys : List Nat}
    (scanned : scan s path = some keys)
    (offset : s.offset = t.offset) (count : s.left = t.left) (x : Memory) :
    safe x t path := by
  induction path generalizing s t keys with
  | nil => trivial
  | cons i is ih =>
    have valid : legal s i := by
      apply Classical.byContradiction
      intro bad
      simp [scan, bad] at scanned
    have rest : ∃ ks, scan (advance (fun _ => 0) s i) is = some ks := by
      cases h : scan (advance (fun _ => 0) s i) is with
      | none => simp only [scan, if_pos valid, h, Option.map_none, reduceCtorEq] at scanned
      | some ks => exact ⟨ks, rfl⟩
    obtain ⟨_, ok⟩ := rest
    constructor
    · cases i <;> simp only [legal, access, offset, count] at valid ⊢ <;> exact valid
    · apply ih ok <;> cases i <;> simp [advance, replace, offset, count]

theorem lower_safe {path : List Insn} {t : Trace}
    (checked : lower path = some t) (x : Memory) (s : State)
    (base : s.offset = zero.offset) (initial : s.left = 0) : safe x s path := by
  cases h : scan zero path with
  | none => simp [lower, h] at checked
  | some ks => exact scan_safe h base.symm initial.symm x

end Accelerando.AArch64
