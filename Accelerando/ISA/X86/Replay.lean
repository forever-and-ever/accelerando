import Accelerando.ISA.X86.Preserve
import Accelerando.Bounds.Sector
import Accelerando.Bounds.Observation

namespace Accelerando.X86.Vex
open SysV ISA

def Touch.samples (a : Nat) : Touch → Prop
  | .read b => b ≤ a ∧ a < b+32
  | .copy b _ n => b ≤ a ∧ a < b+n
  | _ => False

private def twins (a : Nat) (s t : State) :=
  s.cpu = t.cpu ∧ ∀ j, j ≠ a → s.mem j = t.mem j

variable {bank : Bank} {e : Slice.Entry} {s t u : State} {a : Nat}

private theorem silent (op : Op) (same : twins a s t)
    (miss : ¬(observe s op).touch.samples a) :
    twins a (step bank s op) (step bank t op) := by
  obtain ⟨reg,memory⟩ := same
  have equal (b : Nat) (skip : ¬(b ≤ a ∧ a < b+32)) :
      Block.read32 s.mem b = Block.read32 t.mem b := by
    funext i
    unfold Block.read32 Block.readBytes
    split
    · exact memory _ (by omega)
    rfl
  constructor
  · change registers bank s.mem s.cpu op = registers bank t.mem t.cpu op
    rw [← reg]
    cases op <;> try rfl
    all_goals rw [registers,registers,equal _ miss]
  intro j neq
  change store s op j = store t op j
  cases op <;> try exact memory j neq
  · simp only [store,patch,← reg]
    split
    · apply memory
      change ¬(gpr s.cpu 6 ≤ a ∧ a < gpr s.cpu 6+gpr s.cpu 1) at miss
      omega
    exact memory j neq
  simp only [store,patch,← reg]
  split
  · rfl
  exact memory j neq

/-- Changing one unsampled byte preserves the register path. A write
    may destroy the difference; a string copy must report its source. -/
private theorem repeatPath {image xs : List Op} {pc j}
    (ran : (cursor e bank).Path image pc s xs j u) (same : twins a s t)
    (miss : ∀ x ∈ Cursor.log (step bank) observe s xs, ¬x.touch.samples a) :
    ∃ v, (cursor e bank).Path image pc t xs j v ∧ u.cpu = v.cpu := by
  induction ran generalizing t with
  | nil => exact ⟨_,.nil ..,same.1⟩
  | @cons pc s op rest last u atPc live valid _ ih =>
    rw [Cursor.log,List.forall_mem_cons] at miss
    obtain ⟨v,run,eq⟩ := ih (silent op same miss.1) miss.2
    have go : jump s pc op = jump t pc op := by
      cases op <;> simp only [jump,same.1]
    have safe : permits e t op := by
      change permits e s op at valid
      cases op <;> simp only [permits,← same.1] <;> exact valid
    change (cursor e bank).Path image (jump s pc op) _ _ _ _ at run
    rw [go] at run
    exact ⟨_,.cons atPc live safe run,eq⟩

def atPC (image : List Op) (bank : Bank) (pc : Nat) :=
  ISA.decode (fun e t tr => (cursor e bank).From observe image pc (enter e) tr t) leave some

/-- A machine-level necessity theorem, with no timing hypotheses. -/
theorem observed {image : List Op} {pc : Nat} {tr : List Event} {z : Slice.Entry}
    {spec : Slice.Report} (correct : Implements (atPC image bank pc) (Slice.function spec))
    (legal : (Slice.function spec).pre e) (ran : (atPC image bank pc).returns e z tr)
    (vital : EssentialAt (sector 1) (spec (Slice.base e) (Slice.size e)) e.data a) :
    ∃ x ∈ tr, x.touch.samples a ∧ ∃ r, x = observe r x.op := by
  obtain ⟨alt,agree,diff⟩ := vital
  let b : Slice.Entry := {e with data := alt}
  obtain ⟨t,log,⟨xs,j,path,stop,rfl⟩,rfl,price⟩ := ran
  cases Option.some.inj price
  apply Classical.byContradiction
  intro missing
  have miss : ∀ x ∈ Cursor.log (step bank) observe (enter e) xs, ¬x.touch.samples a := by
    intro x mem reads
    have original {s} (m : x ∈ Cursor.log (step bank) observe s xs) :
        ∃ r, x = observe r x.op := by
      clear mem missing path price
      induction xs generalizing s with
      | nil => contradiction
      | cons op tail ih =>
        rw [Cursor.log,List.mem_cons] at m
        rcases m with eq|h
        · exact ⟨_,eq.trans (by rw [eq];rfl)⟩
        exact ih h
    apply missing
    refine ⟨x,?_,reads,original mem⟩
    rw [Cursor.log_append]
    exact List.mem_append_left _ mem
  have same : twins a (enter e) (enter b) :=
    ⟨rfl,fun i ne => by simpa [sector,enter,b] using congrFun (agree i ne) (0 : Fin 1)⟩
  obtain ⟨u,rerun,eq⟩ := repeatPath path same miss
  have get {s : Slice.Entry} {v : State}
      (h : (Slice.function spec).pre s) (path : (cursor s bank).Path image pc (enter s) xs j v) :
      gpr v.cpu 0 = spec (Slice.base s) (Slice.size s) s.data := by
    have ok : (atPC image bank pc).returns s (leave s v)
        (Cursor.log (step bank) observe (enter s) (xs++[.ret])) :=
      ⟨_,_,⟨xs,j,path,stop,rfl⟩,rfl,rfl⟩
    exact (Prod.mk.inj (correct.result h ok).2).2
  exact diff ((get legal path).symm.trans ((congrArg (fun r => gpr r 0) eq).trans
    (get (s:=b) legal rerun)))

end Accelerando.X86.Vex
