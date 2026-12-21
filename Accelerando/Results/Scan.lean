import Accelerando.Bounds.Program
import Accelerando.Specs.Scan

namespace Accelerando.Scan
open Store

/-- The cursor is private state. The result need not distinguish
    different hits when the caller only asks whether a hit exists. -/
inductive Cursor (n : Nat) where
  | seek (offset : Nat) (remaining : List (Fin n))
  | halt (offset : Nat)

variable {n : Nat}

def offset : Cursor n → Nat
  | .seek i _ | .halt i => i

def next (hit : Byte → Bool) (base : Nat) : Cursor n → Action (Cursor n) Nat Byte Nat
  | .seek i (j::js) => .issue (base+j.val) [base+j.val] fun xs =>
      ([], bif hit (xs.headD 0) then .halt i else .seek (i+1) js)
  | _ => .stop

def scanner (hit : Byte → Bool) (base n : Nat) : Machine (Cursor n) Nat Byte Nat where
  choose s a := next hit base s = a
  permit _ j keys edits := base ≤ j ∧ j < base+n ∧ keys = [j] ∧ edits = []

variable {hit : Byte → Bool} {base : Nat} {x : Memory}

private theorem found (hit : Byte → Bool) (base i : Nat) (js : List (Fin n)) (x : Memory) :
    (scanner hit base n).Ensures (.seek i js) x (fun t y tr =>
      y = x ∧ offset t = i + js.findIdx (fun j => hit (x (base+j.val))) ∧
      tr.length ≤ js.length) := by
  induction js generalizing i with
  | nil => exact Machine.Ensures.stop (fun _ => Iff.rfl) ⟨rfl,rfl,Nat.le_refl _⟩
  | cons j js ih =>
    refine Machine.Ensures.issue (fun _ => Iff.rfl) ⟨by omega, by omega, rfl,rfl⟩ ?_
    cases h : hit (x (base+j.val)) <;> simp only [List.map_cons,List.map_nil,
      List.headD_cons,List.findIdx_cons,h,cond_false,cond_true,overlay,List.foldl_nil]
    · apply (ih (i+1)).mono
      rintro u y tr ⟨rfl,idx,len⟩
      simp only [List.length_cons]
      exact ⟨trivial,by omega,by omega⟩
    exact Machine.Ensures.stop (fun _ => Iff.rfl) (by simp [offset])

abbrev Entry (n : Nat) := Cursor n × Memory

def start (n : Nat) (x : Memory) : Entry n := (.seek 0 (List.finRange n),x)

def contract {A : Type} (hit : Byte → Bool) (base n : Nat) (report : Nat → A) :
    Contract (Entry n) :=
  .observing (fun s => s.1 = .seek 0 (List.finRange n))
    (fun s => (s.2,report (first hit base n s.2))) (fun t => (t.2,report (offset t.1)))

variable {A : Type} {report : Nat → A}

theorem correct : Implements (scanner hit base n).behavior (contract hit base n report) := by
  constructor
  · rintro ⟨s,x⟩ (h : s = _)
    subst s
    exact (found hit base 0 (List.finRange n) x).1.total
  rintro ⟨s,x⟩ ⟨t,y⟩ tr (h : s = _) ran
  subst s
  obtain ⟨rfl,eq,_⟩ := (found hit base 0 (List.finRange n) x).2 t y tr ran
  rw [Nat.zero_add] at eq
  exact Prod.ext rfl (congrArg report eq)

def trial (hit : Byte → Bool) (base n : Nat) (report : Nat → A) :
    Experiment (contract hit base n report) (fun x => report (first hit base n x)) where
  start := start n
  legal _ := rfl
  extract t := report (offset t.1)
  result _ _ post := (Prod.mk.inj post).2

def reads : List Nat → Nat := demand (fun _ => 1)

theorem count (xs : List Nat) : reads xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [reads,demand] at ih ⊢; omega

theorem admitted :
    (trial hit base n report).Replay (sector 1) x reads (scanner hit base n).behavior := by
  apply Machine.replay (write := fun _ => 0) (key := id)
  · rintro _ _ _ _ ⟨_,_,rfl,rfl⟩
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · intro; rfl
  · intro y k same
    simpa [sector,trial,start] using congrFun same ⟨0,by decide⟩
  · intros; rfl

/-- Worst-case byte probes, with genuine early exit and no padding reads. -/
theorem optimal (absent : first hit base n x = n) (fires : ∃ c, hit c = true)
    (separates : ∀ i ≤ n, report i = report n → i = n) :
    WorstOptimal (contract hit base n report)
      ((trial hit base n report).Replay (sector 1) x reads) reads
      (scanner hit base n).behavior n := by
  refine ⟨correct,admitted,?_,?_⟩
  · rintro tr ⟨⟨s,x⟩,⟨t,y⟩,(h : s = _),ran⟩
    subst s
    rw [count]
    simpa only [List.length_finRange] using
      ((found hit base 0 (List.finRange n) x).2 t y tr ran).2.2
  intro q allowed ok
  let e := trial hit base n report
  apply e.force x ok
  intro t tr ran
  have le := (e.replay_iff (basis (by decide : 0 < 1) absent fires report separates) ok).mp
    allowed t tr ran
  simp only [basis,Basis.sensitive,sectors,List.length_range',Nat.div_one] at le
  split at le <;> omega

theorem jsonOptimal (base n : Nat) :
    WorstOptimal (contract escape base n id)
      ((trial escape base n id).Replay (sector 1) (fun _ => 97) reads) reads
      (scanner escape base n).behavior n :=
  optimal (miss.mpr (by intro; rfl)) ⟨34,rfl⟩ (by simp)

def clear (n i : Nat) := decide (i = n)

theorem asciiOptimal (base n : Nat) :
    WorstOptimal (contract high base n (clear n))
      ((trial high base n (clear n)).Replay (sector 1) (fun _ => 0) reads) reads
      (scanner high base n).behavior n :=
  optimal (miss.mpr (by intro; rfl)) ⟨255,rfl⟩ (by simp [clear])

end Accelerando.Scan
