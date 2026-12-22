import Accelerando.Models.V3.Transport
import Accelerando.Bounds.Steering

namespace Accelerando.V3.Anvil
open Joint

/-- A cap on the same result resource used by the four-slot machine.
    No new scheduling rules and no change of instruction semantics. -/
def Quota (plan : Scalar.Plan) (slots : Nat) :=
  ∀ tick, load (footprint .single plan) .result tick ≤ slots

variable {n k i d : Nat} {t : Table n} {e : Op n}

def triad (events : List (Op n)) (d : Nat) :=
  ∃ plan, let t : Table n := ⟨events,plan⟩
          (backend .ports).Run t.path plan d ∧ Quota plan 3 ∧ t.allows d 0 (fun _ => 0) events

theorem triad.relax {es : List (Op n)} (h : triad es d) : meets .ports es d := by
  obtain ⟨p,run,_,allows⟩ := h
  exact ⟨p,run,allows⟩

theorem triad.later {es : List (Op n)} (h : triad es d) (le : d ≤ k) : triad es k := by
  obtain ⟨p,h,cap,ok⟩ := h
  exact ⟨p,⟨h.legal,fun s m => Nat.le_trans (h.done s m) le⟩,cap,Table.later ok le⟩

structure Issued (t : Table n) (d k : Nat) : Prop where
  jobs : (backend .ports).Run t.path t.slots d
  results : Quota t.slots k

namespace Table

def form (t : Table n) := Scalar.formAt t.path

def visible (t : Table n) (j : Fin 8) (p : Scalar.Port) := t.served p j

def scalar (t : Table n) (j : Fin 8) (ticks i : Nat) (s : Slot V3.Unit) :=
  if s.start < ticks ∧ t.form i ≠ .wide then
    t.visible j (i,false) ++ t.visible j (i,true)
  else []

def vector (t : Table n) (i : Nat) (s : Slot V3.Unit) :=
  if s.start = 0 ∧ t.form i = .wide then [i] else []

def first (t : Table n) (j : Fin 8) (ticks : Nat) := collect t.slots (t.scalar j ticks)
def early (t : Table n) := collect t.slots t.vector
def lanes (t : Table n) (j : Fin 8) := t.early.flatMap fun i => t.visible j (i,false)

theorem size (t : Table n) (j p) :
    (t.visible j p).length ≤ Scalar.width (t.form p.1) p.2 := t.fits j p

theorem lane_count (t : Table n) (j) : (t.lanes j).length ≤ 2*t.early.length := by
  unfold lanes
  generalize t.early = keys
  induction keys with
  | nil => simp
  | cons i is ih =>
    have a := t.size j (i,false)
    dsimp only at a
    have b : Scalar.width (t.form i) false ≤ 2 := by cases t.form i <;> decide
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem slot {j : Fin 8} {p : Scalar.Port} {r : Fin n}
    (h : Issued t d k) (hit : r ∈ t.visible j p) :
    ∃ s, t.slots[p.1]? = some s ∧ t.reply p = s.start + Scalar.delay (t.form p.1) := by
  have nonzero := Nat.lt_of_lt_of_le (List.length_pos_of_mem hit) (t.size j p)
  cases e : t.path[p.1]? with
  | none => simp [form,Scalar.formAt,e,Scalar.width] at nonzero
  | some u =>
    obtain ⟨s,paid⟩ := h.jobs.scheduled e
    exact ⟨s,paid,by simp [reply,Scalar.due,paid,form]⟩

theorem arrived {j : Fin 8} {p : Scalar.Port} {ticks : Nat}
    (h : Issued t d k) (scalarOnly : t.form p.1 ≠ .wide)
    (onTime : t.reply p < ticks+4) : t.visible j p ⊆ t.first j ticks := by
  intro r hit
  obtain ⟨s,paid,price⟩ := slot h hit
  have min : 4 ≤ Scalar.delay (t.form p.1) := by cases t.form p.1 <;> decide
  apply mem_collect (f := t.scalar j ticks) paid
  rw [scalar,if_pos (And.intro (by omega) scalarOnly)]
  cases p with
  | mk i b => cases b
              · exact List.mem_append_left _ hit
              exact List.mem_append_right _ hit

theorem first_wave {j : Fin 8} {p : Scalar.Port} {ticks : Nat}
    (h : Issued t d k) (small : ticks ≤ 4)
    (onTime : t.reply p < ticks+4) : t.visible j p ⊆ t.first j ticks := by
  refine arrived h ?_ onTime
  intro wide
  change t.form p.1 = .wide at wide
  unfold reply Scalar.due at onTime
  rw [show Scalar.formAt t.path p.1 = .wide from wide,Scalar.delay] at onTime
  omega

theorem giant {j : Fin 8} {p : Scalar.Port} (h : Issued t d k)
    (isWide : t.form p.1 = .wide) (onTime : t.reply p ≤ 8) :
    t.visible j p ⊆ t.lanes j := by
  intro r hit
  obtain ⟨s,paid,price⟩ := slot h hit
  rw [isWide,Scalar.delay] at price
  have first : p.1 ∈ t.early :=
    mem_collect (f := t.vector) paid (by simp [vector,isWide,show s.start = 0 by omega])
  apply List.mem_flatMap.mpr
  refine ⟨_,first,?_⟩
  have size := t.size j p
  rw [isWide] at size
  cases p with
  | mk i b =>
    cases b
    · exact hit
    exact False.elim (Nat.not_lt_of_ge size (List.length_pos_of_mem hit))

end Table
end Accelerando.V3.Anvil
