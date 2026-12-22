import Accelerando.Schedule.Appointments

namespace Accelerando.Joint.Scoreboard

variable {K R : Type} {z y : Tile K R} {h k : Nat}

/-- Retire a fixed number of ticks after dispatch. All older work
    must be complete, not just the last instruction's own result. -/
def Dwell (h : Nat) (z : Tile K R) :=
  ∀ b ∈ z, b.front.finish ≤ b.enter+h ∧ b.back.finish ≤ b.enter+h

instance (h : Nat) (z : Tile K R) : Decidable (Dwell h z) := by unfold Dwell; infer_instance

theorem Dwell.append (left : Dwell h z) (right : Dwell h y) : Dwell h (z++y) := by
  intro b hb
  exact (List.mem_append.mp hb).elim (left b) (right b)

theorem Dwell.move (ok : Dwell k z) {f g : Nat} (age : k ≤ h) (delta : g+k ≤ f+h) :
    Dwell h (stretch f g z) := by
  intro b hb
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hb
  have time := ok a mem
  simp only [Beat.front,Beat.back,Beat.stretch,Slot.finish] at time ⊢
  omega

def active (h t : Nat) (z : Tile K R) :=
  demand (fun b => if b.enter ≤ t ∧ t < b.enter+h then 1 else 0) z

def retire (h t : Nat) (z : Tile K R) :=
  demand (fun b => if b.enter+h = t then 1 else 0) z

theorem splitAge (h t : Nat) (z : Tile K R) :
    active (h+1) t z = active h t z + retire h t z := by
  induction z with
  | nil => rfl
  | cons b z ih =>
    simp only [active,retire,demand,List.map_cons,List.sum_cons] at ih ⊢
    split <;> split <;> split <;> omega

variable [DecidableEq K] {s u : File K Nat}

theorem Run.after (ok : Run s u z) (a : Beat K R) (mem : a ∈ z) : s.door ≤ a.enter := by
  induction z generalizing s with
  | nil => contradiction
  | cons b z ih =>
    rcases List.mem_cons.mp mem with rfl|rest
    · exact ok.1.2.2.1
    exact Nat.le_trans ok.1.2.2.1 (ih ok.2 rest)

theorem Run.retirement (ok : Run s u z) (h : Nat) :
    z.Pairwise (fun a b => a.enter+h ≤ b.enter+h) := by
  induction z generalizing s with
  | nil => simp
  | cons b z ih =>
    rw [List.pairwise_cons]
    exact ⟨fun a mem => Nat.add_le_add_right (ok.2.after a mem) _,ih ok.2⟩

variable [DecidableEq R] {cap : Supply R}

/-- Each beat is backed by at least one dispatch token. -/
def Stamped (unit : R) (z : Tile K R) :=
  ∀ b ∈ z, 0 < load b.op.front.uses unit 0

omit [DecidableEq K] in
private theorem charged (r : R) (t : Nat) (tag : Stamped r z) :
    retire 0 t z ≤ load (footprint .single (plan z)) r t := by
  induction z with
  | nil => exact Nat.le_refl _
  | cons b z ih =>
    unfold Stamped at tag
    rw [List.forall_mem_cons] at tag
    have each : (if b.enter+0=t then 1 else 0) ≤ load (b.front.draws .single) r t := by
      split
      · rename_i eq
        subst t
        have one : 1 ≤ load b.op.front.uses r 0 := tag.1
        simpa [load,Beat.front,Slot.draws,Workload.phase,demand,Function.comp_def]
          using one
      exact Nat.zero_le _
    simp only [plan,footprint,List.flatMap_cons,List.cons_append,List.nil_append,load_append]
    exact Nat.add_le_add each (Nat.le_trans (ih tag.2) (Nat.le_add_left _ _))

omit [DecidableEq K] in
theorem queue (unit : R) (rate : Nat) (tag : Stamped unit z)
    (capacity : ∀ t, cap unit t ≤ rate) (ok : Fits cap (footprint .single (plan z))) (h t : Nat) :
    retire h t z ≤ rate ∧ active h t z ≤ h*rate := by
  have issue (k : Nat) : retire k t z ≤ rate := by
    have bound : retire k t z ≤ retire 0 (t-k) z := by
      apply demand_mono
      intro b _
      split <;> split <;> omega
    exact Nat.le_trans bound (Nat.le_trans (charged _ _ tag) (Nat.le_trans (ok _ _) (capacity _)))
  refine ⟨issue h,?_⟩
  induction h with
  | zero =>
    have no (b : Beat K R) : ¬(b.enter ≤ t ∧ t < b.enter) := by omega
    simp [active,no,demand,List.map_const']
  | succ h ih =>
    rw [splitAge,Nat.succ_mul]
    exact Nat.add_le_add ih (issue _)

end Accelerando.Joint.Scoreboard
