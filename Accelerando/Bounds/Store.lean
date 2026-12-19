import Accelerando.Bounds.Experiment
import Accelerando.Bounds.Write

namespace Accelerando.Store

/-- Control can choose a helper, branch or address from all private state.
    One event reads before it writes. Stack, constants and output use the
    same address space as input. -/
inductive Action (S K V E : Type) where
  | stop
  | fault
  | issue (event : E) (keys : List K) (resume : List V → List (K × V) × S)

structure Machine (S K V E : Type) where
  choose : S → Action S K V E → Prop
  permit : S → E → List K → List (K × V) → Prop

variable {S K V E : Type} [DecidableEq K]

def overlay (m : K → V) (edits : List (K × V)) :=
  edits.foldl (fun x pair k => if k = pair.1 then pair.2 else x k) m

theorem untouched {k : K} (m : K → V) (edits : List (K × V))
    (h : k ∉ edits.map Prod.fst) : overlay m edits k = m k := by
  induction edits generalizing m with
  | nil => rfl
  | cons edit rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    exact (ih _ h.2).trans (if_neg h.1)

theorem agree {x y : K → V} {k : K} (edits : List (K × V))
    (h : k ∉ edits.map Prod.fst → x k = y k) : overlay x edits k = overlay y edits k := by
  induction edits generalizing x y with
  | nil => exact h (by simp)
  | cons edit rest ih =>
    unfold overlay
    rw [List.foldl_cons, List.foldl_cons]
    apply ih
    intro miss
    by_cases eq : k = edit.1
    · simp [eq]
    simp [eq, h (by simp [eq,miss])]

namespace Machine

inductive Returns (m : Machine S K V E) : S → (K → V) → S → (K → V) → List E → Prop where
  | stop {s x} : m.choose s .stop → Returns m s x s x []
  | issue {s x e ks f edits u t y tr} :
      m.choose s (.issue e ks f) → f (ks.map x) = (edits,u) → m.permit s e ks edits →
      Returns m u (overlay x edits) t y tr → Returns m s x t y (e::tr)

/-- Inductive, so every choice must descend. A single illegal write or
    a divergent alternative loses even when immediate return is possible. -/
inductive Must (m : Machine S K V E) : S → (K → V) → Prop where
  | step {s x} : (∃ a, m.choose s a) → ¬m.choose s .fault →
      (∀ e ks f, m.choose s (.issue e ks f) → m.permit s e ks (f (ks.map x)).1) →
      (∀ e ks f, m.choose s (.issue e ks f) →
        Must m (f (ks.map x)).2 (overlay x (f (ks.map x)).1)) → Must m s x

def behavior (m : Machine S K V E) : Behavior (S × (K → V)) (List E) where
  returns a b := m.Returns a.1 a.2 b.1 b.2
  fails a := ¬m.Must a.1 a.2

variable {m : Machine S K V E} {s t : S} {x y : K → V} {tr : List E}

theorem Must.total (ok : m.Must s x) : m.behavior.Total (s,x) := by
  refine ⟨fun bad => bad ok,?_⟩
  induction ok with
  | @step s x progress safe legal _ ih =>
    obtain ⟨a,ha⟩ := progress
    cases a with
    | stop => exact ⟨(s,x),[],.stop ha⟩
    | fault => contradiction
    | issue e ks f =>
      obtain ⟨t,tr,rest⟩ := ih e ks f ha
      exact ⟨t,e::tr,.issue ha rfl (legal e ks f ha) rest⟩

/-- Capacity in cells per event, including dispatches with no memory
    operands. It is independent of the machine's access permissions. -/
def Pays (m : Machine S K V E) (read write : E → Nat) :=
  ∀ s e ks edits, m.permit s e ks edits →
    ks.length ≤ read e ∧ edits.length ≤ write e

variable {read write : E → Nat}

/-- One observation may cover several cells, and different observations
    may overlap. Writes still update individual cells. -/
def Funds {J : Type} (m : Machine S K V E) (covers : J → K → Prop) (read write : E → Nat) :=
  ∀ s e ks edits, m.permit s e ks edits → ∃ probes : List J,
    probes.length ≤ read e ∧ edits.length ≤ write e ∧
    ∀ k ∈ ks, ∃ j ∈ probes, covers j k

omit [DecidableEq K] in
theorem Pays.singleton (paid : m.Pays read write) : m.Funds Eq read write := by
  intro s e ks edits legal
  obtain ⟨rd,wr⟩ := paid s e ks edits legal
  exact ⟨ks,rd,wr,fun k hk => ⟨k,hk,rfl⟩⟩

/-- Replay the same choices and edits. A write updates the store
    underneath all later observations, regardless of overlap. -/
theorem Returns.covered {J : Type} {covers : J → K → Prop} (run : m.Returns s x t y tr)
    (paid : m.Funds covers read write) :
    ∃ seen : List J, ∃ edits : List (K × V),
      seen.length ≤ demand read tr ∧ edits.length ≤ demand write tr ∧
      y = overlay x edits ∧ ∀ z : K → V, (∀ j ∈ seen, ∀ k, covers j k → x k = z k) →
        m.Returns s z t (overlay z edits) tr := by
  induction run with
  | stop halt => exact ⟨[],[],Nat.zero_le _,Nat.zero_le _,rfl,fun _ _ => .stop halt⟩
  | @issue s x e ks f edits u t y tr choice effect legal _ ih =>
    obtain ⟨seen,rest,rd,wr,out,again⟩ := ih
    obtain ⟨probes,reads,writes,cover⟩ := paid _ _ _ _ legal
    refine ⟨probes ++ seen, edits ++ rest, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append]
      exact Nat.add_le_add reads rd
    · rw [List.length_append]
      exact Nat.add_le_add writes wr
    · simpa [overlay] using out
    intro z same
    have eq : ks.map z = ks.map x := by
      apply List.map_congr_left
      intro k hk
      obtain ⟨j,hj,inside⟩ := cover k hk
      exact (same j (List.mem_append_left _ hj) k inside).symm
    rw [show overlay z (edits ++ rest) = overlay (overlay z edits) rest from List.foldl_append]
    refine .issue choice (by rw [eq]; exact effect) legal (again _ ?_)
    intro j hj k inside
    exact agree edits fun _ => same j (List.mem_append_right _ hj) k inside

theorem Returns.replay (run : m.Returns s x t y tr) (paid : m.Pays read write) :
    ∃ seen : List K, ∃ edits : List (K × V),
      seen.length ≤ demand read tr ∧ edits.length ≤ demand write tr ∧
      y = overlay x edits ∧ ∀ z : K → V, (∀ k ∈ seen, x k = z k) →
        m.Returns s z t (overlay z edits) tr := by
  obtain ⟨seen,edits,rd,wr,out,again⟩ := run.covered paid.singleton
  refine ⟨seen,edits,rd,wr,out,fun z same => again z ?_⟩
  rintro k hk _ rfl
  exact same k hk

theorem scale (f : E → Nat) (width : Nat) (tr : List E) :
    demand (fun e => width * f e) tr = width * demand f tr := by
  induction tr with
  | nil => simp [demand]
  | cons _ _ ih =>
    simp only [demand, List.map_cons, List.sum_cons, Nat.mul_add] at *
    rw [ih]

theorem Returns.written {width : Nat} (run : m.Returns s x t y tr)
    (paid : m.Pays read (fun e => width * write e)) : Written x y width write tr := by
  obtain ⟨_,edits,_,wr,rfl,_⟩ := run.replay paid
  refine ⟨edits.map Prod.fst, fun k miss => (untouched x edits miss).symm, ?_⟩
  rw [List.length_map]
  rw [scale] at wr
  exact wr

end Machine
end Accelerando.Store
