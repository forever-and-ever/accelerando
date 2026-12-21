import Accelerando.Results.Utf8.Serial
import Accelerando.Results.Utf8.Hot

namespace Accelerando.Utf8
open Joint

namespace Fresh
variable {p : Pool} {b r w : Nat → Nat} {n d : Nat} {x : Stream}

def keep (b w : Nat → Nat) (x : Stream) (i : Nat) :=
  if result b w i (x i) = 1 then w i else 0

abbrev good (b w : Nat → Nat) (x : Stream) (n : Nat) :=
  demand (keep b w x) (List.range n)

abbrev bad (b w : Nat → Nat) (x : Stream) (n : Nat) :=
  Pool.missing w (keep b w x) n

theorem partition (b w : Nat → Nat) (x : Stream) (n : Nat) :
    good b w x n + bad b w x n = demand w (List.range n) := by
  unfold good bad Pool.missing
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ,demand_append,demand_append,demand_append]
    have row : keep b w x i ≤ w i := by unfold keep; split <;> omega
    simp only [demand,List.map_singleton,List.sum_singleton] at ih ⊢
    omega

/-- Even the credits for an immediate rejection are given away. -/
theorem mandatory (sorted : ∀ i j, i ≤ j → r i ≤ r j)
    (run : Challenge p r b w x n d) :
    p.frontier r (keep b w x) n ≤ d*p.channels := by
  refine Pool.Rival.floor run sorted (fun _ j => j) (fun _ _ _ h => h) ?_
  intro i _ j hj
  unfold keep at hj
  split at hj
  · next yes => exact essential yes hj
  omega

abbrev Basin (p : Pool) (t d g b u : Nat) :=
  Margin (9*p.channels) p.latency t d (9*g) (9*b+200*u)

/-- No location independence. There may be only one malformed call
    carrying the entire allowance, or many small rejected records. -/
theorem serialMix (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 16)
    (size : Large b w n) (sorted : ∀ i j, i ≤ j → r i ≤ r j) :
    ∃ t, Serial s h r b w n t ∧ ∀ x d, Challenge p r b w x n d →
      Basin p t d (good b w x n) (bad b w x n) n := by
  obtain ⟨_,ok,bound⟩ := serialPlan proof s h size r
  exact ⟨_,ok,fun _ _ run => p.basin r w _ bound (mandatory sorted run)⟩

theorem pipelineMix (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 16)
    (size : Large b w n) :
    ∃ t, Online s h ready b w n t ∧ ∀ x d, Challenge p ready b w x n d →
      Basin p t d (good b w x n) (bad b w x n) 1 := by
  have sorted : ∀ i j, i ≤ j → ready i ≤ ready j := fun _ _ _ => Nat.le_refl _
  refine ⟨_,policy proof s h size sorted,?_⟩
  intro x d run
  apply p.basin ready w _ _ (mandatory sorted run)
  unfold Convoy.deadline Convoy.boundary ready
  rw [Pool.Booking.full,Nat.one_mul]
  exact Nat.le_trans ((route s h).scale.cost _ _) (Nat.add_le_add_right (p.volume ready w n) _)

theorem region {t g b u : Nat} (h : Basin p t d g b u)
    (long : 512*u ≤ g+b) (clean : 19*b ≤ g) : 10*t ≤ 11*d :=
  h.compete (Nat.mul_pos (by decide) p.openLane) (by omega)

theorem expected {I : Type} (xs : List I) (mass : I → Nat) {t d g b u : I → Nat}
    (h : ∀ i ∈ xs, Basin p (t i) (d i) (g i) (b i) (u i))
    (long : 512*total xs mass u ≤ total xs mass g + total xs mass b)
    (clean : 19*total xs mass b ≤ total xs mass g) :
    10*total xs mass t ≤ 11*total xs mass d := by
  apply region _ long clean (p:=p)
  have pool := Margin.weighted xs mass (w:=fun i => 9*g i) (a:=fun i => 9*b i+200*u i) h
  rw [total_add xs mass (fun i => 9*b i) (fun i => 200*u i),
    total_mul,total_mul,total_mul] at pool
  exact pool

end Fresh

namespace Hot
variable {e : Caller} {w : Nat → Nat}

def Serial (p : Implementation) (e : Caller) (n d : Nat) :=
  ∃ t, d = demand t (List.range n) ∧ ∀ i, i < n → Witness p (fun _ => e i) 1 (t i)

/-- Wait through the full retirement of each call. The rival
    need not wait and may even fuse calls. -/
theorem serialBound {p : Implementation} (route : Route p) (hot : Eligible e w) (n : Nat) :
    ∃ t, Serial p e n t ∧ 2*t = work w n + 37*n ∧
      ∀ d, Rival e n d → Margin 2 1 t d (work w n) (37*n) := by
  let cost := fun i => opening (fun _ => w i) 1 + 19
  have eq : 2*demand cost (List.range n) = work w n + 37*n := by
    induction n with
    | zero => rfl
    | succ j ih =>
      rw [List.range_succ,demand_append,roll,Nat.mul_succ]
      have tail : demand cost [j] = (16*(w j+1)+1)/2+19 := by
        change opening (fun _ => w j) 1 + 19 = _
        rw [opening,uniform,Nat.one_mul]
      rw [tail,loads]
      omega
  refine ⟨_,⟨cost,rfl,fun i _ => admit route (w:=fun _ => w i) (fun _ => hot i) 1⟩,eq,?_⟩
  intro d rival
  have := (exactLoad hot n d).mp rival
  constructor <;> omega

end Hot
end Accelerando.Utf8
