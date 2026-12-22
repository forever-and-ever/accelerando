import Accelerando.Results.Dense.Calendar

namespace Accelerando.Dense
open AArch64.Panel V3.Weave Joint

theorem spacing (p q : Nat) (lt : p < q) : beginAt p + 21 ≤ beginAt q := by
  unfold beginAt
  omega

theorem local_order (a b : Bool) :
    (parts sweep a b).Pairwise fun x y => door x ≤ door y := by
  cases a <;> cases b <;> decide +kernel

theorem door_limit {a b : Bool} {v : Part} (mem : v ∈ parts sweep a b) :
    door v ≤ 16 := by
  have cap : ∀ x ∈ parts sweep true true, door x ≤ 16 := by decide +kernel
  apply cap
  rw [parts_mem] at mem ⊢
  cases v <;> simp [live] at mem ⊢ <;> assumption

theorem ordered (φ : Phase) (n origin : Nat) :
    (stream φ n).order.Pairwise fun a b =>
      (marks φ origin a).enter ≤ (marks φ origin b).enter := by
  rw [stream,List.pairwise_flatMap]
  refine ⟨fun p _ => List.pairwise_map.mpr ((local_order _ _).imp ?_),
    List.pairwise_lt_range.imp ?_⟩
  · exact fun {_ _} h => Nat.add_le_add_left h _
  intro p q lt x hx y hy
  obtain ⟨u,up,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  have sep := spacing (origin+p) (origin+q) (by omega)
  have small := door_limit up
  simp only [marks]
  omega

def duration : Kind → Nat
  | .left | .right => 6
  | .mix | .write => 2

theorem service_duration (k : Kind) (z : Nat) : (service k z).duration = duration k := by
  cases k <;> simp [service,duration,V3.route] <;> split <;> rfl

theorem natural (φ : Phase) (k : Kind) (i : Nat) (pure : k = .mix ∨ k = .write) :
    column φ k i = i := by
  rcases pure with rfl | rfl <;> simp [column] <;> omega

/-- Reduce a panel number to one of three positions in the 64-tick
    controller rhythm. No horizon bound on the number of panels. -/
theorem translate (p : Nat) (k : Kind) (i : Nat) :
    time k (32*p+i) = 64*(p/3) + time k (32*(p%3)+i) := by
  have a : (32*p+i)%6 = (32*(p%3)+i)%6 := by omega
  have b : (32*p+i)%2 = (32*(p%3)+i)%2 := by omega
  cases k <;> simp only [time,a,b] <;> omega

def uniformPhase (offset : Fin 8) : Phase := fun _ => offset

def withinWindow (k : Kind) (p i z : Nat) :=
  let d := beginAt p + door (.beat k i)
  let s := time k (32*p+z)
  d ≤ s ∧ s + duration k ≤ d + 42

instance (k : Kind) (p i z : Nat) : Decidable (withinWindow k p i z) := by
  unfold withinWindow
  infer_instance

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem residues (k : Kind) :
    ∀ p : Fin 3, ∀ i : Fin 32, ∀ off : Fin 8,
      withinWindow k p i (column (uniformPhase off) k i) := by
  cases k <;> decide +kernel

theorem lifetime (φ : Phase) (p : Nat) (k : Kind) {i : Nat} (lt : i < 32) :
    withinWindow k p i (column φ k i) := by
  obtain ⟨off,matchPhase⟩ : ∃ off, column (uniformPhase off) k i = column φ k i := by
    cases k with
    | right => exact ⟨φ true,rfl⟩
    | _ => exact ⟨φ false,rfl⟩
  have localTime := residues k ⟨p%3,by omega⟩ ⟨i,lt⟩ off
  simp only [withinWindow,matchPhase,beginAt] at localTime ⊢
  rw [translate]
  omega

theorem residence (φ : Phase) (n origin : Nat) :
    (stream φ n).frame.Resides (marks φ origin) 42 := by
  rintro ⟨p,v⟩ mem
  rw [show (stream φ n).frame.order = (stream φ n).order from rfl,occurrence] at mem
  cases v with
  | beat k i =>
    simp only [marks,Slot.finish,seat,serviceSlot,service_duration]
    exact (lifetime φ (origin+p) k mem.2).2
  | _ => simp [marks,Slot.finish,seat,control,V3.route]

theorem launch_bound (φ : Phase) (p : Nat) (v : Part) {a b : Bool} (h : live a b v) :
    beginAt p + door v ≤ (seat φ p v).start := by
  cases v with
  | beat k i => exact (lifetime φ p k h).1
  | _ => exact Nat.le_refl _

theorem arrives (φ : Phase) (p i : Nat) (k : Kind) (source : k = .left ∨ k = .right) :
    (seat φ p (.beat k i)).finish ≤ (seat φ p (.beat .mix i)).start := by
  have line := same_line φ k i
  have early : (32*p+column φ k i)/6 ≤ (32*p+i)/6 + 1 := by omega
  simp only [seat,Slot.finish,serviceSlot,service_duration,natural φ .mix i (Or.inl rfl)]
  rcases source with rfl | rfl <;> simp only [time,duration] <;> (try split) <;> omega

theorem emits (φ : Phase) (p i : Nat) :
    (seat φ p (.beat .mix i)).finish ≤ (seat φ p (.beat .write i)).start := by
  simp only [seat,Slot.finish,serviceSlot,service_duration,natural φ .mix i (Or.inl rfl),
    natural φ .write i (Or.inr rfl),time,duration]
  omega

theorem together (φ : Phase) (p i : Nat) :
    (seat φ p (.beat .write (twin i))).start = (seat φ p (.beat .write i)).start := by
  have same : (32*p+twin i)/2 = (32*p+i)/2 := by unfold twin; omega
  have mod6 (x : Nat) : x%6/2 = x/2%3 := Nat.mod_mul_right_div_self x 2 3
  have div6 (x : Nat) : x/6 = x/2/3 := (Nat.div_div_eq_div_mul x 2 3).symm
  simp only [seat,serviceSlot,natural φ .write _ (Or.inr rfl),time,mod6,div6,same]

end Accelerando.Dense
