import Accelerando.Bounds.Sluice
import Accelerando.Core.Quantile

namespace Accelerando.Joint

variable {X K V A : Type} {s : Sluice}

namespace Sluice

def arrival (s : Sluice) (i : Nat) := s.fire (fun _ => 0) i + s.transit

theorem arrivalMono (s : Sluice) {i j : Nat} (le : i ≤ j) : s.arrival i ≤ s.arrival j :=
  Nat.add_le_add_right (s.ordered _ le) _

/-- Crop the ledger at an observation time. No obligation to
    preserve the original order or retain late keys. -/
theorem Fits.trim {need keep : K → Prop} {start : K → Nat} {d t : Nat}
    (ok : s.Fits need start d)
    (byTime : ∀ k, keep k → need k ∧ start k + s.transit ≤ t) :
    s.Fits keep start t := by
  refine ⟨fun k hk => (byTime k hk).2,?_⟩
  intro b hb
  obtain ⟨f,paid,same⟩ := ok.holds _ hb
  refine ⟨f,⟨?_,fun x y hx hy => paid.separate x y (byTime x hx).1 (byTime y hy).1⟩,
    fun k hk => same k (byTime k hk).1⟩
  intro k hk
  rw [Pool.Fill.ready,same k (byTime k hk).1]
  exact Nat.le_trans (Nat.add_le_add_left (s.returns b hb) _) (byTime k hk).2

theorem Fits.nth {need : K → Prop} {start : K → Nat} {d i t : Nat}
    (ok : s.Fits need start d) (keys : List K) (distinct : keys.Nodup)
    (more : i < keys.length) (early : ∀ k ∈ keys, need k ∧ start k ≤ t) :
    s.arrival i ≤ t + s.transit := by
  obtain ⟨j,m,u,path,h,eq⟩ := s.tight (fun _ => 0) i
  have cut := ok.trim (keep:=fun k => k ∈ keys) (t:=t+s.transit)
    (fun k hk => ⟨(early k hk).1,Nat.add_le_add_right (early k hk).2 _⟩)
  rw [arrival,eq]
  exact cut.cost path keys distinct (by omega) (fun _ h => ⟨h,Nat.zero_le _⟩)

end Sluice

/-- A deterministic strategy modulo its externally visible behavior.
    Speculation counts, even if the response is eventually discarded. -/
structure Acquisition (s : Sluice) (read : X → K → V) (answer : X → A) where
  keys : X → List K
  unique : ∀ x, (keys x).Nodup
  start : X → K → Nat
  deadline : X → Nat
  paid : ∀ x, s.Fits (fun k => k ∈ keys x) (start x) (deadline x)
  replay : ∀ x, DeterminesAt read answer x (keys x)
  causal : ∀ x y t,
    (∀ k ∈ keys x, start x k + s.transit ≤ t → read x k = read y k) →
    ∀ k ∈ keys x, start x k ≤ t → k ∈ keys y ∧ start x k = start y k

theorem Acquisition.price {read : X → K → V} {answer : X → A} {p : Pool}
    (a : Acquisition s read answer) (rate : s.Rate p) (x : X) :
    (a.keys x).length*p.latency ≤ a.deadline x*p.channels := by
  obtain ⟨b,hb,tight⟩ := rate.tight
  obtain ⟨_,paid,_⟩ := (a.paid x).holds _ hb
  have low := paid.window _ (a.unique x) (a:=0) (fun k hk => ⟨hk,Nat.zero_le _⟩)
  rw [Nat.sub_zero] at low
  apply Nat.le_of_mul_le_mul_right _ b.openLane
  rw [Nat.mul_assoc,Nat.mul_right_comm (a.deadline x)]
  have step := Nat.mul_le_mul_left (a.keys x).length tight
  rw [← Nat.mul_assoc _ b.latency] at step
  exact Nat.le_trans step (Nat.mul_le_mul_right _ low)

structure Ambush (read : X → K → V) (answer : X → A) (base : X) (fault : K → X)
    (keys : List K) : Prop where
  unique : keys.Nodup
  localize : ∀ k ∈ keys, ∀ j, j ≠ k → read base j = read (fault k) j
  changes : ∀ k ∈ keys, answer base ≠ answer (fault k)

namespace Ambush
variable {read : X → K → V} {answer : X → A} {base : X} {fault : K → X}
  {ks : List K} (h : Ambush read answer base fault ks) (a : Acquisition s read answer)
include h

theorem sees {k : K} (mem : k ∈ ks) : k ∈ a.keys base :=
  (a.replay base).mustObserve ⟨fault k,h.localize k mem,h.changes k mem⟩

theorem coupled {k : K} (mem : k ∈ ks) :
    ∀ j ∈ a.keys base, a.start base j < a.start base k+s.transit →
      j ∈ a.keys (fault k) ∧ a.start base j = a.start (fault k) j := by
  intro j used lt
  refine a.causal base (fault k) (a.start base k+s.transit-1) ?_ j used (by omega)
  intro d _ early
  apply h.localize k mem
  rintro rfl
  have := s.flight
  omega

/-- Rank only the unchanged run. Every corruption inherits its own
    prefix, not necessarily a common order after discovery. -/
theorem profile :
    ∃ order : List K, order.Perm ks ∧ ∀ i (hi : i < order.length),
      i+1 ≤ (a.keys (fault order[i])).length ∧
      s.arrival i ≤ a.deadline (fault order[i]) := by
  let le := fun u v => decide (a.start base u ≤ a.start base v)
  let order := ks.mergeSort le
  have perm : order.Perm ks := List.mergeSort_perm ..
  have sorted : order.Pairwise (fun x y => le x y = true) :=
    List.pairwise_mergeSort (by simp [le]; intro; intros; omega) (by simp [le]; intros; omega) ks
  refine ⟨order,perm,?_⟩
  intro i hi
  let k := order[i]
  have mem : k ∈ ks := perm.subset (List.getElem_mem hi)
  have same := h.coupled a mem
  have first (u : K) (hu : u ∈ order.take (i+1)) :
      u ∈ a.keys base ∧ a.start base u ≤ a.start base k := by
    refine ⟨h.sees a (perm.subset (List.mem_of_mem_take hu)),?_⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp hu
    rcases Nat.lt_or_eq_of_le (show j ≤ i by omega) with lt|eq
    · exact of_decide_eq_true (List.pairwise_iff_getElem.mp sorted j i (by omega) hi lt)
    subst j; exact Nat.le_refl _
  have pos := s.flight
  have unique := (perm.symm.nodup h.unique).sublist (List.take_sublist (i+1) order)
  have count : (order.take (i+1)).length = i+1 := List.length_take_of_le hi
  constructor
  · rw [← count]
    apply unique.length_le_of_subset
    intro u hu
    obtain ⟨read,le⟩ := first u hu
    exact (same u read (by omega)).1
  have cut := (a.paid base).nth _ unique (i:=i) (by omega) first
  obtain ⟨used,eq⟩ := same k (h.sees a mem) (by omega)
  rw [eq] at cut
  exact Nat.le_trans cut ((a.paid _).done _ used)

theorem bill : Quantile ks (a.deadline ∘ fault) s.arrival := by
  obtain ⟨order,perm,hit⟩ := h.profile a
  exact ⟨order,perm,fun i hi => (hit i hi).2⟩

theorem volume :
    ks.length*(ks.length+1) ≤ 2*demand (fun j => (a.keys (fault j)).length) ks := by
  obtain ⟨order,perm,hit⟩ := h.profile a
  have work : Quantile ks (fun j => (a.keys (fault j)).length) (·+1) :=
    ⟨order,perm,fun i hi => (hit i hi).1⟩
  have triangle (i : Nat) : i*(i+1) = 2*demand (·+1) (List.range i) := by
    induction i with
    | zero => simp [demand]
    | succ i ih =>
      rw [List.range_succ,demand_append,Nat.succ_mul,Nat.mul_succ i (i+1),ih]
      change _ = 2*(_+(i+1))
      omega
  rw [triangle]
  exact Nat.mul_le_mul_left _ work.uniform

theorem rankCost {p : Pool} (rate : s.Rate p) :
    Quantile ks (fun j => a.deadline (fault j)*p.channels) (fun i => (i+1)*p.latency) := by
  obtain ⟨order,perm,hit⟩ := h.profile a
  exact ⟨order,perm,fun i hi =>
    Nat.le_trans (Nat.mul_le_mul_right _ (hit i hi).1) (a.price rate _)⟩

theorem volumeCost {p : Pool} (rate : s.Rate p) :
    ks.length * p.latency ≤ a.deadline base*p.channels ∧
    ks.length*(ks.length+1)*p.latency ≤
      2*demand (a.deadline ∘ fault) ks * p.channels := by
  have unit := a.price rate
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul_right _
      (h.unique.length_le_of_subset fun _ mem => h.sees a mem)) (unit _)
  refine Nat.le_trans (Nat.mul_le_mul_right _ (h.volume a)) ?_
  rw [Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_comm _ p.latency,Nat.mul_comm _ p.channels,← demand_mul,← demand_mul]
  exact demand_mono fun k _ => by rw [Nat.mul_comm,Nat.mul_comm p.channels]; exact unit _

/-- A prior cap measured in integer mass units; the strategy's seed
    may have different weights, independently of the hidden error. -/
theorem lottery {I : Type} (seeds : List I) (weight : I → Nat)
    (draw : I → Acquisition s read answer)
    {mass : K → Nat} {u k : Nat} (limit : ∀ j ∈ ks, mass j ≤ u)
    (used : k ≤ ks.length) (enough : k*u ≤ demand mass ks) :
    demand weight seeds * (u*demand s.arrival (List.range k) +
      (demand mass ks-k*u)*s.arrival k) ≤
      Accelerando.total ks mass (fun j => Accelerando.total seeds weight (fun i => (draw i).deadline (fault j))) :=
  Quantile.mixture seeds weight (fun i => (draw i).deadline ∘ fault)
    (fun i _ => (h.bill (draw i)).capped (fun _ _ le => s.arrivalMono le) limit used enough)

end Ambush
end Accelerando.Joint
