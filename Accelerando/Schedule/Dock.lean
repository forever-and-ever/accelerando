import Accelerando.Bounds.Fresh
import Accelerando.Schedule.Booking
import Accelerando.Schedule.Pattern

namespace Accelerando.Joint

/-- A coupling invariant at the actual job starts. -/
structure Tether (q : Nat) (start ready stamp : Nat → Nat) (io : Station.Record Nat)
    (consumed : Nat := q) : Prop where
  before : ∀ j, j < q → ∃ t, (.request j,t) ∈ io ∧ stamp t < start j
  wait : ∀ ks t, (.demand ks,t) ∈ io → ∀ k ∈ ks, k < q ∧ ready k ≤ stamp t
  seen : ∀ j, j < consumed → ∃ ks t, (.demand ks,t) ∈ io ∧ j ∈ ks

namespace Tether
variable {q consumed : Nat} {a b c f g h : Nat → Nat} {io : Station.Record Nat}

theorem warp (ok : Tether q a b c io consumed)
    (early : ∀ t k, c t < a k → f t < g k)
    (late : ∀ k t, b k ≤ c t → h k ≤ f t) :
    Tether q g h id (io.map (Prod.map id f)) consumed := by
  constructor
  · intro k hk
    obtain ⟨t,mem,lt⟩ := ok.before k hk
    exact ⟨f t,List.mem_map.mpr ⟨(_,t),mem,rfl⟩,early t k lt⟩
  · intro ks t mem k hk
    obtain ⟨⟨u,v⟩,hu,eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ : u = Probe.demand ks ∧ f v = t := Prod.mk.inj eq
    have hit := ok.wait ks v hu k hk
    exact ⟨hit.1,late k _ hit.2⟩
  intro k hk
  obtain ⟨ks,t,mem,paid⟩ := ok.seen k hk
  exact ⟨ks,f t,List.mem_map.mpr ⟨(_,t),mem,rfl⟩,paid⟩

end Tether

variable {R G : Type} [DecidableEq R] [DecidableEq G]

/-- Joint feasibility, independent of the particular construction.
    No latency term is tacked onto an otherwise independent schedule. -/
structure Dock (p : Pool) (cap : Supply R) (r w : Nat → Nat)
    (tape : Nat → Station.Tape Nat G R) (n d : Nat) (plan : Nat → Plan R)
    (fill : Pool.Key → p.Fill) (consumed : Nat → Nat := w) : Prop where
  core : Batch cap (fun i => Station.tasks (tape i)) plan (List.range n) d
  openAt : ∀ i, i < n → Service.From (r i) (plan i)
  pool : p.Ledger r n d (Pool.active w n) fill
  link : ∀ i, i < n → Tether (w i) (fun j => (fill (i,j)).start)
    (fun j => (fill (i,j)).ready) id (Station.log (tape i) (plan i)) (consumed i)

omit [DecidableEq G] in
theorem Batch.disjoint {n d : Nat} {jobs : Nat → List (Job R)} {plan : Nat → Plan R}
    {cap : Supply R} (ok : ∀ i, i < n → Legal cap .single (jobs i) (plan i))
    (instant : ∀ i, i < n → Cadence.Immediate (plan i))
    (done : ∀ i, i < n → Done (plan i) d)
    (apart : ∀ i j, i < j → j < n → ∀ x ∈ plan i, ∀ y ∈ plan j, x.start ≠ y.start) :
    Batch cap jobs plan (List.range n) d := by
  refine ⟨fun i hi => ok i (List.mem_range.mp hi),?_,?_⟩
  · intro r t
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have step (i : Nat) (hi : i < n) := Nat.lt_succ_of_lt hi
      have prev := ih (fun i h => ok i (step i h)) (fun i h => instant i (step i h))
        (fun i h => done i (step i h)) (fun i j h g => apart i j h (step j g))
      let xs := (List.range n).flatMap plan
      have cut : (List.range (n+1)).flatMap plan = xs ++ plan n := by
        simp [xs,List.range_succ]
      rw [cut,footprint,List.flatMap_append,load_append]
      change load (footprint .single xs) r t + load (footprint .single (plan n)) r t ≤ _
      by_cases busy : ∃ y ∈ plan n, y.start = t
      · obtain ⟨y,hy,rfl⟩ := busy
        have immediate : Cadence.Immediate xs := by
          intro v hv
          obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hv
          exact instant i (step i (List.mem_range.mp hi)) v mem
        have alone : ∀ v ∈ xs, v.start ≠ y.start := by
          intro v hv
          obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hv
          exact apart i n (List.mem_range.mp hi) (by omega) v mem y hy
        rw [immediate.idle alone,Nat.zero_add]
        exact (ok n (by omega)).resources r _
      rw [(instant n (by omega)).idle (t:=t) (fun y hy eq => busy ⟨y,hy,eq⟩),Nat.add_zero]
      exact prev
  intro v hv
  obtain ⟨i,hi,hv⟩ := List.mem_flatMap.mp hv
  exact done i (List.mem_range.mp hi) v hv

end Accelerando.Joint
