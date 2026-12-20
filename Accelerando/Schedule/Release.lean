import Accelerando.Schedule.Drain

namespace Accelerando.Joint.Arbiter
variable {R T : Type} {limit : Nat → Nat} {k : Nat}

/-- A request may offer several placements; all of them must name
    only jobs already exposed by this tick. -/
def Public (limit : Nat → Nat) (tick : Nat) (q : Request R) :=
  ∀ a ∈ q.choices, ∀ entry ∈ a, limit entry.1 ≤ tick

def Dated (limit : Nat → Nat) (b : Board R) :=
  ∀ entry ∈ b, limit entry.1 ≤ entry.2.start

structure Admitted (limit : Nat → Nat) (k : Nat) (scan : Scan R) : Prop where
  pending : ∀ q ∈ scan.waiting, Public limit k q
  issued : Dated limit scan.board

variable [DecidableEq R] {cap : Supply R} {s : Scan R} {q : Request R}

theorem Admitted.offer (ok : Admitted limit k s) (arrived : Public limit k q) :
    Admitted limit k (Arbiter.offer cap k s q) := by
  unfold Arbiter.offer
  dsimp only
  split
  · refine ⟨?_,ok.issued⟩
    simp only [List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨ok.pending,arrived⟩
  next a hit =>
    have chosen : a ∈ q.choices := by
      split at hit
      · exact List.mem_of_find?_eq_some hit
      contradiction
    refine ⟨ok.pending,?_⟩
    intro e mem
    rcases List.mem_append.mp mem with head|tail
    · obtain ⟨entry,yes,rfl⟩ := List.mem_map.mp head
      exact arrived a chosen entry yes
    exact ok.issued e tail

theorem Admitted.round {qs : Offers R} (ok : Admitted limit k s)
    (arrived : ∀ q ∈ qs, Public limit k q) :
    Admitted limit k (qs.foldl (Arbiter.offer cap k) s) := by
  induction qs generalizing s with
  | nil => exact ok
  | cons q qs ih =>
    rw [List.forall_mem_cons] at arrived
    exact ih (ok.offer arrived.1) arrived.2

theorem posted {inputs : List (Offers R)}
    (valid : ∀ i, ∀ q ∈ feed inputs i, Public limit i q) (d : Nat) :
    Dated limit (after cap inputs d).board ∧
      ∀ q ∈ (after cap inputs d).waiting, Public limit d q := by
  induction d with
  | zero => exact ⟨fun _ h => (nomatch h),fun _ h => nomatch h⟩
  | succ d ih =>
    have step : after cap inputs (d+1) = (round cap (after cap inputs d) (feed inputs d)).1 := rfl
    let b := (after cap inputs d).board
    let s : Scan R := {board := b,due :=
      (footprint .single (b.map Prod.snd)).filter fun t => d ≤ t.tick}
    have fresh : Admitted limit d s := ⟨fun _ h => (nomatch h),ih.1⟩
    have incoming : ∀ q ∈ (after cap inputs d).waiting ++ feed inputs d, Public limit d q :=
      List.forall_mem_append.mpr ⟨ih.2,valid d⟩
    have current := fresh.round (cap := cap) incoming
    rw [step]
    simp only [round,time]
    refine ⟨current.issued,fun q mem a hit e seen => ?_⟩
    exact Nat.le_succ_of_le (current.pending q mem a hit e seen)

theorem released {a : Intake T R} {m : Model T R} {x : T} {d : Nat} {p : Plan R}
    (valid : ∀ i, ∀ q ∈ feed (a.arrivals x) i, Public limit i q)
    (ok : result m a x d = some p) {i key : Nat} {s : Slot R}
    (name : (a.keys x)[i]? = some key) (loc : p[i]? = some s) :
    limit key ≤ s.start := by
  unfold result at ok
  dsimp only at ok
  split at ok
  · have eq := (accounted ok).2.2
    have hit : ((a.keys x).zip p)[i]? = some (key,s) := by
      simp only [List.zip,List.getElem?_zipWith,name,loc]
    exact (posted (cap := m.supply) valid d).1 (key,s)
      (eq.mem_iff.mp (List.mem_of_getElem? hit))
  contradiction

end Accelerando.Joint.Arbiter
