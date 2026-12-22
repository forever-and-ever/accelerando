import Accelerando.Schedule.Refine

namespace Accelerando.Joint

variable {T U R K : Type}

/-- Change the trace presented to a clock without changing any job. -/
def Model.onTrace (m : Model T R) (f : U → T) : Model U R :=
  ⟨m.supply,m.lower ∘ f⟩

theorem Model.Refines.onTrace [DecidableEq R] [DecidableEq K]
    {a : Model T R} {b : Model T K} (inc : a.Refines b) (f : U → T) :
    (a.onTrace f).Refines (b.onTrace f) :=
  ⟨fun t => inc.latency (f t),fun t => inc.train (f t)⟩

/-- One setup can serve several jobs and one transaction can occupy
    several resources. Keep both multiplicities visible. -/
structure Packet (K R : Type) where
  users : List Nat
  tags : List K
  setup : List R := []
  deriving Repr, DecidableEq

namespace Packet

def ticket (color : K → R) (n : Nat) (q : Packet K R) : Job R :=
  let units := q.setup ++ q.tags.map color
  {routes := [⟨1,units.map fun u => {unit := u}⟩],
   needs := q.users.map fun i => {source := n + i, anchor := .start}}

/-- Start edges in both directions require the packet and each user
    to agree on a tick. Stripping the packet layer is Front.refines. -/
def calendar (color : K → R) (bills : T → List (Packet K R)) : Front T R where
  stages t := (bills t).map (ticket color (bills t).length)
  gates t i := (bills t).zipIdx.filterMap fun (q,j) =>
    if i ∈ q.users then some {source := j, anchor := .start} else none

def labels (qs : List (Packet K R)) := qs.flatMap Packet.tags

variable [DecidableEq R]

def tally (color : K → R) (r : R) (tags : List K) :=
  (tags.filter fun k => color k == r).length

private theorem pays (color : K → R) (r : R) (q : Packet K R) (n : Nat)
    (s : Slot R) (ok : (ticket color n q).allows s) :
    tally color r q.tags ≤ meter r s := by
  have mem := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  simp only [ticket,List.mem_singleton] at mem
  rw [meter,mem]
  simp only [demand,List.map_append,List.sum_append]
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  generalize q.tags = tags
  induction tags with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    by_cases h : color k = r
    · simpa [tally,h,Nat.add_comm] using ih
    simpa [tally,h] using ih

private theorem amounts (color : K → R) (r : R) (qs : List (Packet K R)) :
    tally color r (labels qs) = demand (fun q => tally color r q.tags) qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [labels,tally,List.flatMap_cons,List.filter_append,List.length_append,
      demand,List.map_cons,List.sum_cons] at *
    rw [ih]

theorem service {m : Model T R} {color : K → R} {bills : T → List (Packet K R)}
    {t : T} {p : Plan R} (r : R)
    (h : Legal m.supply .single ((m.prepend (calendar color bills)).lower t) p) :
    tally color r (labels (bills t)) ≤ demand (meter r) p := by
  let qs := bills t
  have count : qs.length ≤ p.length := by
    rw [h.length]
    simp [qs,Model.prepend,calendar]
  rw [amounts]
  have split : demand (meter r) p = demand (meter r) (p.take qs.length) +
      demand (meter r) (p.drop qs.length) := by
    conv => lhs; rw [← List.take_append_drop qs.length p]
    simp only [demand,List.map_append,List.sum_append]
  rw [split]
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  apply demand_le (by simp [List.length_take,Nat.min_eq_left count,qs])
  intro i q s get slot
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  rw [List.getElem?_take_of_lt lt] at slot
  obtain ⟨j,job,ok,_⟩ := h.slot slot
  simp only [Model.prepend,calendar] at job
  rw [List.getElem?_append_left (by simpa using lt),List.getElem?_map,get] at job
  cases job
  exact pays color r q _ s ok

/-- Distinct compulsory labels need not use distinct ports. All
    labels with the same color compete for the same capacity. -/
theorem capacity {m : Model T R} {color : K → R} {bills : T → List (Packet K R)}
    {t : T} {qs : List K} (unique : qs.Nodup) (paid : qs ⊆ labels (bills t))
    (r : R) (limit : Nat) (supply : ∀ i, m.supply r i ≤ limit)
    {p : Nat} {tr : Train R}
    (h : Repeats m.supply ((m.prepend (calendar color bills)).lower t) p tr) :
    tr.length * tally color r qs ≤ p * limit := by
  apply h.capacity r limit _ supply
  intro copy mem
  refine Nat.le_trans ?_ (service r (h.copies copy mem))
  apply List.Nodup.length_le_of_subset (unique.filter _)
  intro k hit
  have ⟨seen,matchColor⟩ := List.mem_filter.mp hit
  exact List.mem_filter.mpr ⟨paid seen,matchColor⟩

end Packet
end Accelerando.Joint
