import Accelerando.Schedule.Clear
import Accelerando.Schedule.Pattern

namespace Accelerando.Joint.Scoreboard

variable {G R : Type} [DecidableEq R] {z y : Tile G R} {unit : R}
  {h a b width : Nat} {cap : Supply R}

def starts (unit : R) (x : Beat G R) := decide (0 < load x.op.front.uses unit 0)

/-- A start buys one reorder slot. Additional jobs of the same
    instruction must rename with it. -/
def grouped (unit : R) : Option Nat → Tile G R → Bool
  | _, [] => true
  | prev, x::xs => (starts unit x || prev == some x.enter) && grouped unit (some x.enter) xs

def bundles (unit : R) (z : Tile G R) := z.filter (starts unit)

structure Bounded (unit : R) (h b : Nat) (z : Tile G R) : Prop where
  groups : grouped unit none z = true
  last : ∀ x ∈ z, x.enter+h < b

instance (unit : R) (h b : Nat) (z : Tile G R) : Decidable (Bounded unit h b z) :=
  decidable_of_iff (grouped unit none z = true ∧ ∀ x ∈ z, x.enter+h < b)
    ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩

private theorem join (u : R) (t : Option Nat)
    (front : grouped u t z = true) (back : grouped u none y = true) :
    grouped u t (z++y) = true := by
  induction z generalizing t with
  | nil =>
    cases y with
    | nil => rfl
    | cons x y => simp [grouped] at back ⊢; exact ⟨Or.inl back.1,back.2⟩
  | cons x z ih =>
    simp only [grouped,Bool.and_eq_true,List.cons_append] at front ⊢
    exact ⟨front.1,ih _ front.2⟩

theorem Bounded.append (first : Bounded unit h a z) (next : Bounded unit h b y)
    (le : a ≤ b) : Bounded unit h b (z++y) := by
  refine ⟨join _ _ first.groups next.groups,?_⟩
  intro x mem
  exact (List.mem_append.mp mem).elim (fun hb => Nat.lt_of_lt_of_le (first.last x hb) le)
    (next.last x)

private theorem move (u : R) (t : Option Nat) (d : Nat) (ok : grouped u t z = true) :
    grouped u (t.map (d+·)) (stretch d d z) = true := by
  induction z generalizing t with
  | nil => rfl
  | cons x z ih =>
    simp only [grouped,stretch,List.map_cons,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok ⊢
    refine ⟨?_,ih (some x.enter) ok.2⟩
    rcases ok.1 with yes | rfl
    · exact Or.inl yes
    exact Or.inr rfl

theorem Bounded.delay (ok : Bounded unit h b z) (a : Nat) :
    Bounded unit h (a+b) (stretch a a z) := by
  refine ⟨move _ none a ok.groups,?_⟩
  intro x mem
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp mem
  simpa only [Beat.stretch,Nat.add_assoc] using Nat.add_lt_add_left (ok.last y m) a

theorem Bounded.repeatAt {period pad : Nat} (ok : Bounded unit h (period+pad) z)
    (a n : Nat) : Bounded unit h (a+n*period+pad) (reel z period a n) := by
  induction n generalizing a with
  | zero => exact ⟨rfl,by simp [reel]⟩
  | succ n ih =>
    have one := ok.delay a
    rw [reel,show a+(n+1)*period+pad = a+period+n*period+pad by rw [Nat.succ_mul]; omega]
    exact one.append (ih _) (by omega)

structure Retires (c : Cadence) (unit : R) (h b width : Nat) (z : Tile G R) : Prop where
  closed : Bounded unit h b z
  clears : ∀ x ∈ z, (c.warp x.front).finish ≤ exits c h x ∧
    (c.warp x.back).finish ≤ exits c h x
  ordered : z.Pairwise (fun x y => exits c h x ≤ exits c h y)
  capacity : Reclaims c h width (bundles unit z)

theorem reclaimBundles (dwell : Dwell h z) (c : Cadence)
    (seq : z.Pairwise (fun x y => x.enter ≤ y.enter))
    (endAt : Bounded unit h b z) (rate : ∀ t, cap unit t ≤ width)
    (paid : Fits cap (footprint .single (plan z))) :
    Retires c unit h b width z := by
  have sub : (bundles unit z).Sublist z := List.filter_sublist
  have stay : Dwell h (bundles unit z) := fun x mem => dwell x (sub.subset mem)
  refine ⟨endAt,fun x mem => ⟨c.reserve (dwell x mem).1,c.reserve (dwell x mem).2⟩,
    seq.imp (fun le => c.order.mpr (Nat.add_le_add_right le _)),?_⟩
  exact stay.reclaim c unit width (fun x m => of_decide_eq_true (List.mem_filter.mp m).2)
    (seq.sublist sub) rate (paid.thin (footprint_sublist (Service.sub_flat sub _) _))

theorem Strip.retirement [DecidableEq G] (ok : Strip cap h a b z) (c : Cadence)
    (endAt : Bounded unit h b z) (rate : ∀ t, cap unit t ≤ width) :
    Retires c unit h b width z := by
  exact reclaimBundles ok.quick c (ok.order.retirement 0) endAt rate ok.paid

end Accelerando.Joint.Scoreboard
