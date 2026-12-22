import Accelerando.Results.Utf8.Mosaic.Island

namespace Accelerando.Utf8.Mosaic
open X86.Packed

/-- Incoming two- and three-cell jumps have the same bright probe.
    Keep three debts and the peak, irrespective of slice length. -/
structure Gauge where
  left : Nat := 0
  mid : Nat := 0
  right : Nat := 0
  peak : Nat := 0
  deriving Repr

namespace Gauge

def push (g : Gauge) (price : Nat) (wide : Bool) (current previous lit : Bool) : Gauge :=
  let fast := if current then g.mid + (clearCost wide+3) - 4*price else 0
  let early := if current && lit then g.mid + 81 - 4*price else 0
  let late := if previous && lit then g.left + 82 - 6*price else 0
  let next := max fast (max early late)
  ⟨g.mid,g.right,next,max g.peak next⟩

instance (n i : Nat) : Decidable (eligible n i) := by unfold eligible;infer_instance

def scan (mark : Nat → Bool) (n : Nat) (wide : Bool) (s : Nat) : Nat → Gauge
  | 0 => {}
  | i+1 => (scan mark n wide s i).push s wide
    (decide (eligible n (i+1))) (decide (eligible n i)) (mark (i+1))

def value (mark : Nat → Bool) (n : Nat) (wide : Bool) (s i : Nat) :=
  (scan mark n wide s i).left

def fold (m : Nat → Bool) (n : Nat) (w : Bool) (s k : Nat) :=
  (List.range k).foldl (fun g i => g.push s w (decide (eligible n (i+1)))
    (decide (eligible n i)) (m (i+1))) ({} : Gauge)

@[csimp] theorem linear : @scan = @fold := by
  funext m n w s i
  induction i with
  | zero => rfl
  | succ i ih => rw [scan,ih,fold,fold,List.range_succ,List.foldl_append];rfl

def measure (mark : Nat → Bool) (n : Nat) (wide : Bool) (s : Nat) :=
  (scan mark n wide s (n/128)).peak

def Codes (mark : Nat → Bool) (v : Stream) (n : Nat) :=
  ∀ i, 128*i+192 ≤ n → (mark i ↔ shines v i)

variable {v : Stream} {mark : Nat → Bool} {n s i bound : Nat} {w : Bool} {u : Nat → Nat}

private theorem evolve (m : Nat → Bool) (n s i : Nat) (w : Bool) :
    value m n w s (i+3) =
      max (if eligible n (i+1) then value m n w s (i+1) + (clearCost w+3) - 4*s else 0)
      (max (if eligible n (i+1) ∧ m (i+1) then value m n w s (i+1) + 81 - 4*s else 0)
        (if eligible n i ∧ m (i+1) then value m n w s i + 82 - 6*s else 0)) := by
  simp only [value,scan,push,Bool.and_eq_true,decide_eq_true_eq]

private theorem stepPeak (m : Nat → Bool) (n s i : Nat) (w : Bool) :
    (scan m n w s (i+1)).peak =
      max (scan m n w s i).peak (value m n w s (i+3)) := by
  simp only [value,scan,push]

private theorem cap (h : measure mark n w s ≤ bound) (j : Nat) :
    value mark n w s j ≤ bound := by
  have bank (t : Nat) (le : t ≤ n/128) : (scan mark n w s t).peak ≤ bound := by
    have mono (k : Nat) : (scan mark n w s t).peak ≤ (scan mark n w s (t+k)).peak := by
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih => rw [← Nat.add_assoc,stepPeak];omega
    have := mono (n/128-t)
    rw [Nat.add_sub_of_le le] at this
    exact Nat.le_trans this h
  match j with
  | 0 | 1 | 2 => exact Nat.zero_le _
  | j+3 =>
    by_cases last : j+1 ≤ n/128
    · have := bank (j+1) last
      rw [stepPeak] at this
      omega
    rw [evolve,if_neg (by unfold eligible;omega),if_neg (by unfold eligible;omega),
        if_neg (by unfold eligible;omega)]
    omega

theorem sound (codes : Codes mark v n) (h : measure mark n w s ≤ bound) :
    Purse v n w s bound (value mark n w s) := by
  refine ⟨cap h,?_,?_,?_⟩
  · rintro (_|i) good
    · have := good.1;omega
    rw [Nat.add_assoc,evolve,if_pos good]
    omega
  · rintro (_|i) good bright
    · have := good.1;omega
    have high := (codes _ (by have := good.2;omega)).mpr bright
    rw [Nat.add_assoc,evolve,if_pos (And.intro good high)]
    omega
  intro i good bright
  have high := (codes _ (by have := good.2;omega)).mpr bright
  rw [evolve,if_pos (And.intro good high)]
  omega

theorem least (codes : Codes mark v n) (p : Purse v n w s bound u) (j : Nat) :
    value mark n w s j ≤ u j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 | 1 | 2 => exact Nat.zero_le _
    | i+3 =>
      have prior := ih i (by omega)
      have mid := ih (i+1) (by omega)
      rw [evolve,Nat.max_le,Nat.max_le]
      refine ⟨?_,?_,?_⟩
      · split
        next good => have := p.step _ good;rw [show i+1+2=i+3 from rfl] at this;omega
        exact Nat.zero_le _
      · split
        next hit =>
          have lit := (codes _ (by have := hit.1.2;omega)).mp hit.2
          have := p.first _ hit.1 lit;rw [show i+1+2=i+3 from rfl] at this;omega
        exact Nat.zero_le _
      split
      next hit =>
        have lit := (codes _ (by have := hit.1.2;omega)).mp hit.2
        have := p.second _ hit.1 lit;omega
      exact Nat.zero_le _

theorem exact (codes : Codes mark v n) :
    measure mark n w s ≤ bound ↔ ∃ u, Purse v n w s bound u := by
  refine ⟨fun h => ⟨_,sound codes h⟩,?_⟩
  rintro ⟨u,paid⟩
  suffices ∀ i, (scan mark n w s i).peak ≤ bound from this _
  intro i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [stepPeak,Nat.max_le]
    exact ⟨ih,Nat.le_trans (least codes paid _) (paid.cap _)⟩

def flag (v : Stream) (i : Nat) :=
  (List.range 160).any fun j => decide (128 ≤ (v (128*i+32+j)).toNat)

theorem marked (v : Stream) (n : Nat) : Codes (flag v) v n := by
  intro i _
  simp only [flag,List.any_eq_true,List.mem_range,decide_eq_true_eq,shines,bright]
  constructor
  · rintro ⟨j,hj,lit⟩
    exact ⟨_,by omega,by omega,lit⟩
  rintro ⟨j,lo,hi,lit⟩
  refine ⟨j-(128*i+32),by omega,?_⟩
  rw [Nat.add_sub_of_le (by omega : 128*i+32 ≤ j)]
  exact lit

theorem capacity :
    measure (flag v) n w s ≤ bound ↔
      ∀ ⦃i j work paid⦄, Move.Path (jump v n w s) i j work paid → work ≤ paid+bound :=
  (exact (marked v n)).trans bursts

/-- Cache the shared sign probe once for the entire price frontier. -/
def cache (v : Stream) (n : Nat) : Array Bool :=
  Array.ofFn (n:=n/128) fun i => flag v i.val

def lookup (xs : Array Bool) (i : Nat) := xs[i]?.getD false

theorem cached (v : Stream) (n : Nat) : Codes (lookup (cache v n)) v n := by
  intro i hi
  simpa [lookup,cache,show i < n/128 by omega] using marked v n i hi

def required (price peak : Nat) := 33+(2*(peak+226)+price-1)/price

def threshold (m : Nat → Bool) (n : Nat) (wide : Bool) (price : Nat) :=
  let peak := measure m n wide price
  (peak,4*(peak+226),required price peak)

theorem admits {e : X86.SysV.Slice.Entry} {src : Joint.Spool}
    (ok : Legal e) (large : 512 ≤ X86.SysV.Slice.size e)
    (fit : Fit w (X86.SysV.Slice.base e)) (price : 2 ≤ s)
    (flow : 2*clearCost w+7 ≤ 8*s)
    (cadence : ∀ i, src.clock.atTick i = src.clock.atTick 0 + i*s)
    (bits : Codes mark (content e) (X86.SysV.Slice.size e))
    (row : threshold mark (X86.SysV.Slice.size e) w s = (bound,i,n))
    (span : i ≤ lines e) (depth : n ≤ src.room) :
    Supply src s bound ∧ Profile e s bound := by
  unfold threshold at row
  cases row
  refine ⟨⟨price,cadence,Nat.le_trans (Nat.le_add_right ..) depth,?_⟩,
    ok,large,span,w,_,fit,flow,sound bits (Nat.le_refl _)⟩
  generalize measure mark (X86.SysV.Slice.size e) w s = b at *
  rw [required] at depth
  have lt := (Nat.div_lt_iff_lt_mul (by omega : 0 < s)).mp
    (by omega : (2*(b+226)+s-1)/s < (src.room-33)+1)
  rw [Nat.succ_mul (src.room-33)] at lt
  omega

end Gauge
end Accelerando.Utf8.Mosaic
