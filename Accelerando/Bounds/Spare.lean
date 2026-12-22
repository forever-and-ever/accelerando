import Accelerando.Bounds.Puncture
import Accelerando.Bounds.Mass

namespace Accelerando.Puncture
open Census Mass
noncomputable section

abbrev Fence (n c : Nat) := Fin c → Area n
variable {n c b p a : Nat} {V A K Y : Type}

def Free (u : Fence n c) := ∀ j, ∃ i, ¬u j i

def pivot {u : Fence n c} (h : Free u) : Holes n c :=
  fun j => Classical.choose (h j)

theorem outside {u : Fence n c} (h : Free u) (j) : ¬u j (pivot h j) :=
  Classical.choose_spec (h j)

theorem pivot_eq {u v : Fence n c} (a : Free u) (b : Free v) (eq : u = v) :
    pivot a = pivot b := by
  subst v
  rfl

def Agree (u : Fence n c) (x y : Board n c V) :=
  ∀ j i, u j i → x j i = y j i

def stash (spare hole : Holes n c) (x : Board n c V) : Board n c V :=
  fun j i => if i = hole j then x j (spare j) else x j i

/-- The choice of the holes can depend on the steering digits. Leave
    them in place. The spare row varies by column but is fixed by the
    label, so it can be suppressed without sending a position. -/
theorem restore {x y : Board n c V} {u v : Fence n c} {a b : Holes n c}
    (spare : Free u) (other : Free v) (same : u = v)
    (one : ∀ j, ¬u j (a j)) (two : ∀ j, ¬v j (b j))
    (sent : redact (pivot spare) (stash (pivot spare) a x) =
            redact (pivot other) (stash (pivot other) b y)) :
    Agree u x y ∧ (a = b → Outside a x y) := by
  subst v
  have cells := public_eq sent
  constructor
  · intro j i visible
    have ne (t) (no : ¬u j t) : i ≠ t := fun e => no (e ▸ visible)
    simpa only [stash,if_neg (ne _ (one j)),if_neg (ne _ (two j))]
      using cells j i (ne _ (outside spare j))
  intro eq j i visible
  subst b
  by_cases moved : i = pivot spare j
  · have distinct : a j ≠ pivot spare j := fun e => visible (moved.trans e.symm)
    simpa only [stash,if_true,moved] using cells j (a j) distinct
  simpa only [stash,if_neg visible] using cells j i moved

/-- Version of the puncture bound without a location tax. Control
    need only identify a fence. Public digits on that fence are free. -/
theorem adaptive (alphabet : Code V b) (route : Code K p) (channel : Code A a)
    {answer : Board n c V → Y} (recovers : Recovers answer)
    (pos : 0 < n) (base : 0 < b)
    (label : Board n c V → K) (notice : Board n c V → A)
    (reserve reach : Board n c V → Fence n c)
    (incl : ∀ x j i, reserve x j i → reach x j i)
    (free : ∀ x, Free (reach x))
    (law : ∀ x y, label x = label y →
      reserve x = reserve y ∧ (Agree (reserve x) x y →
        reach x = reach y ∧ (notice x = notice y → Agree (reach x) x y → answer x = answer y))) :
    b^c ≤ p*a := by
  have vacant (x) : Free (reserve x) := by
    intro j
    obtain ⟨i,h⟩ := free x j
    exact ⟨i,fun m => h (incl x j i m)⟩
  let spare := fun x => pivot (vacant x)
  let hole := fun x => pivot (free x)
  let send := fun x => ((label x,notice x), redact (spare x) (stash (spare x) (hole x) x))
  let store := (route.pair channel).pair ((alphabet.array (n-1)).array c)
  have capacity : (b^n)^c ≤ (p*a)*(b^(n-1))^c := by
    refine Code.count ((alphabet.array n).array c) store send ?_
    intro x y eq
    obtain ⟨keys,digits⟩ := Prod.mk.inj eq
    obtain ⟨same,msg⟩ := Prod.mk.inj keys
    have clear (z j) : ¬reserve z j (hole z j) := fun h =>
      outside (free z) j (incl z _ _ h)
    obtain ⟨fence,fn⟩ := law x y same
    obtain ⟨public',rest⟩ := restore (vacant x) (vacant y) fence (clear x) (clear y) digits
    obtain ⟨wiring,endgame⟩ := fn public'
    have equal : hole x = hole y := pivot_eq (free x) (free y) wiring
    have all := rest equal
    refine recovers _ _ _ all (endgame msg ?_)
    intro j i h
    exact all j i (fun e => by subst i; exact outside (free x) j h)
  have split : b^n = b * b^(n-1) := by
    rw [← Nat.pow_succ',show (n-1).succ = n by omega]
  rw [split,Nat.mul_pow] at capacity
  exact Nat.le_of_mul_le_mul_right capacity (Nat.pow_pos (Nat.pow_pos base))

end
end Accelerando.Puncture
