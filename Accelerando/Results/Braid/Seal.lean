import Accelerando.Results.Braid.Atlas

namespace Accelerando.Braid
open Afterglow

variable {k b m : Nat} {v w : List Bool}

private theorem represent (w : List Bool) :
    ∃ xs : List Nat, ∀ H, price H w = w.length + Bands.area id xs H := by
  by_cases pos : 0 < w.count true
  · obtain ⟨xs,_,_,fees⟩ := diagram w pos
    exact ⟨xs,fees⟩
  have plain : w = List.replicate w.length false := by
    induction w with
    | nil => rfl
    | cons x xs ih =>
      cases x
      · simp only [List.length_cons,List.replicate_succ,List.cons.injEq,true_and]
        apply ih;simpa using pos
      simp at pos
  refine ⟨[],?_⟩
  intro H
  rw [plain,never,List.length_replicate];rfl

noncomputable def shape (w : List Bool) := Classical.choose (represent w)

def residual (K : Nat) (xs : List Nat) := xs.map (· - K)

private theorem strip (K h : Nat) (xs : List Nat) :
    Bands.area id xs (K+h) = Bands.area id xs K + Bands.area id (residual K xs) h := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change min (K+h) x + Bands.area id xs (K+h) =
      min K x + Bands.area id xs K + (min h (x-K) + Bands.area id (residual K xs) h)
    omega

theorem beyond (K h : Nat) (w : List Bool) : price (K+h) w =
    price K w + Bands.area id (residual K (shape w)) h := by
  have fee : ∀ H, price H w = w.length + Bands.area id (shape w) H :=
    Classical.choose_spec (represent w)
  rw [fee,strip,fee,Nat.add_assoc]

/-- Only the unobserved tail of the diagram needs to be transmitted. -/
noncomputable def token (k : Nat) (w : List Bool)
    (cap : demand id (residual (k/3) (shape w)) ≤ b*b) :=
  Bands.imprint _ _ cap

theorem readback (pos : 0 < k) (obs : localAt k v w)
    {a : demand id (residual (k/3) (shape v)) ≤ b*b}
    {c : demand id (residual (k/3) (shape w)) ≤ b*b}
    (eq : token k v a = token k w c) (H : Nat) : price H v = price H w := by
  by_cases hi : k/3 ≤ H
  · obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [beyond,beyond,sameCharge (K:=k/3) (by omega) obs,
      Bands.unpack (v:=a) (u:=c) eq]
  exact sameCharge (by omega) obs

/-- Even with *all* the local histograms for free, some single
    fibre requires m additional bits to answer future prices. -/
theorem blind {X : Type} (alphabet : Census.Code X b) (send : List Bool → X)
    (K m : Nat) (live : 0 < m)
    (lossless : ∀ x y : List Nat, x.length = 2*m → y.length = 2*m →
      demand id x = m*(m+3) → demand id y = m*(m+3) →
      localAt (3*K+2) (pad K x) (pad K y) → send (pad K x) = send (pad K y) →
      ∀ H, price H (pad K x) = price H (pad K y)) : 2^m ≤ b := by
  apply Bands.Fork.static alphabet (fun xs => send (pad K xs))
  intro xs ys a c d e _ _ hash h
  have obs := same (xs:=xs) (ys:=ys) K (by omega) (by omega) (by omega)
  have fee := lossless _ _ a c d e obs hash (K+h)
  rw [premium,premium,sameSize obs,a,c] at fee
  omega

end Accelerando.Braid
