import Accelerando.Core.Certificate

namespace Accelerando

/-- A single trace attains both minima, a stronger claim than being Pareto
    undominated. The price of either unit can be left unspecified. -/
structure LeastWork {Trace : Type} (eligible : Trace → Prop)
    (left right : Trace → Nat) (t : Trace) (x y : Nat) : Prop where
  admitted : eligible t
  first : left t = x
  second : right t = y
  least : ∀ u, eligible u → x ≤ left u ∧ y ≤ right u

namespace LeastWork

variable {Code Trace Cost : Type} [LE Cost] [Std.IsPreorder Cost]
    {eligible : Trace → Prop} {left right : Trace → Nat} {t : Trace} {x y : Nat}
    {code : Code} {realizes : Code → Trace → Prop}

def Increasing (f : Nat → Nat → Cost) :=
  ∀ {a b c d}, a ≤ c → b ≤ d → f a b ≤ f c d

/-- No rates are fitted. Even an unrelated schedule model inherits the
    lower bound if it covers a monotone charge on every eligible run. -/
theorem bound (proof : LeastWork eligible left right t x y)
    {f : Nat → Nat → Cost} (mono : Increasing f) {price : Trace → Cost}
    (covers : ∀ u, eligible u → f (left u) (right u) ≤ price u)
    {u : Trace} (ok : eligible u) : f x y ≤ price u := by
  obtain ⟨a, b⟩ := proof.least u ok
  exact Std.le_trans (mono a b) (covers u ok)

theorem optimal (proof : LeastWork eligible left right t x y)
    (run : realizes code t) {f : Nat → Nat → Cost} (mono : Increasing f) :
    Optimal realizes eligible (fun u => f (left u) (right u)) code (f x y) :=
  ⟨⟨t, run, proof.admitted, by rw [proof.first, proof.second]⟩,
    fun u ok => proof.bound mono (fun _ _ => Std.le_refl _) ok⟩

end LeastWork
end Accelerando
