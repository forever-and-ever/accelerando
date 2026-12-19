import Accelerando.Bounds.Basis
import Accelerando.Core.Worst

namespace Accelerando

/-- Vary part of an entry while keeping every member legal. The answer
    is extracted from the exit, not supplied by the competitor. -/
structure Experiment {S : Type} (c : Contract S) {X A : Type} (answer : X → A) where
  start : X → S
  legal : ∀ x, c.pre (start x)
  extract : S → A
  result : ∀ x t, c.post (start x) t → extract t = answer x

namespace Experiment

variable {S T X A K V : Type} {c : Contract S} {a : X → A} {o : X → K → V}
    {x : X} {p : Behavior S T} {b : T → Nat} {e : Experiment c a}

/-- A hardware adapter owes replay within the charged budget. Nondeterminism
    is permitted: only a matching execution on the other input is needed. -/
def Replay (e : Experiment c a) (o : X → K → V) (x : X) (b : T → Nat) (p : Behavior S T) :=
  ∀ t tr, p.returns (e.start x) t tr → ∃ ks : List K, ks.length ≤ b tr ∧
    ∀ y, (∀ k ∈ ks, o x k = o y k) →
      ∃ u r, p.returns (e.start y) u r ∧ e.extract t = e.extract u

theorem Replay.determines (paid : e.Replay o x b p) (ok : Implements p c)
    {t tr} (ran : p.returns (e.start x) t tr) :
    ∃ ks, DeterminesAt o a x ks ∧ ks.length ≤ b tr := by
  obtain ⟨ks,le,again⟩ := paid _ _ ran
  refine ⟨ks,?_,le⟩
  intro y same
  obtain ⟨u,_,other,eq⟩ := again y same
  rw [e.result x t (ok.result (e.legal x) ran),
      e.result y u (ok.result (e.legal y) other)] at eq
  exact eq

/-- Exact characterization of the relaxation for a correct implementation.
    The converse constructs a determining transcript, not an address log. -/
theorem replay_iff (e : Experiment c a) (d : Basis o a x) (ok : Implements p c) :
    e.Replay o x b p ↔ ∀ t tr, p.returns (e.start x) t tr → d.keys.length ≤ b tr := by
  constructor
  · exact fun h _ _ ran => (d.budget _).mp (h.determines ok ran)
  intro cost t tr ran
  refine ⟨d.keys,cost _ _ ran,?_⟩
  intro y same
  obtain ⟨u,r,other⟩ := (ok.total _ (e.legal y)).2
  refine ⟨u,r,other,?_⟩
  rw [e.result x t (ok.result (e.legal x) ran),
      e.result y u (ok.result (e.legal y) other)]
  exact d.sufficient y same

theorem force {Cost : Type} [LE Cost] (e : Experiment c a) (x : X)
    (ok : Implements p c) {price : T → Cost} {floor : Cost}
    (hard : ∀ t tr, p.returns (e.start x) t tr → floor ≤ price tr) :
    ∃ tr, p.Run c tr ∧ floor ≤ price tr := by
  obtain ⟨t,tr,ran⟩ := (ok.total _ (e.legal x)).2
  exact ⟨tr,⟨_,t,e.legal x,ran⟩,hard t tr ran⟩

end Experiment
end Accelerando
