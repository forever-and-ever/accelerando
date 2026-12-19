import Accelerando.Core.Worst

namespace Accelerando

variable {Program Code Trace Cost : Type}

/-- The bridge required from a concrete semantics to a competitor relaxation.
    Correctness must include termination. Program need not be the witness ISA. -/
def Refines (correct : Program → Prop) (runs : Program → Trace → Prop)
    (eligible : Trace → Prop) : Prop :=
  ∀ p, correct p → ∀ trace, runs p trace → eligible trace

theorem Certified.excludes [LE Cost] {realizes : Code → Trace → Prop}
    {eligible : Trace → Prop} {price : Trace → Cost} {code : Code} {lo hi : Cost}
    {correct : Program → Prop} {runs : Program → Trace → Prop}
    (proof : Certified realizes eligible price code lo hi)
    (bridge : Refines correct runs eligible) {p : Program} {trace : Trace}
    (ok : correct p) (ran : runs p trace) : lo ≤ price trace :=
  proof.bound trace (bridge p ok trace ran)

private theorem ratio {lo rate p q witness rival : Nat} (positive : 0 < rate)
    (floor : lo ≤ rate * rival) (attained : q * (rate * witness) ≤ p * lo) :
    q * witness ≤ p * rival := by
  apply Nat.le_of_mul_le_mul_left _ positive
  rw [Nat.mul_left_comm rate q, Nat.mul_left_comm rate p]
  exact Nat.le_trans attained (Nat.mul_le_mul_left p floor)

/-- A worst-case certificate only forces some expensive run of a rival.
    Its service bound must cover that run, not just a sampled path. -/
theorem WorstCertified.competitive {S : Type} {c : Contract S}
    {admit : Behavior S Trace → Prop} {a b : Behavior S Trace} {work : Trace → Nat}
    {lo hi rate p q witness rival : Nat}
    (proof : WorstCertified c admit work a lo hi) (allowed : admit b)
    (ok : Implements b c) (positive : 0 < rate)
    (service : Ceiling c b work (rate * rival))
    (attained : q * (rate * witness) ≤ p * lo) :
    q * witness ≤ p * rival :=
  ratio positive (proof.excludes allowed ok service) attained

/-- A one-sided service law suffices. The witness time is bounded
    separately; the law need not predict it, nor price every path. -/
theorem Certified.competitive {realizes runs : Code → Trace → Prop}
    {eligible : Trace → Prop} {work : Trace → Nat} {code : Code} {lo hi : Nat}
    {correct : Code → Prop} {time : Code → Nat} {rate p q : Nat}
    (proof : Certified realizes eligible work code lo hi)
    (bridge : Refines correct runs eligible) (positive : 0 < rate)
    (service : ∀ c, correct c → ∃ t, runs c t ∧ work t ≤ rate * time c)
    (attained : q * (rate * time code) ≤ p * lo) :
    ∀ c, correct c → q * time code ≤ p * time c := by
  intro c ok
  obtain ⟨t, ran, paid⟩ := service c ok
  exact ratio positive (Nat.le_trans (proof.excludes bridge ok ran) paid) attained

end Accelerando
