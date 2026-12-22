import Accelerando.Bounds.Fresh
import Accelerando.Schedule.Rank
import Accelerando.Core.Slope

namespace Accelerando.Joint.Sluice

variable {s : Sluice} {p : Pool} {K V A X : Type} {d n : Nat} {r w : Nat → Nat}
  {read : Nat → X → K → V} {answer : Nat → X → A} {x : Nat → X}

/-- p is a rational price. Neither its latency nor its lane
    count needs to be that of a real reservation. -/
structure Rate (s : Sluice) (p : Pool) : Prop where
  space : ∀ b ∈ s.rules, b.latency*p.channels ≤ p.latency*b.channels
  tight : ∃ b ∈ s.rules, p.latency*b.channels ≤ b.latency*p.channels

structure Ledger (s : Sluice) (r : Nat → Nat) (n d : Nat) (need : Nat × K → Prop)
    (start : Nat × K → Nat) : Prop where
  paid : s.Fits need start d
  last : ∀ i, i < n → r i ≤ d
  fresh : ∀ k, need k → k.1 < n ∧ r k.1 ≤ start k

def Rival (s : Sluice) (r : Nat → Nat) (read : Nat → X → K → V)
    (answer : Nat → X → A) (x : Nat → X) (n d : Nat) :=
  ∃ need start, s.Ledger r n d need start ∧ Pool.Replays read answer x n need

theorem Rival.project (run : s.Rival r read answer x n d) {b : Pool} (hb : b ∈ s.rules) :
    b.Rival r read answer x n d := by
  obtain ⟨need,start,ledger,seen⟩ := run
  obtain ⟨f,fit,same⟩ := ledger.paid.holds b hb
  refine ⟨need,f,⟨fit,ledger.last,?_⟩,seen⟩
  intro k hk
  rw [same k hk]
  exact ledger.fresh k hk

theorem convert {b : Pool} (tight : p.latency*b.channels ≤ b.latency*p.channels)
    (paid : b.frontier r w n ≤ d*b.channels) : p.frontier r w n ≤ d*p.channels := by
  have bound (i : Nat) : p.frontier r w i*b.channels ≤ b.frontier r w i*p.channels := by
    induction i with
    | zero => simp [Pool.frontier]
    | succ i ih =>
      have := Nat.mul_le_mul_left (w i) tight
      rw [Pool.frontier,Pool.frontier,Nat.add_mul,Nat.add_mul,
        ← Nat.mul_max_mul_right,← Nat.mul_max_mul_right,
        Nat.mul_right_comm (r i),Nat.mul_assoc (w i),Nat.mul_assoc (w i)]
      omega
  apply Nat.le_of_mul_le_mul_right _ b.openLane
  rw [Nat.mul_right_comm d]
  exact Nat.le_trans (bound n) (Nat.mul_le_mul_right _ paid)

/-- Every replayable competitor is subject to this same backlog
    bound even if its chosen read order depends on all prior data. -/
theorem Rival.floor (run : s.Rival r read answer x n d) (rate : s.Rate p)
    (sorted : ∀ i j, i ≤ j → r i ≤ r j) (addr : Nat → Nat → K)
    (unique : ∀ i j k, addr i j = addr i k → j = k)
    (essential : ∀ i, i < n → ∀ j, j < w i →
      EssentialAt (read i) (answer i) (x i) (addr i j)) :
    p.frontier r w n ≤ d*p.channels := by
  obtain ⟨_,hb,tight⟩ := rate.tight
  exact convert tight ((run.project hb).floor sorted addr unique essential)

theorem Rate.path (rate : s.Rate p) {m t : Nat} (c : s.Chain m t) :
    t*p.channels ≤ m*p.latency := by
  induction c with
  | nil => simp
  | @cons b _ _ hb _ ih =>
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm b.channels]
    exact Nat.add_le_add (rate.space _ hb) ih

/-- Exact service-only throughput, without identifying transit with
    rate. The scheduler is the same causal function for every n. -/
theorem slope (rate : s.Rate p) :
    Slope (fun n d => s.Serves (fun _ => 0) n d (s.fire (fun _ => 0)))
      (fun n d => ∃ f, s.Serves (fun _ => 0) n d f)
      p.latency p.channels (s.transit*p.channels) 0 := by
  refine ⟨p.openLane,fun n => ⟨n*p.latency/p.channels + s.transit,?_,?_⟩,
    fun ok => ⟨_,ok⟩,?_⟩
  · apply Cuts.sufficient
    intro i m t c h
    rw [Nat.zero_add]
    exact Nat.add_le_add_right ((Nat.le_div_iff_mul_le p.openLane).mpr
      (Nat.le_trans (rate.path c) (Nat.mul_le_mul_right _ (by omega)))) _
  · rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  rintro n d ⟨f,ok⟩
  obtain ⟨b,hb,tight⟩ := rate.tight
  obtain ⟨g,paid,_⟩ := ok.1.holds b hb
  have cut := paid.floor (Census.Code.index n) Fin.val (fun i => i.isLt)
    (fun _ _ eq => Fin.ext eq)
  apply Nat.le_of_mul_le_mul_right _ b.openLane
  rw [Nat.add_zero,Nat.mul_right_comm d,Nat.mul_assoc n]
  exact Nat.le_trans (Nat.mul_le_mul_left _ tight)
    (by rw [← Nat.mul_assoc n]; exact Nat.mul_le_mul_right _ cut)

end Accelerando.Joint.Sluice
