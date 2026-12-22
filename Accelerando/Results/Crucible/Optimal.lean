import Accelerando.Results.Crucible.Offer
import Accelerando.Core.Slope

namespace Accelerando.Crucible
open Joint V3.Conveyor
open Widen (contract)
open AArch64.Tile (Entry)

def stream (r : Request) (n : Nat) := List.replicate n {r with tick := 0}

variable (p : Tariff) (v : Refill p.peak) (r : Request)

theorem ordered (n : Nat) : Service.Ordered Request.tick (stream r n) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [stream,List.replicate_succ,Service.Ordered,List.pairwise_cons]
    exact ⟨fun _ _ => Nat.zero_le _,ih⟩

theorem volume (n : Nat) : demand Request.cycles (stream r n) = n*r.cycles := by
  simp [stream,demand,List.sum_replicate_nat]
  rfl

theorem due (n : Nat) : v.pulses.floor line Request.tick (stream r n) = n*r.cycles := by
  have start (m a : Nat) : Service.finish 1 (v.pulses.count ∘ Request.tick) line.cost a
      (stream r m) = a + m*r.cycles := by
    induction m generalizing a with
    | zero => simp [stream,Service.finish]
    | succ m ih =>
      unfold stream at *
      rw [List.replicate_succ,Service.finish,ih,Nat.succ_mul]
      change max a (0*1) + r.cycles + m*r.cycles = _
      omega
  change (Service.finish 1 _ _ _ _ + (1-1))/1 = _
  rw [start]
  simp

/-- Both sides of the comparison use the same activation budget,
    ABI, calling frequency and completion event. Lower bounds range
    over all possible legal placements, including nonperiodic ones. -/
theorem sustained {rate : Nat} (lo : 0 < rate) (hi : rate ≤ p.peak) :
    let cap := Refill.constant lo hi
    Slope (fun n d => line.Regulated supply (amounts p) cap Request.tick (stream r n) d)
      (fun n d => Nonempty (Offer p cap (stream r n) d))
      (r.cycles*p.peak) rate (9*p.peak) (p.peak-1) := by
  refine ⟨lo,?_,fun h => compete h,?_⟩
  · intro n
    have upper := online p (Refill.constant lo hi) (ordered r n)
    rw [due] at upper
    refine ⟨_,upper,?_⟩
    rw [← Nat.mul_assoc]
    exact Refill.response lo hi _ _
  rintro n d ⟨bid⟩
  have low := bid.floor
  rw [volume,Nat.mul_assoc] at low
  exact low

theorem excludes {rate : Nat} (lo : 0 < rate) (hi : rate ≤ p.peak)
    (a b k : Nat)
    (faster : ∀ threshold, ∃ n d, threshold ≤ n ∧
      Nonempty (Offer p (Refill.constant lo hi) (stream r n) d) ∧ d*b ≤ n*a+k) :
    r.cycles*p.peak*b ≤ rate*a :=
  (sustained p r lo hi).excludes a b k faster

/-- One compiled function per shape. Regulated execution is an
    upper bound on every input; one legal adversarial input per
    shape forces both prices simultaneously. -/
structure Certificate (r : Request) (code : List Nat) : Prop where
  correct : Uniform (execute r.slice r.g code) (contract r.slice) r.path
  admitted : Accounts r.slice (execute r.slice r.g code)
  allowed : (contract r.slice).pre (hostile r.slice)
  rich : challenge r.slice (hostile r.slice)
  attained : Repeats supply (tickets r.path) r.cycles [r.ticket.place 0]
  interval : ∀ {K : Type} [DecidableEq K] {ops : List (Stamped K)} {w : Nat} {s : Train Port},
    Eligible r ops → Repeats supply (tickets ops) w s → s.length * r.cycles ≤ w
  points : ∀ p, (fees p r.path).sum = r.cycles*p.peak
  least : ∀ {K : Type} {ops : List (Stamped K)}, Eligible r ops → ∀ p,
    (fees p r.path).sum + demand Stamped.single ops*p.single ≤ (fees p ops).sum
  exact : ∀ (p : Tariff) (rate : Nat) (lo : 0 < rate) (hi : rate ≤ p.peak),
    let cap := Refill.constant lo hi
    Slope (fun n d => line.Regulated supply (amounts p) cap Request.tick (stream r n) d)
      (fun n d => Nonempty (Offer p cap (stream r n) d))
      (r.cycles*p.peak) rate (9*p.peak) (p.peak-1)

theorem optimal : Certificate r (program r.slice.mode r.g) where
  correct := correct r.fit
  admitted := admitted r.fit
  allowed := legal r.slice
  rich := rich r.fit.toPacked
  attained := repeats r
  interval h z := structural _ h z
  points p := exactCost p r
  least h p := by rw [show (fees p r.path).sum = _ from exactCost p r]; exact activityFloor _ _ h
  exact p _ lo hi := sustained p r lo hi

end Accelerando.Crucible
