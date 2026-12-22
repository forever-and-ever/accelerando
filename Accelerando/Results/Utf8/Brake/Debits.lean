import Accelerando.Results.Utf8.Brake.Prior
import Accelerando.Results.Utf8.Brake.Tight

namespace Accelerando.Utf8.Brake.Squash
open Joint
open Fresh (ready uniform)
open Dual (pairs fork slot)

variable (z : Pitch) {s : Sluice} {p : Pool} {q b i k : Nat} {x : Fresh.Data}
  {fault : Nat → Fresh.Data}

def spent (b q : Nat) (x : Fresh.Data) := lines z q (cutAt b q x)
def time (v : Pacer z.gear s) (b q : Nat) (x : Fresh.Data) :=
  v.offer (spent z b q x+z.drain)

theorem serial (proof : mismatch.Closed) (v : Pacer z.gear s)
    (big : 512 ≤ q) {e : X86.SysV.Slice.Entry} (host : Fresh.Layout b q e) (x : Fresh.Data) :
    Flight z v (uniform b) (uniform q) (fun _ => x) 1 (time z v b q x) := by
  have h := fly z proof v (n:=1) (b:=uniform b) (w:=uniform q)
    (fun _ _ => ⟨big,e,host⟩) (fun _ => big) (fun _ => x)
  unfold Pacer.horizon at h
  rw [show (v.clock.count ∘ ready) = (fun _ => 0) from rfl,Pool.Booking.full] at h
  simpa only [time,spent,List.range_one,demand,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero,widths,cuts,uniform] using h

theorem order (big : 512 ≤ q) (left : i ≤ pairs q) (right : k ≤ pairs q)
    (less : lines z q i < lines z q k) : charge z q i < charge z q k := by
  have := Dual.split big
  have := z.bounds
  unfold lines at less
  unfold charge
  (repeat' split at *) <;> unfold hinted at * <;> omega

theorem tripwire (b : Nat) (big : 512 ≤ q) :
    Tripwire (fun x j => sector 64 x (b+j)) (answer (b*64) (q*64)) (List.range q)
      (slot q) (spent z b q) z.gear.reach :=
  (latch z b big).extend (fun x => (budget z big (bound b x big)).1)
    (fun x y => order z big (bound b y big) (bound b x big))

/-- The real paid flight belongs to the causal acquisition class
    used to exclude faster fault searches. -/
theorem enters (proof : mismatch.Closed) (v : Pacer z.gear s)
    (big : 512 ≤ q) {e : X86.SysV.Slice.Entry} (host : Fresh.Layout b q e) :
    ∃ a : Dual.Test s b q, (∀ x, a.deadline x = time z v b q x) ∧
      (∀ x j, j ∈ a.keys x ↔ slot q j < spent z b q x) ∧
      ∀ x j, a.start x j = v.offer (slot q j+1) := by
  have paid (x : Fresh.Data) :
      s.Fits (fun j => j ∈ List.range q ∧ slot q j < spent z b q x)
        (fun j => v.offer (slot q j+1)) (time z v b q x) := by
    have h := (serial z proof v big host x).paid.ledger.paid
    have got := h.pull (useKey:=fun j => j ∈ List.range q ∧ slot q j < spent z b q x)
      (fun j => (0,j)) (fun _ hj => ⟨Nat.zero_lt_one,hj.2⟩) (fun _ _ _ _ a => (Prod.mk.inj a).2)
    have price (w : Nat → Nat) (j : Nat) :
        v.send z.room 24 ready w (0,j) = v.offer (j+1) := Offline.first z v w j
    simpa only [Function.comp_def,launch,price,ordinal,uniform] using got
  refine ⟨(tripwire z b big).enter v (time z v b q) paid,fun _ => rfl,?_,fun _ _ => rfl⟩
  intro y j
  simp only [Tripwire.enter,List.mem_filter,List.mem_range,decide_eq_true_eq]
  have lt : spent z b q y ≤ q := (budget z big (bound b y big)).2.2
  exact and_iff_right_of_imp (fun h => ((Dual.wiring big).range _).mp (Nat.lt_of_lt_of_le h lt))

def cost (s : Sluice) := time z (Pacer.eager z.gear s)

theorem response (rate : (z.gear.guard s).Rate p) (y : Fresh.Data) :
    cost z s b q y*p.channels ≤ (spent z b q y+z.drain)*p.latency := by
  obtain ⟨_,rule,tight⟩ := rate.tight
  exact (Pacer.phase rate rule tight).late _

def allowance := z.drain+2+max 58 (2*z.lead+4)

theorem liable (cover : (z.gear.guard s).Rate p) (big : 512 ≤ q)
    (yes : answer (b*64) (q*64) x = 1) (bad : Dual.hidden b q x fault) :
    Liability p (List.range q) fault (cost z s b q) (exposure q) z.drain (allowance z) := by
  refine ⟨?_,?_,?_,fun _ _ _ _ eq => distinct eq⟩
  · rw [List.length_range]
    exact fun y => Nat.le_trans (response z cover y)
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (budget z big (bound b y big)).2.2 _))
  · intro j hj
    have h := cutLimit big (List.mem_range.mp hj) yes (bad.localize j hj) (bad.changes j hj)
    have fit := bound b (fault j) big
    have := Dual.split big
    refine Nat.le_trans (response z cover (fault j)) (Nat.mul_le_mul_right _ ?_)
    unfold allowance spent lines hinted
    split <;> omega
  rw [List.length_range]
  exact fun j hj => below big (List.mem_range.mp hj)

def cap (q n : Nat) (mass : Nat → Nat) :=
  Liability.budget (List.range q) (exposure q) z.drain (allowance z) n mass

open Offline (floor risk)

variable {a : Sluice} {r : Pool}

theorem prior (cover : (z.gear.guard s).Rate p) (rival : a.Rate r)
    (big : 512 ≤ q) (yes : answer (b*64) (q*64) x = 1)
    (bad : Dual.hidden b q x fault) (other : Dual.Test a b q) (n : Nat) (mass : Nat → Nat) :
    risk x fault q n mass (cost z s b q)*p.channels ≤ cap z q n mass*p.latency ∧
    floor q n mass*r.latency ≤ risk x fault q n mass other.deadline*r.channels := by
  exact (liable z cover big yes bad).prior bad other rival n mass

theorem insured (cover : (z.gear.guard s).Rate p) (rival : a.Rate r)
    (big : 512 ≤ q) (yes : answer (b*64) (q*64) x = 1)
    (bad : Dual.hidden b q x fault) (other : Dual.Test a b q) (n : Nat) (mass : Nat → Nat)
    (room : 10*(cap z q n mass*p.latency)*r.channels ≤ 11*(floor q n mass*r.latency)*p.channels) :
    10*risk x fault q n mass (cost z s b q) ≤ 11*risk x fault q n mass other.deadline := by
  exact (liable z cover big yes bad).insure bad other rival n mass room

theorem ordinary (big : 512 ≤ q) (yes : answer (b*64) (q*64) x = 1) :
    cost z s b q x = Offline.cost z s b q x := by
  unfold cost time spent Offline.cost Offline.time bill
  rw [clear big yes,lines,if_neg (Nat.lt_irrefl _),full z big]

theorem inversion (a : Pitch) (order : a.lead ≤ z.lead)
    (big : 512 ≤ q) (yes : answer (b*64) (q*64) x = 1) :
    cost z s b q x * (q+13) ≤ cost a s b q x * (q+z.drain) := by
  rw [ordinary z big yes,ordinary a big yes]
  exact Offline.inversion a z order big yes

theorem basin (rate : s.Rate p) (cover : (z.gear.guard s).Rate p)
    (big : 512 ≤ q) (yes : answer (b*64) (q*64) x = 1) (bad : Dual.hidden b q x fault)
    (other : Dual.Test s b q) (v : Nat) (m : Nat → Nat)
    (room : 20*(v*z.drain + demand m (List.range q)*allowance z) +
      21*disparity m (List.range q) ≤ 2*(v*q)+(q+1)*demand m (List.range q)) :
    10*Liability.risk (List.range q) x fault v m (cost z s b q) ≤
      11*Liability.risk (List.range q) x fault v m other.deadline :=
  (liable z cover big yes bad).basin bad other rate v m (by rw [List.length_range]; exact room)

theorem uniformRisk (rate : s.Rate p) (cover : (z.gear.guard s).Rate p)
    (long : 20*allowance z ≤ q+1) (yes : answer (b*64) (q*64) x = 1)
    (bad : Dual.hidden b q x fault) (other : Dual.Test s b q) (n m : Nat) :
    10*(n*cost z s b q x+m*demand (cost z s b q ∘ fault) (List.range q)) ≤
      11*(n*other.deadline x+m*demand (other.deadline ∘ fault) (List.range q)) := by
  unfold allowance at long
  apply (liable z cover (by omega) yes bad).uniform bad other rate
  · rw [List.length_range]; omega
  rw [List.length_range]; exact long

end Accelerando.Utf8.Brake.Squash
