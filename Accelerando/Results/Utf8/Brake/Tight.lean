import Accelerando.Results.Utf8.Brake.Pilot
import Accelerando.Schedule.Emit

namespace Accelerando.Utf8.Brake.Squash
open Joint Zen2 Zen2.Weir X86.SysV
open Dual (Large Challenge Rivals)
open Fresh (ready uniform Layout)

variable (z : Pitch) {s : Sluice} {p : Pool} {b w : Nat → Nat} {n d q : Nat}
  {v : Pacer z.gear s} {x : Fresh.Stream}

/-- Execution of the fixed controller. The paid jobs, launch log,
    reorder slots and branch inputs share a single time base. -/
structure Flight (v : Pacer z.gear s) (b w : Nat → Nat) (x : Fresh.Stream)
    (n d : Nat) : Prop where
  big : ∀ i, 512 ≤ w i
  correct : Implements (validator z) (Slice.function answer)
  actual : ∃ tr normal, Runs z b w x n tr ∧ Runs z b w (fun _ _ => 0) n normal
  image : ∀ tr, Runs z b w x n tr → ∀ i, i < n →
    tr i = route z (b i*64) (w i*64) (cuts b w x i)
  rejoin : ∀ tr normal, Runs z b w x n tr → Runs z b w (fun _ _ => 0) n normal →
    ∀ i, i < n → Projection (tr i) (traces z b w x i) (normal i)
  space : Quarters .front (scores z b w x) (clocks z v b w x) (plans z v b w x) n d 150 5
  paid : s.Salvo supply ready (widths z b w x) (uses b w x) (ordinal w)
    (Fresh.lower b (traces z b w x)) n d (plans z v b w x) (launch z v b w x)
  online : ∀ t i, i < n →
    Cutover.drive (pilots z b w big) v.clock.live (signals z v b w x big) t i =
    if v.clock.live t then
      if pilotsAt z b w x big i ≤ v.clock.count t then
        some (Dispatch.record (scores z b w x i) (Dual.lower b w (traces z b w x) i)
          8 (widths z b w x i) (v.clock.count t-pilotsAt z b w x big i))
      else none
    else none
  issues : ∀ t i, i < n → Controller.decisions (plans z v b w x i) t =
    Dispatch.issue (Cutover.drive (pilots z b w big) v.clock.live (signals z v b w x big) t i)
  sends : ∀ t i j, i < n → (
    (Dual.slot (w i) j < widths z b w x i ∧ launch z v b w x (i,j) = t) ↔
      Dispatch.sends (Cutover.drive (pilots z b w big) v.clock.live (signals z v b w x big) t i)
        (Dual.slot (w i) j))
  circuit : ∀ ys, Cutover.Emits (pilots z b w big) v.clock.live (fails b w x) ys ↔
    ys = signals z v b w x big
  outcomes : ∀ i j t, signals z v b w x big i t = some j ↔
    j < Dual.pairs (w i) ∧ j ≤ cuts b w x i ∧
    (¬ Dual.surveyed (offset (b i) (x i)) (w i*64) j) ∧
    (clocks z v b w x i).atTick (46+15*(j+1)) = t

theorem fly (proof : mismatch.Closed) (v : Pacer z.gear s)
    (large : Large b w n) (big : ∀ i, 512 ≤ w i) (x : Fresh.Stream) :
    Flight z v b w x n (v.horizon z.drain ready (widths z b w x) n) := by
  have ok := (machine z proof).1
  obtain ⟨tr,run⟩ := large.inhabited ok x
  obtain ⟨normal,blank⟩ := large.inhabited ok (fun _ _ => 0)
  have fits : ∀ i, i < n → uses b w x i ≤ widths z b w x i ∧ widths z b w x i ≤ w i := by
    intro i _
    have cost := budget z (big i) (bound (b i) (x i) (big i))
    refine ⟨Nat.le_trans ?_ cost.1,cost.2.2⟩
    unfold uses consumed charge
    split <;> omega
  have age (i : Nat) : (scores z b w x i).age = 15 := by
    unfold scores chart; split <;> rfl
  have h := v.deploy z.room 24 ready (widths z b w x)
    (tape:=Fresh.lower b (traces z b w x)) (rank:=ordinal w)
    (score:=scores z b w x) (used:=uses b w x) (size:=w)
    (unit:=.front) (width:=5) (age:=15) (cap:=supply)
    (fun i _ => permit z _ (big i) (bound _ _ (big i)))
    (fun i _ => by rw [age i]; exact seats z _ _) (fun i _ => Nat.le_of_eq (age i))
    (fun _ _ => rfl) (fun _ => Nat.le_refl _) (fun i _ => Dual.wiring (big i)) fits
  refine ⟨big,ok,⟨tr,normal,run,blank⟩,fun _ => identifies z big proof,
    fun _ _ => erasure z big proof,
    h.1,h.2,fun t i _ => driven z v big t i,?_,?_,closed z v big,feedback z v big⟩
  · intro t i hi
    have same : plans z v b w x i = (Scoreboard.plan (scores z b w x i).tile).map
        (clocks z v b w x i).warp := h.1.same i hi
    rw [same,Dispatch.shift (timed z v (b:=b) (x:=x) big i),driven]
    split
    · split
      · exact Dispatch.localIssue (permit z (b i) (big i) (bound _ _ (big i))).core.order _ _ _ _
      rfl
    rfl
  intro t i j _
  rw [launched z v big,v.clock.atLive,driven]
  by_cases openNow : v.clock.live t
  · simp only [openNow,true_and]
    by_cases arrived : pilotsAt z b w x big i ≤ v.clock.count t
    · rw [if_pos arrived]
      change _ ↔ (Dual.slot (w i) j < widths z b w x i ∧
        (Dual.slot (w i) j+1)*8 = v.clock.count t-pilotsAt z b w x big i)
      apply and_congr_right
      intro; omega
    rw [if_neg arrived]
    exact iff_of_false (fun h => arrived (by omega)) id
  simp [openNow, Dispatch.sends]

theorem Flight.included (h : Flight z v b w x n d) : Challenge s ready b w x n d := by
  refine ⟨_,_,h.paid.ledger,?_⟩
  intro other eq i hi
  refine (latch z (b i) (h.big i)).replay _ _ (fun j _ hj => eq (i,j) ⟨hi,?_⟩)
  exact Nat.lt_of_lt_of_le hj (budget z (h.big i) (bound _ _ (h.big i))).1

def Served (v : Pacer z.gear s) (b w : Nat → Nat) (n d : Nat) :=
  ∀ x, ∃ t, t ≤ d ∧ Flight z v b w x n t

theorem Served.included (h : Served z v b w n d) : Rivals s ready b w n d := by
  intro x
  obtain ⟨t,le,ok⟩ := h x
  obtain ⟨need,start,ledger,replay⟩ := ok.included z
  exact ⟨need,start,⟨ledger.paid.trim (fun k hk => ⟨hk,Nat.le_trans (ledger.paid.done k hk) le⟩),
    fun i hi => Nat.le_trans (ledger.last i hi) le,ledger.fresh⟩,replay⟩

theorem burst (proof : mismatch.Closed) (rate : (z.gear.guard s).Rate p)
    (large : Large b w n) (big : ∀ i, 512 ≤ w i) :
    ∃ t, Served z (Pacer.eager z.gear s) b w n t ∧
      t*p.channels ≤ (demand w (List.range n)+z.drain)*p.latency := by
  let v := Pacer.eager z.gear s
  obtain ⟨_,rule,tight⟩ := rate.tight
  refine ⟨v.horizon z.drain ready w n,fun x =>
    ⟨_,?_,fly z proof v large big x⟩,(Pacer.phase rate rule tight).burst z.drain w n⟩
  unfold Pacer.horizon
  rw [show v.clock.count ∘ ready = (fun _ => 0) from rfl,Pool.Booking.full,Pool.Booking.full]
  apply v.sorted
  apply Nat.add_le_add_right
  exact demand_mono fun i _ => (budget z (big i) (bound _ _ (big i))).2.2

theorem saturation (proof : mismatch.Closed) (rate : s.Rate p)
    (core : 8*p.channels ≤ p.latency) (reach : s.transit*p.channels ≤ p.latency*z.reach)
    (big : 512 ≤ q) (host : ∀ i, ∃ e, Layout (b i) q e)
    (x : Fresh.Stream) (valid : ∀ i, Fresh.result b (uniform q) i (x i) = 1) :
    Slope (Served z (Pacer.eager z.gear s) b (uniform q)) (Challenge s ready b (uniform q) x)
      (q*p.latency) p.channels (z.drain*p.latency) 0 := by
  have prev := Offline.saturation z proof rate core reach big host x valid
  refine ⟨p.openLane,?_,fun run => run.included z x,prev.lower⟩
  intro n
  have large : Large b (uniform q) n := fun i _ => ⟨big,host i⟩
  obtain ⟨t,run,limit⟩ := burst z proof ((Gear.covered (g:=z.gear) rate).mpr ⟨core,reach⟩)
    large (fun _ => big)
  have count : demand (uniform q) (List.range n) = n*q := by
    simp [demand,List.map_const',List.sum_replicate_nat]
  rw [count,Nat.add_mul,Nat.mul_assoc] at limit
  exact ⟨_,run,limit⟩

theorem peak (proof : mismatch.Closed) (rate : s.Rate p)
    (core : 8*p.channels ≤ p.latency) (reach : s.transit*p.channels ≤ p.latency*z.reach)
    (big : 512 ≤ q) (host : ∀ i, ∃ e, Layout (b i) q e) :
    Slope (Served z (Pacer.eager z.gear s) b (uniform q)) (Rivals s ready b (uniform q))
      (q*p.latency) p.channels (z.drain*p.latency) 0 := by
  have all := saturation z proof rate core reach big host (fun _ _ => 0) (Fresh.blank b (uniform q))
  exact ⟨all.positive,all.attain,Served.included z,fun rival => all.lower (rival _)⟩

end Accelerando.Utf8.Brake.Squash
