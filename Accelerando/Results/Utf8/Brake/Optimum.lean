import Accelerando.Results.Utf8.Brake.Watch

namespace Accelerando.Utf8.Brake.Offline
open Joint
open Dual (Large Challenge Rivals)
open Fresh (ready uniform Layout)

variable (z : Pitch) {s : Sluice} {p : Pool} {b w r : Nat → Nat} {n q d : Nat}
  {v : Pacer z.gear s} {x : Fresh.Stream}

def Served (v : Pacer z.gear s) (r b w : Nat → Nat) (n d : Nat) :=
  Large b w n ∧ ∀ x, ∃ t, t ≤ d ∧ Scheduled z v r b w x n t

theorem Served.included (h : Served z v r b w n d) : Rivals s r b w n d := by
  intro x
  obtain ⟨_,le,ok⟩ := h.2 x
  obtain ⟨need,start,ledger,replay⟩ := ok.included z h.1
  exact ⟨need,start,⟨ledger.paid.trim (fun k hk =>
    ⟨hk,Nat.le_trans (ledger.paid.done k hk) le⟩),
    fun i hi => Nat.le_trans (ledger.last i hi) le,ledger.fresh⟩,replay⟩

theorem shorter (v : Pacer z.gear s) (large : Large b w n) (x : Fresh.Stream) :
    v.horizon z.drain ready (widths z b w x) n ≤ v.horizon z.drain ready w n := by
  unfold Pacer.horizon
  rw [show v.clock.count ∘ ready = (fun _ => 0) from rfl,Pool.Booking.full,Pool.Booking.full]
  apply v.sorted
  apply Nat.add_le_add_right
  refine demand_mono fun i hi => ?_
  have big := (large i (List.mem_range.mp hi)).1
  exact (size z big (bound _ _ big)).2.2.2

theorem burst (proof : mismatch.Closed) (rate : (z.gear.guard s).Rate p) (large : Large b w n) :
    ∃ t, Served z (Pacer.eager z.gear s) ready b w n t ∧
      t*p.channels ≤ (demand w (List.range n)+z.drain)*p.latency := by
  let a := Pacer.eager z.gear s
  obtain ⟨_,rule,tight⟩ := rate.tight
  exact ⟨a.horizon z.drain ready w n,⟨large,fun data =>
    ⟨_,shorter z a large data,schedule z proof a large data ready⟩⟩,
    (Pacer.phase rate rule tight).burst z.drain w n⟩

/-- One deadline for all inputs. Exclusion needs only one all-valid
    stream, chosen by the rival's challenger. -/
theorem saturation (proof : mismatch.Closed) (rate : s.Rate p)
    (core : 8*p.channels ≤ p.latency) (reach : s.transit*p.channels ≤ p.latency*z.reach)
    (big : 512 ≤ q) (host : ∀ i, ∃ e, Layout (b i) q e)
    (x : Fresh.Stream) (valid : ∀ i, Fresh.result b (uniform q) i (x i) = 1) :
    Slope (Served z (Pacer.eager z.gear s) ready b (uniform q)) (Challenge s ready b (uniform q) x)
      (q*p.latency) p.channels (z.drain*p.latency) 0 := by
  refine ⟨p.openLane,?_,fun run => run.included z x,?_⟩
  · intro n
    have large : Large b (uniform q) n := fun i _ => ⟨big,host i⟩
    obtain ⟨t,run,limit⟩ := burst z proof ((Gear.covered (g:=z.gear) rate).mpr ⟨core,reach⟩) large
    have count : demand (uniform q) (List.range n) = n*q := by
      simp [demand,List.map_const',List.sum_replicate_nat]
    rw [count,Nat.add_mul,Nat.mul_assoc] at limit
    exact ⟨_,run,limit⟩
  intro n d rival
  have low := Dual.forced rate (fun i _ => valid i) (fun _ _ _ => Nat.le_refl _) rival
  rw [Pool.closed] at low
  exact low

theorem peak (proof : mismatch.Closed) (rate : s.Rate p)
    (core : 8*p.channels ≤ p.latency) (reach : s.transit*p.channels ≤ p.latency*z.reach)
    (big : 512 ≤ q) (host : ∀ i, ∃ e, Layout (b i) q e) :
    Slope (Served z (Pacer.eager z.gear s) ready b (uniform q)) (Rivals s ready b (uniform q))
      (q*p.latency) p.channels (z.drain*p.latency) 0 := by
  have all := saturation z proof rate core reach big host (fun _ _ => 0) (Fresh.blank b (uniform q))
  exact ⟨all.positive,all.attain,Served.included z,fun rival => all.lower (rival _)⟩

theorem response (rate : (z.gear.guard s).Rate p) (base : Nat) (data : Fresh.Data) :
    time z (Pacer.eager z.gear s) base q data * p.channels ≤ (bill z base q data+z.drain)*p.latency := by
  obtain ⟨_,rule,tight⟩ := rate.tight
  exact (Pacer.phase rate rule tight).late _

end Accelerando.Utf8.Brake.Offline
