import Accelerando.Results.Utf8.Brake.Run
import Accelerando.Schedule.Tripwire
import Accelerando.Results.Utf8.Hidden

namespace Accelerando.Utf8.Brake
open Joint Stencil
open Dual (gear pairs slot fork surveyed)
open Fresh (ready uniform)

variable {b q i j : Nat} {x y : Fresh.Data}

theorem byteAt (eq : sector 64 x (b+j/64) = sector 64 y (b+j/64)) :
    offset b x j = offset b y j := by
  have h := congrFun eq (⟨j%64,by omega⟩ : Fin 64)
  simpa only [offset,sector,Nat.add_mul,Nat.add_assoc,Nat.mul_comm (j/64),Nat.div_add_mod] using h

theorem halo {u v : Stream} (eq : ∀ r, r ≤ j → j ≤ r+3 → u r = v r) :
    good u j ↔ good v j := by
  have past (k : Nat) (small : k < 3) : lane start u j k = lane start v j k := by
    unfold lane; split
    · exact eq _ (by omega) (by omega)
    rfl
  rw [good,good,Test,Test,past 0 (by decide),past 1 (by decide),past 2 (by decide),
    eq _ (Nat.le_refl _) (by omega)]

theorem survey (big : 512 ≤ q) (lt : i < pairs q)
    (eq : ∀ d, d < q → slot q d ≤ 2*i+1 →
      sector 64 x (b+d) = sector 64 y (b+d))
    (ok : surveyed (offset b x) (q*64) i) : surveyed (offset b y) (q*64) i := by
  have := Dual.split big
  constructor
  · intro k hk
    unfold Dual.low at hk
    refine (halo (u:=offset b x) ?_).mp (ok.1 k hk)
    intro r le near
    apply byteAt
    apply eq _ (by omega)
    unfold slot; dsimp only; (repeat' split) <;> omega
  intro k hk
  refine (halo (u:=offset b x) ?_).mp (ok.2 k hk)
  intro r le near
  rw [Dual.middle big] at le near
  apply byteAt
  apply eq _ (by omega)
  unfold slot; dsimp only; (repeat' split) <;> omega

private theorem failed (big : 512 ≤ q) (lt : i < pairs q)
    (bad : ¬ surveyed (offset b x) (q*64) i) : answer (b*64) (q*64) x = 0 := by
  have under : i < Dual.depth (q*64) := by rw [Dual.count big]; exact lt
  exact if_neg (fun yes => bad (passes yes (by omega) under))

theorem latch (b : Nat) (big : 512 ≤ q) :
    Tripwire (fun x j => sector 64 x (b+j)) (answer (b*64) (q*64)) (List.range q)
      (slot q) (bill b q) gear.reach := by
  refine ⟨List.nodup_range,?_,?_⟩
  · intro x y eq
    let k := cutAt b q x
    have stop := checked b x big
    have fits : k ≤ pairs q := bound b x big
    by_cases early : k < pairs q
    · have bad := stop.failed (by rw [Dual.count big]; exact early)
      have badY : ¬ surveyed (offset b y) (q*64) k := by
        refine mt (survey big early ?_) bad
        intro j hj rank
        have := size big fits
        exact (eq j (List.mem_range.mpr hj) (by change slot q j < charge q k; omega)).symm
      rw [failed big early bad,failed big early badY]
    have whole : bill b q x = q := by
      change charge q k = q
      rw [show k = pairs q by omega,full big]
    refine Fresh.enough (uniform b) (uniform q) (fun _ => x) 1 (fun _ => y) ?_ 0 (by decide)
    intro z hz
    have hz' : z.2 < q := hz.2
    exact eq z.2 (List.mem_range.mpr hz') (by rw [whole]; exact (Dual.rank big hz').1)
  intro x y shorter agree
  have order : cutAt b q y < cutAt b q x :=
    Nat.lt_of_not_ge (fun le => Nat.not_lt_of_ge (grows le) shorter)
  have early := Nat.lt_of_lt_of_le order (bound b x big)
  refine (checked b y big).failed (by rw [Dual.count big]; exact early)
    (survey big early ?_ ((checked b x big).passed _ order))
  intro j hj rank
  have := size big (bound b y big)
  exact agree j (List.mem_range.mpr hj) (by
    change slot q j+40 < charge q (cutAt b q y)
    omega)

variable {s : Sluice} {v : Pacer gear s}
  {bases r w : Nat → Nat} {data : Fresh.Stream} {n d : Nat}

theorem Scheduled.included (large : Dual.Large bases w n)
    (h : Scheduled v r bases w data n d) : Dual.Challenge s r bases w data n d := by
  obtain ⟨tr,taken⟩ := h.runs
  obtain ⟨_,_,_,actual⟩ := h.fits
  refine ⟨_,_,(actual tr taken).ledger,?_⟩
  intro other eq i hi
  exact (latch (bases i) (large i hi).1).replay _ _ (fun j _ hj => eq (i,j) ⟨hi,hj⟩)

/-- The first call starts from an empty stream. No stopping index
    is supplied to this order of physical launches. -/
theorem first (v : Pacer gear s) (w : Nat → Nat) (j : Nat) :
    launch v ready w (0,j) = v.offer (j+1) := by
  have z : Dual.motor.fromLine (v.clock.count ∘ ready) w 0 = 0 := by
    change Pool.Booking.start gear.reference 52 (fun _ => 0) w 0 = 0
    have a := Pool.Booking.endAt gear.reference 52 (fun _ => 0) w 0
    rw [Pool.Booking.full] at a
    change w 0+0 = _ at a
    omega
  unfold launch Convoy.fill Convoy.index
  simp only [z,Nat.zero_add]
  exact v.openAt (drain:=52) (by decide) 24 j

def time (v : Pacer gear s) (b q : Nat) (x : Fresh.Data) :=
  v.offer (bill b q x+52)

theorem serial (proof : mismatch.Closed) (v : Pacer gear s)
    (big : 512 ≤ q) {e : X86.SysV.Slice.Entry} (host : Fresh.Layout b q e) (x : Fresh.Data) :
    Scheduled v ready (uniform b) (uniform q) (fun _ => x) 1 (time v b q x) := by
  have h := schedule proof v (n:=1) (b:=uniform b) (w:=uniform q)
    (fun _ _ => ⟨big,e,host⟩) (fun _ => x) ready
  unfold Pacer.horizon at h
  rw [show (v.clock.count ∘ ready) = (fun _ => 0) from rfl,Pool.Booking.full] at h
  simpa only [time,List.range_one,demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,widths,uniform] using h

theorem enters (proof : mismatch.Closed) (v : Pacer gear s)
    (big : 512 ≤ q) {e : X86.SysV.Slice.Entry} (host : Fresh.Layout b q e) :
    ∃ a : Dual.Test s b q, (∀ x, a.deadline x = time v b q x) ∧
      (∀ x j, j ∈ a.keys x ↔ slot q j < bill b q x) ∧
      ∀ x j, a.start x j = v.offer (slot q j+1) := by
  have paid (x : Fresh.Data) :
      s.Fits (fun j => j ∈ List.range q ∧ slot q j < bill b q x)
        (fun j => v.offer (slot q j+1)) (time v b q x) := by
    have run := serial proof v big host x
    obtain ⟨tr,taken⟩ := run.runs
    obtain ⟨_,_,_,ok⟩ := run.fits
    have fit := (ok tr taken).ledger.paid
    have got := fit.pull (useKey:=fun j => j ∈ List.range q ∧ slot q j < bill b q x)
      (fun j => (0,j)) (fun _ hj => ⟨Nat.zero_lt_one,hj.2⟩) (fun _ _ _ _ h => (Prod.mk.inj h).2)
    simpa only [Function.comp_def,first,ordinal,uniform] using got
  refine ⟨(latch b big).enter v (time v b q) paid,fun _ => rfl,?_,fun _ _ => rfl⟩
  intro x j
  simp only [Tripwire.enter,List.mem_filter,List.mem_range,decide_eq_true_eq]
  have lt : bill b q x ≤ q := (size big (bound b x big)).2.2.2
  exact and_iff_right_of_imp (fun h => ((Dual.wiring big).range _).mp (Nat.lt_of_lt_of_le h lt))

end Accelerando.Utf8.Brake
