import Accelerando.Results.Utf8.Mosaic.Footprint
import Accelerando.Schedule.Procession
import Accelerando.Bounds.Intake

namespace Accelerando.Utf8.Mosaic
open Joint X86 X86.SysV X86.Vex Zen2 Zen2.Weir
open Hot (Caller)

def lines (e : Slice.Entry) := (sectors 64 (Slice.base e) (Slice.size e)).length
def volume (e : Caller) (n : Nat) := demand (fun i => lines (e i)) (List.range n)

/-- A local view of the shared conveyor. Not a reset or a new resource. -/
def channel (s : Spool) (e : Caller) (i : Nat) : Spool :=
  ⟨⟨fun k => s.clock.atTick (volume e i+k),
    fun k => s.clock.step (volume e i+k)⟩,s.room⟩

def payload (e : Caller) (tr : Nat → List Event) (i : Nat) :=
  tape (Slice.base (e i)/64) (tr i)

def Backed (e : Slice.Entry) (tr : List Event) :=
  ∀ x ∈ tape (Slice.base e/64) tr, ∀ ks, x.probe = Probe.demand ks → ∀ k ∈ ks, k < lines e

def Accept (e : Slice.Entry) := answer (Slice.base e) (Slice.size e) e.data = 1

def Rival (s : Spool) (e : Caller) :=
  s.clock.Intake (fun _ => sector (V:=Byte) 64)
    (fun i => answer (Slice.base (e i)) (Slice.size (e i))) (fun i => (e i).data)

structure Witness (s : Spool) (e : Caller) (n d : Nat) : Prop where
  correct : Implements auto (Slice.function answer)
  feasible : ∃ tr, Hot.Actual auto e n tr
  service : s.clock.atTick (volume e n) ≤ d
  pays : ∀ tr, Hot.Actual auto e n tr →
    (∀ i, i < n → Backed (e i) (tr i)) ∧
    Spool.Batch (channel s e) supply .front 19 5 (payload e tr) n d

structure Ticket (s : Spool) (e : Slice.Entry) (a b : Nat) : Prop where
  legal : Legal e
  big : 512 ≤ Slice.size e
  cover : ∃ u : Budget, u.bank = s ∧ u.base = Slice.base e ∧
    u.last = Slice.base e+Slice.size e ∧ u.due u.base = a ∧ u.endAt = b ∧ u.Covered e.data

variable {s : Spool} {e : Caller} {t : Nat → Nat} {n d : Nat}

theorem floor (yes : ∀ i, Accept (e i)) :
    Rival s e n d ↔ s.clock.atTick (volume e n) ≤ d :=
  Cadence.intake fun i => basis (by decide : 0 < 64) (yes i)

theorem attain (proof : mismatch.Closed) (ok : ∀ i, Ticket (channel s e i) (e i) (t i) (t (i+1)))
    (paid : s.clock.atTick (volume e n) ≤ t n+19) :
    Witness s e n (t n+19) := by
  have correct := (traced proof).1
  refine ⟨correct,?_,paid,?_⟩
  · have each (i : Nat) : ∃ tr t, auto.returns (e i) t tr := by
      obtain ⟨u,tr,run⟩ := (correct.total _ (ok i).legal).2
      exact ⟨tr,u,run⟩
    exact ⟨fun i => (each i).choose,fun i _ => (each i).choose_spec⟩
  intro tr ran
  constructor
  · intro i hi x mem ks tag k key
    obtain ⟨_,call⟩ := ran _ hi
    have big := (ok i).big
    have limit := (envelope proof (ok i).legal big call).limit x mem ks tag k key
    rw [lines,sectors,List.length_range',if_neg (by omega : Slice.size (e i) ≠ 0)]
    exact limit
  apply Spool.procession (time:=t) (fun _ => Nat.le_refl _)
  intro i hi
  obtain ⟨_,call⟩ := ran _ hi
  obtain ⟨legal,big,u,bank,start,stop,enter,done,safe⟩ := ok i
  rw [← bank,payload,← start,← enter,← done]
  exact Budget.scheduled proof legal safe start.symm stop.symm big call

/-- The fill is shared. No repetition or distribution assumption on
    the bytes, just an intake price and attainable intervals. -/
theorem sustained {q cost fill : Nat} (yes : ∀ i, Accept (e i))
    (size : ∀ i, lines (e i) = q)
    (supply : ∀ m, s.clock.atTick m = s.clock.atTick 0 + m*cost)
    (ok : ∀ i, Ticket (channel s e i) (e i)
      (s.clock.atTick 0+i*(q*cost)+fill) (s.clock.atTick 0+(i+1)*(q*cost)+fill)) :
    Slope (Witness s e) (Rival s e) (q*cost) 1 (s.clock.atTick 0+fill+19) 0 := by
  have clock (m : Nat) : s.clock.atTick (volume e m) = s.clock.atTick 0+m*(q*cost) := by
    rw [supply]
    simp [volume,demand,size,List.sum_replicate_nat,Nat.mul_assoc,List.map_const']
  refine ⟨by decide,?_,fun h => (floor yes).mpr h.service,?_⟩
  · intro m
    exact ⟨_,attain (t:=fun i => s.clock.atTick 0+i*(q*cost)+fill) (n:=m)
      mismatch.unsat ok (by rw [clock];omega),by omega⟩
  intro m d rival
  rw [floor yes,clock] at rival
  omega

end Accelerando.Utf8.Mosaic
