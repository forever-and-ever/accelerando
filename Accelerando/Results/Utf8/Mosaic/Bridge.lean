import Accelerando.Results.Utf8.Mosaic.Machine

namespace Accelerando.Utf8.Mosaic
open X86 X86.Vex X86.SysV ISA

set_option maxRecDepth 16384
set_option maxHeartbeats 750000

variable {e : Slice.Entry} {s t : Vex.State} {p n : Nat} {tr : List Event}

def enterAt (pc : Nat) (e : Slice.Entry) (t : Vex.State) (tr : List Event) :=
  Trip e pc (enter e) tr t

/-- Agreement at the streaming entry on every legal call. The
    preceding guard changed and the old image has grown a suffix. -/
theorem brakeSame (law : LaneLaw) (ok : Legal e) :
    enterAt Dual.base e t tr ↔ Brake.run .h12 e t tr := by
  have move {u a} (run : Brake.run .h12 e u a) : enterAt Dual.base e u a :=
    (enclave e).run (by decide) run
  refine ⟨fun h => ?_,move⟩
  obtain ⟨u,a,ran,_,_⟩ := Brake.execute .h12 law _ ok
  obtain ⟨rfl,rfl⟩ := Cursor.From.unique h (move ran)
  exact ran

theorem raw (law : LaneLaw) :
    Implements (ISA.decode (enterAt 0) leave some) (Slice.function answer) ∧
      ∀ {s t tr}, Legal s → (ISA.decode (enterAt 0) leave some).returns s t tr → tr = record s := by
  apply ISA.traced (record:=fun e tr => tr = record e)
  · intro e ok
    obtain ⟨t,ran,num⟩ := executes law e ok
    have go := transfer (pc:=0) (by decide) ((Cursor.Observed.fromZero ran).extend Guard.body)
    exact ⟨t,_,_,go,rfl,returnsAt (by decide +kernel) go num,rfl⟩
  exact fun a b => Cursor.From.unique a b

theorem receive (law : LaneLaw) (ok : Legal e) (r : Guard.Rest e s p n) :
    ∃ t tr, Trip e base s tr t ∧ gpr t.cpu 0 = answer p n e.data ∧ PathShape p n e.data tr := by
  obtain ⟨t,tr,ran,num,shape⟩ := execute law _ (r.whereAt.legal ok rfl)
  have go := tailCompare (p:=program) (pc:=base) (d:=6) (n:=704)
    r.whereAt r.pred (by decide +kernel) ran
  change gpr t.cpu 0 = answer (gpr s.cpu 7) (gpr s.cpu 6) s.mem at num
  change PathShape (gpr s.cpu 7) (gpr s.cpu 6) s.mem tr at shape
  rw [r.ptr,r.count,r.same] at num shape
  exact ⟨_,_,go,num,shape⟩

theorem received (law : LaneLaw) (ok : Legal e) (r : Guard.Rest e s p n)
    (ran : Trip e base s tr t) : PathShape p n e.data tr := by
  obtain ⟨_,_,actual,_,shape⟩ := receive law ok r
  rw [(Cursor.From.unique ran actual).1]
  exact shape

theorem land (law : LaneLaw) (ok : Legal e) : Guard.Entry e program base := by
  refine ⟨by decide +kernel,?_,fun high ran => transfer (Or.inr high) ran,?_⟩
  · intro pc i skip fetch
    have diff : 134 ≠ pc := by
      rintro rfl
      exact skip (Option.some.inj (fetch.symm.trans
        (show Guard.program[134]? = some Guard.escape by decide +kernel)))
    apply Cursor.firstFetch
    rw [core,List.getElem?_set_ne (by omega)]
    exact Cursor.firstFetch fetch
  intro s p n r
  obtain ⟨t,tr,ran,num,_⟩ := receive law ok r
  exact ⟨t,tr,ran,num⟩

def auto := ISA.decode (enterAt Guard.base) leave some

def route (e : Slice.Entry) (tr : List Event) :=
  512 ≤ Slice.size e → ∃ tail, tr = code Guard.entry ++ tail ∧
    Guard.March e program base (Slice.base e) (Slice.size e) tail

theorem traced (proof : mismatch.Closed) :
    Implements auto (Slice.function answer) ∧
      ∀ {e t tr}, Legal e → auto.returns e t tr → route e tr := by
  apply ISA.traced (record:=route)
  · intro e ok
    have law := laneOfUnsat proof
    obtain ⟨t,tr,ran,num,log⟩ := Guard.history e ok law (land law ok)
    exact ⟨t,tr,tr,ran,rfl,returnsAt (by decide +kernel) ran num,log⟩
  exact fun a b => Cursor.From.unique a b

theorem charge (proof : mismatch.Closed) : Hot.Route auto := by
  refine ⟨(traced proof).1,?_⟩
  intro e t tr n ok hot fit ran b
  obtain ⟨_,rfl,march⟩ := (traced proof).2 ok ran (by have := hot.1; omega)
  rw [march.plain n hot.1 hot.2,Joint.Station.tasks,Hot.lowerTo fit]

theorem automatic : Implements auto (Slice.function answer) := (traced mismatch.unsat).1

theorem optimum {e : Hot.Caller} {m : Nat} (hot : Hot.Eligible e (fun _ => m)) :
    Slope (Hot.Witness auto e) (Hot.Rival e) (16*(m+1)+1) 2 38 0 :=
  Hot.optimum (charge mismatch.unsat) hot

end Accelerando.Utf8.Mosaic
