import Accelerando.Results.Utf8.Mosaic.Run

namespace Accelerando.Utf8.Mosaic
open X86 X86.SysV X86.Vex X86.Packed ISA

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

def prep (p : Nat) := code prime ++ group p 0 seed ++ code [limit]
def header (p : Nat) := code entry ++ prep p ++ paid (p+64)

def Journey (p n : Nat) (v : Stream) (tr : List Event) :=
  (∃ tail, tr = header p ++ code reserve ++ tail ∧ Route p n v 320 tail) ∨
    tr = header p ++ code reject

variable {e : Slice.Entry} {d : Buffer e} {s : Vex.State}

private theorem table (same : s.mem = d.mem) (loc : gpr s.cpu 7 = d.ptr)
    (count : gpr s.cpu 6 = d.n) :
    ∃ u, Leg e 388 s (code prime) 398 u ∧ d.Ready u ∧ d.Fixed u := by
  have := d.long
  have := d.fits
  have safe : Safe e s prime := by
    refine ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,?_,trivial⟩
    change 64 ≤ gpr s.cpu 7 + gpr s.cpu 6 + 0 ∧
      gpr s.cpu 7 + gpr s.cpu 6 + 0 - 64 < 2^64
    omega
  let t := act s prime
  have run : Leg e 388 s (code prime) 398 t :=
    Dual.segment (image:=program) (pc:=388) (by decide +kernel) safe
  refine ⟨_,run,⟨same,loc,count,rfl,?_⟩,same,rfl,?_,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · funext i
    exact BitVec.xor_self
  change (BitVec.ofNat 64 (gpr s.cpu 7 + gpr s.cpu 6 + 0 - 64)).toNat = _
  rw [loc,count,exactWord (by omega)]
  omega

private theorem unchanged (t : Vex.State) :
    gpr (act (act t seed) [limit]).cpu 7 = gpr (act t Text.first).cpu 7 ∧
      (act (act t seed) [limit]).cpu.v 0 = (act t Text.first).cpu.v 0 := by
  rw [show Text.first = seed ++ [.sub 6 64] by rfl]
  have h : act t (seed ++ [.sub 6 64]) = act (act t seed) [.sub 6 64] := List.foldl_append
  rw [h]
  exact ⟨rfl,rfl⟩

private theorem begin (law : LaneLaw) (large : 704 ≤ d.n)
    (same : s.mem = d.mem) (loc : gpr s.cpu 7 = d.ptr) (count : gpr s.cpu 6 = d.n) :
    ∃ u, Leg e 388 s (prep d.ptr) 435 u ∧ Mark d u 64 64 := by
  obtain ⟨t,run,ready,fixed⟩ := table same loc count
  have valid : Safe e t (seed ++ [.sub 6 64]) := Buffer.startSafe ready
  have traceSeed : trace t seed = group d.ptr 0 seed := by
    have eq : trace t (seed ++ [.sub 6 64]) = group d.ptr 0 (seed ++ [.sub 6 64]) :=
      Buffer.firstLog ready
    unfold trace group at eq
    rw [Cursor.log_append,List.map_append] at eq
    exact List.append_cancel_right eq
  let u := act t seed
  have next : Leg e 398 t (group d.ptr 0 seed) 434 u := by
    rw [← traceSeed]
    exact Dual.segment (image:=program) (pc:=398) (by decide +kernel) valid.left
  have f : d.Fixed u := fixed.through (by decide +kernel)
  have := d.fits
  have := f.stop
  have safe : Safe e u [limit] := by
    refine ⟨?_,trivial⟩
    change 640 ≤ gpr u.cpu 8 + 0 + 0 ∧ gpr u.cpu 8 + 0 + 0 - 640 < 2^64
    omega
  have endAt : Leg e 434 u (code [limit]) 435 (act u [limit]) :=
    Dual.segment (image:=program) (pc:=434) (by decide +kernel) safe
  refine ⟨_,(run.link next).link endAt,f.through (by decide +kernel),?_,?_,?_⟩
  · have fit : d.ptr+64 < 2^64 := by omega
    rw [(unchanged t).1,(Buffer.firstFacts t).1]
    exact plus (b:=64) ready.origin fit
  · change (BitVec.ofNat 64 (gpr u.cpu 8-640)).toNat = _
    rw [exactWord (by omega)]
    omega
  rw [(unchanged t).2]
  exact Buffer.firstClear law ready fixed

def run (e : Slice.Entry) (t : Vex.State) (tr : List Event) :=
  Trip e base (enter e) tr t

def validator := ISA.decode run leave some

def PathShape (p n : Nat) (m : Stream) (tr : List Event) :=
  (704 ≤ n → Journey p n (fun i => m (p+i)) tr) ∧
  (128 ≤ n → n < 704 → tr = code entry ++ direct p n)

def exactTrace (e : Slice.Entry) (tr : List Event) :=
  PathShape (Slice.base e) (Slice.size e) e.data tr

theorem execute (law : LaneLaw) (e : Slice.Entry) (ok : Legal e) :
    ∃ t tr, run e t tr ∧ gpr t.cpu 0 = answer (Slice.base e) (Slice.size e) e.data ∧
      exactTrace e tr := by
  let u := step Text.constants (enter e) (.cmpImm 6 704)
  have start : Leg e base (enter e) (code [.cmpImm 6 704]) 387 u :=
    Cursor.Track.one (c:=cursor e Text.constants) (i:=.cmpImm 6 704) (s:=enter e)
      (observe:=Vex.observe) (pc:=base) (by decide +kernel) (by simp [cursor]) trivial
  have dispatch : Leg e base (enter e) (code entry) (if Slice.size e < 704 then 0 else 388) u := by
    refine start.link (branchAt (pc:=387) (cc:=.below) (dst:=0) (wide:=true)
      (by decide +kernel) rfl ?_)
    change (if decide (Slice.size e < 704) then 0 else 388) = _
    simp
  split at dispatch
  · have ready : Guard.Rest e u (Slice.base e) (Slice.size e) :=
      ⟨rfl,rfl,rfl,rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
    obtain ⟨t,tr,ran,result,shape⟩ := ready.raw law ok
    exact ⟨_,_,dispatch.transfer (transfer (by decide) ran),result,fun _ => by omega,
      fun lo _ => congrArg (code entry ++ ·) (shape lo)⟩
  let d : Buffer e := ⟨Slice.base e,Slice.size e,e.data,by omega,ok.2.2.1,
    .inl ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
  have big : 704 ≤ d.n := by change 704 ≤ Slice.size e; omega
  obtain ⟨r,go,mark⟩ := begin (d:=d) (s:=u) law big rfl rfl rfl
  rcases paint (d:=d) law Iff.rfl mark big (by decide) (by omega) with ⟨t,read,h⟩|⟨v,read,result⟩
  · obtain ⟨v,_,tail,out,route⟩ := journey (d:=d) law Iff.rfl h
    refine ⟨_,_,((dispatch.link go).link read).transfer tail,out,(fun _ => Or.inl ⟨_,?_,route⟩),by intros; contradiction⟩
    rw [header,← List.append_assoc _ (paid ..)]
  refine ⟨_,_,(dispatch.link go).transfer read,result,(fun _ => Or.inr ?_),by intros; contradiction⟩
  rw [header,List.append_assoc _ _ (code reject)]

theorem machine (proof : mismatch.Closed) :
    Implements validator (Slice.function answer) ∧
      ∀ {e t tr}, Legal e → validator.returns e t tr → exactTrace e tr := by
  apply ISA.traced (record:=exactTrace)
  · intro e ok
    obtain ⟨t,tr,ran,num,log⟩ := execute (laneOfUnsat proof) e ok
    exact ⟨t,tr,tr,ran,rfl,returnsAt (by decide +kernel) ran num,log⟩
  exact fun a b => Cursor.From.unique a b

theorem correct : Implements validator (Slice.function answer) := (machine mismatch.unsat).1

end Accelerando.Utf8.Mosaic
