import Accelerando.Results.Utf8.Dual.Opening
import Accelerando.Results.Utf8.Dual.Pair
import Accelerando.Results.Utf8.Certificate

namespace Accelerando.Utf8.Dual
open ISA X86 X86.SysV X86.Vex X86.Packed

set_option maxRecDepth 16384
variable {e : Slice.Entry} {s : Vex.State} {d : Buffer e}

theorem merge {z : Pitch} {suffix : List Op} {pc : Nat}
    (hit : Cursor.Linear linear (Guard.program ++ suffix) pc reset)
    (test : (Guard.program ++ suffix)[pc+3]? = some tail)
    (law : LaneLaw) (h : Flow d s (depth d.n) z)
    (last : s.cpu.carry = some false) (sound : d.Sound) :
    ∃ t, (cursor e Text.constants).From observe (Guard.program ++ suffix) pc s (resume d.ptr d.n) t ∧
      gpr t.cpu 0 = answer (Slice.base e) (Slice.size e) e.data := by
  have big := h.size
  let r := act s reset
  have start : (cursor e Text.constants).Track observe (Guard.program ++ suffix) pc s (code reset ++ code [tail]) 68 r := by
    have move : (cursor e Text.constants).Track observe (Guard.program ++ suffix) pc s
        (code reset) (pc+3) r :=
      (hit.run (straight e Text.constants) ⟨trivial,trivial,trivial,trivial⟩).track
    refine move.link (branchAt (pc:=pc+3) (cc:=.atLeast) (wide:=true)
      (dst:=68) test ?_ ?_)
    · change s.cpu.carry.isSome; rw [last]; rfl
    change (if !(s.cpu.carry.getD false) then 68 else pc+4) = _
    rw [last]; rfl
  have flowing : d.Scanning r (d.n-3584) := by
    refine ⟨h.toFixed.through (by decide +kernel),by omega,by omega,?_,?_,fun _ => rfl,?_⟩
    · change gpr s.cpu 1 = _
      rw [h.right,Buffer.atCut,high,seam,depth]; omega
    · change 3584 = _
      omega
    exact h.checked.trans (reunite big)
  obtain ⟨u,rest,done⟩ := Buffer.cycle law flowing (q:=56) (by omega)
  obtain ⟨t,endAt,result⟩ := Buffer.endPath done sound
  have run := (rest.link endAt).returnAt (by change Text.program[112]? = some Op.ret; decide)
  have more := (run.extend Guard.body).extend suffix
  refine ⟨t,?_,result⟩
  unfold resume ending
  simp only [List.append_assoc] at more ⊢
  exact start.transfer more

theorem dispatch {image : List Op} (e : Slice.Entry)
    (hit : image[base]? = some (.cmpImm 6 32768))
    (branch : image[227]? = some (.branch .below 0 true)) :
    (cursor e Text.constants).Track observe image base (enter e) (code entry)
      (if Slice.size e < 32768 then 0 else 228) (step Text.constants (enter e) (.cmpImm 6 32768)) := by
  let u := step Text.constants (enter e) (.cmpImm 6 32768)
  have test : (cursor e Text.constants).Track observe image base (enter e) (code [.cmpImm 6 32768]) 227 u :=
    Cursor.Track.one (c:=cursor e Text.constants) (i:=.cmpImm 6 32768) (s:=enter e)
      (observe:=Vex.observe) (pc:=base) hit (by simp [cursor]) trivial
  refine test.link (branchAt (pc:=227) (cc:=.below) (dst:=0) (wide:=true)
    branch rfl ?_)
  change (if decide (Slice.size e < 32768) then 0 else 228) = _
  simp

def run (e : Slice.Entry) (t : Vex.State) (tr : List Event) :=
  Trip e base (enter e) tr t

def validator := ISA.decode run leave some

def exactTrace (e : Slice.Entry) (tr : List Event) :=
  32768 ≤ Slice.size e → tr = direct (Slice.base e) (Slice.size e)

/-- The branch to the shared implementation is inside the function.
    No length, alignment, padding or validity precondition is added. -/
theorem execute (law : LaneLaw) (e : Slice.Entry) (ok : Legal e) :
    ∃ t tr, run e t tr ∧ gpr t.cpu 0 = answer (Slice.base e) (Slice.size e) e.data ∧
      exactTrace e tr := by
  let u := step Text.constants (enter e) (.cmpImm 6 32768)
  have cut := dispatch (image:=program) e (by decide +kernel) (by decide +kernel)
  by_cases small : Slice.size e < 32768
  · rw [if_pos small] at cut
    have ready : Guard.Rest e u (Slice.base e) (Slice.size e) :=
      ⟨rfl,rfl,rfl,rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
    obtain ⟨t,tr,ran,result⟩ := ready.handoff law ok
    exact ⟨_,_,cut.transfer (ran.extend body),result,fun large => (Nat.not_le_of_lt small large).elim⟩
  rw [if_neg small] at cut
  let d : Buffer e := ⟨Slice.base e,Slice.size e,e.data,by omega,ok.2.2.1,
    .inl ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
  have big : 32768 ≤ d.n := Nat.le_of_not_lt small
  obtain ⟨v,a,first⟩ := begin law big (s:=u) rfl rfl rfl
  obtain ⟨w,b,done,clear⟩ := cycle law first (k:=depth d.n) (by unfold depth; omega) (by omega)
  obtain ⟨t,ret,valid⟩ := merge (suffix:=body) (pc:=411)
    (by decide +kernel) (by decide +kernel) law done clear Iff.rfl
  exact ⟨_,_,((cut.link a).link b).transfer ret,valid,fun _ => rfl⟩

theorem machine (proof : mismatch.Closed) :
    Implements validator (Slice.function answer) ∧
      ∀ {e t tr}, Legal e → validator.returns e t tr → exactTrace e tr := by
  apply ISA.traced (record:=exactTrace)
  · intro e ok
    obtain ⟨t,tr,ran,num,log⟩ := execute (laneOfUnsat proof) e ok
    exact ⟨t,tr,tr,ran,rfl,returnsAt (by decide +kernel) ran num,log⟩
  exact fun a b => Cursor.From.unique a b

theorem correct : Implements validator (Slice.function answer) := (machine mismatch.unsat).1

end Accelerando.Utf8.Dual
