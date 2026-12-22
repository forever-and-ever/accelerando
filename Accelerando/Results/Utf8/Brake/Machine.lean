import Accelerando.Results.Utf8.Brake.Cut

namespace Accelerando.Utf8.Brake
open X86 X86.Vex X86.Packed X86.SysV ISA Stencil
open Dual (Flow depth surveyed base)

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

structure Stops (v : Stream) (n k : Nat) : Prop where
  within : k ≤ depth n
  passed : ∀ i, i < k → surveyed v n i
  failed : k < depth n → ¬ surveyed v n k

variable {z : Pitch} {s : Vex.State} {e : Slice.Entry} {d : Buffer e} {i k n : Nat} {v : Stream}

theorem Stops.unique {j : Nat} (h : Stops v n k) (f : Stops v n j) : k = j := by
  rcases Nat.lt_trichotomy k j with lt|eq|gt
  · exact (h.failed (Nat.lt_of_lt_of_le lt f.within) (f.passed k lt)).elim
  · exact eq
  exact (f.failed (Nat.lt_of_lt_of_le gt h.within) (h.passed j gt)).elim

theorem passes (ok : Valid (block n v)) (big : 32768 ≤ n) (lt : i < depth n) :
    surveyed v n i := by
  have a := ((boundary v n).mp ok).1
  have bounds := Dual.range big lt
  unfold Dual.high at bounds
  exact ⟨fun j hj => a j (by omega),fun j hj => by
    simpa only [Nat.zero_add] using a (Dual.seam n+j) (by omega)⟩

private theorem abort (h : Flow d s i z) (under : i < depth d.n)
    (bad : ¬ Clear (s.cpu.v 0)) (sound : d.Sound) :
    ∃ t, Trip z e z.pc s (code (check z) ++ code stop) t ∧
      gpr t.cpu 0 = answer (Slice.base e) (Slice.size e) e.data := by
  let u := step Text.constants s (.test 0)
  have a : Path z e z.pc s (code [.test 0]) (z.pc+1) u :=
    Cursor.Track.one (c:=cursor e Text.constants) (i:=.test 0) (s:=s) (pc:=z.pc)
      (observe:=Vex.observe) (by cases z <;> decide +kernel) (by simp [cursor]) trivial
  have c : Path z e z.pc s (code (check z)) (z.pc+2) u := by
    refine a.link (branchAt (pc:=(z.pc+1)) (cc:=.equal) (dst:=(z.pc+4)) (wide:=false)
      (by cases z <;> decide +kernel) rfl ?_)
    change (if decide (Clear (s.cpu.v 0)) then (z.pc+4) else (z.pc+2)) = (z.pc+2)
    simp [bad]
  have wipe : Path z e (z.pc+2) u (code [.vzu]) (z.pc+3) (step Text.constants u .vzu) :=
    Cursor.Track.one (c:=cursor e Text.constants) (i:=.vzu) (s:=u) (pc:=(z.pc+2))
      (observe:=Vex.observe) (by cases z <;> decide +kernel) (by simp [cursor]) trivial
  refine ⟨_,c.transfer (wipe.returnAt (by change (program z)[(z.pc+3)]? = some Op.ret; cases z <;> decide +kernel)),?_⟩
  have no : ¬ Valid (block d.n d.bytes) := fun yes => bad (h.checked.mpr (passes yes h.size under))
  rw [answer,if_neg (mt sound.mpr no)]
  exact h.zero

private theorem runFrom (law : LaneLaw) (sound : d.Sound)
    (h : Flow d s i z) (under : i < depth d.n) (total : i+k = depth d.n)
    (past : ∀ j, j < i → surveyed d.bytes d.n j) :
    ∃ t m, Trip z e z.pc s (turns z d.ptr d.n i m ++ finish z d.ptr d.n (i+m)) t ∧
      gpr t.cpu 0 = answer (Slice.base e) (Slice.size e) e.data ∧ Stops d.bytes d.n (i+m) := by
  induction k generalizing s i with
  | zero => omega
  | succ k ih =>
    by_cases clean : Clear (s.cpu.v 0)
    · obtain ⟨t,go,state,flag⟩ := turn law h under clean
      have known (j) (lt : j < i+1) : surveyed d.bytes d.n j := by
        by_cases eq : j = i
        · exact eq.symm ▸ h.checked.mp clean
        exact past j (by omega)
      by_cases more : i+1 < depth d.n
      · rw [if_pos more] at go
        obtain ⟨u,m,rest,result,halt⟩ := ih state more (by omega) known
        refine ⟨_,m+1,?_,result,by rw [show i+(m+1)=i+1+m by omega]; exact halt⟩
        rw [turns,List.append_assoc,show i+(m+1)=i+1+m by omega]
        exact go.transfer rest
      have last : i+1 = depth d.n := by omega
      rw [if_neg more] at go
      rw [last] at state
      obtain ⟨u,resume,result⟩ := Dual.merge (suffix:=body z) (pc:=(z.pc+75))
        (by cases z <;> decide +kernel) (by cases z <;> decide +kernel) law state flag sound
      refine ⟨_,1,?_,result,Nat.le_of_eq last,known,fun f => (more f).elim⟩
      rw [turns,turns,List.append_nil,finish,if_neg more]
      exact go.transfer resume
    obtain ⟨t,endAt,result⟩ := abort h under clean sound
    refine ⟨_,0,?_,result,Nat.le_of_lt under,past,fun _ => mt h.checked.mpr clean⟩
    rw [turns,List.nil_append,finish,Nat.add_zero,if_pos under]
    exact endAt

def run (z : Pitch) (e : Slice.Entry) (t : Vex.State) (tr : List Event) :=
  Trip z e base (enter e) tr t

def validator (z : Pitch) := ISA.decode (run z) leave some

def exactTrace (z : Pitch) (e : Slice.Entry) (tr : List Event) :=
  32768 ≤ Slice.size e → ∃ k, Stops (fun i => e.data (Slice.base e+i)) (Slice.size e) k ∧
    tr = route z (Slice.base e) (Slice.size e) k

theorem execute (z : Pitch) (law : LaneLaw) (e : Slice.Entry) (ok : Legal e) :
    ∃ t tr, run z e t tr ∧ gpr t.cpu 0 = answer (Slice.base e) (Slice.size e) e.data ∧
      exactTrace z e tr := by
  let u := step Text.constants (enter e) (.cmpImm 6 32768)
  have dispatch := Dual.dispatch (image:=program z) e (by cases z <;> decide +kernel) (by cases z <;> decide +kernel)
  by_cases small : Slice.size e < 32768
  · rw [if_pos small] at dispatch
    have ready : Guard.Rest e u (Slice.base e) (Slice.size e) :=
      ⟨rfl,rfl,rfl,rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
    obtain ⟨t,tr,ran,result⟩ := ready.handoff law ok
    exact ⟨_,_,dispatch.transfer (ran.extend (body z)),result,fun large => (Nat.not_le_of_lt small large).elim⟩
  rw [if_neg small] at dispatch
  let d : Buffer e := ⟨Slice.base e,Slice.size e,e.data,by omega,ok.2.2.1,
    .inl ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
  have big : 32768 ≤ d.n := Nat.le_of_not_lt small
  have site : Dual.Opening (program z) z := by cases z <;> constructor <;> decide +kernel
  obtain ⟨v,openAt,h⟩ := Dual.mount site law big (s:=u) rfl rfl rfl
  obtain ⟨t,k,rest,result,stop⟩ := runFrom (d:=d) law Iff.rfl h (k:=depth d.n)
    (by unfold depth; omega) (by omega) (by intro j lt; omega)
  exact ⟨_,_,(dispatch.link openAt).transfer rest,result,
    fun _ => ⟨k,by rw [Nat.zero_add] at stop; exact stop,by rw [Nat.zero_add,route,List.append_assoc _ (turns ..)]⟩⟩

theorem machine (z : Pitch) (proof : mismatch.Closed) :
    Implements (validator z) (Slice.function answer) ∧
      ∀ {e t tr}, Legal e → (validator z).returns e t tr → exactTrace z e tr := by
  apply ISA.traced (record:=exactTrace z)
  · intro e ok
    obtain ⟨t,tr,ran,num,log⟩ := execute z (laneOfUnsat proof) e ok
    exact ⟨t,tr,tr,ran,rfl,returnsAt (by cases z <;> decide +kernel) ran num,log⟩
  exact fun a b => Cursor.From.unique a b

theorem correct (z : Pitch) : Implements (validator z) (Slice.function answer) := (machine z mismatch.unsat).1

end Accelerando.Utf8.Brake
