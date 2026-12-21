import Accelerando.Results.Utf8.Advance

namespace Accelerando.Utf8.Guard
open ISA Scan X86 X86.Vex X86.SysV

set_option maxRecDepth 8192

def block (p : Nat) := checked p ++ code [escape,.sub 6 512,done]

/-- ASCII path with n non-final blocks and one final block. -/
def march (p : Nat) : Nat → List Event
  | 0 => block p ++ code yes
  | n+1 => block p ++ code stride ++ march (p+512) n

def record (p n : Nat) := code entry ++ march p n

variable {e : Slice.Entry} {s : Vex.State} {p n : Nat}

private theorem exit (e : Slice.Entry) (s : Vex.State) :
    ∃ t, Trip e 143 s (code yes) t ∧ gpr t.cpu 0 = 1 := by
  have start : Cursor.Linear linear program 143 [.imm 0 1,.vzu] := by decide +kernel
  have go : Leg e 143 s (code [.imm 0 1,.vzu]) 145 (act s [.imm 0 1,.vzu]) :=
    (start.run (straight e Text.constants) (show Safe e s _ from ⟨trivial,trivial,trivial⟩)).track
  exact ⟨_,go.returnAt (by change program[145]? = some .ret; decide +kernel),rfl⟩

theorem loop (law : LaneLaw) (ok : Legal e) (r : Rest e s p n) (big : 512 ≤ n) :
    ∃ t tr, Trip e 115 s tr t ∧ gpr t.cpu 0 = answer p n e.data ∧
      ∀ j, n = 512*(j+1) → Seven e.data p n → tr = march p j := by
  induction n using Nat.strongRecOn generalizing s p with
  | ind n ih =>
    obtain ⟨u,go,ready,live,mask⟩ := r.reads ok big
    by_cases clean : Seven e.data p 512
    · have test : Leg e 134 u (code [escape]) 135 u :=
        branchAt (pc:=134) (cc:=.above) (dst:=0) (wide:=true) (by decide +kernel) live
          (by rw [mask.mpr clean]; rfl)
      have paid : Leg e 115 s (block p) (if n = 512 then 143 else 137)
          (step Text.constants u (.sub 6 512)) := go.link (test.link (deduct n ready.count big))
      by_cases last : n = 512
      · subst n
        obtain ⟨t,out,value⟩ := exit e (step Text.constants u (.sub 6 512))
        refine ⟨_,_,paid.transfer out,value.trans (seven clean).symm,?_⟩
        intro j eq _
        rw [show j = 0 by omega,march]
      rw [if_neg last] at paid
      obtain ⟨v,move,next⟩ := ready.more ok (by omega)
      have delta : skip n ≤ 512 ∧ 512 ≤ n-skip n ∧ n-skip n < n := by unfold skip; omega
      obtain ⟨t,tr,tail,sound,path⟩ := ih _ delta.2.2 next delta.2.1
      refine ⟨_,_,(paid.link move).transfer tail,?_,?_⟩
      · have someClean : Seven e.data p (skip n) := clean.within (by omega) (by omega)
        have same := strip someClean (n-skip n)
        rw [Nat.add_sub_of_le (by omega)] at same
        exact sound.trans same.symm
      intro j eq plain
      cases j with
      | zero => omega
      | succ j =>
        have large : 1024 ≤ n := by omega
        rw [path j (by unfold skip; omega) (plain.within (by omega) (by omega))]
        rw [march,motion,if_pos large,List.append_nil,skip,Nat.min_eq_left (by omega)]
    have issue : Cond.above.holds u.cpu = true := by
      cases h : Cond.above.holds u.cpu
      · exact (clean (mask.mp h)).elim
      rfl
    have jump : Leg e 134 u (code [escape]) 0 u :=
      branchAt (pc:=134) (cc:=.above) (dst:=0) (wide:=true) (by decide +kernel) live
        (by rw [issue];rfl)
    obtain ⟨t,tr,run,valid⟩ := ready.handoff law ok
    exact ⟨_,_,(go.link jump).transfer run,valid,fun _ _ plain =>
      (clean (plain.within (by omega) (by omega))).elim⟩

end Accelerando.Utf8.Guard
