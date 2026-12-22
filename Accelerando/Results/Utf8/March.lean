import Accelerando.Results.Utf8.Advance
import Accelerando.ISA.Enclave

namespace Accelerando.Utf8.Guard
open ISA Scan X86 X86.Vex X86.SysV

set_option maxRecDepth 8192

def blockTo (d p : Nat) := checked p ++ code [.branch .above d true,.sub 6 512,done]

/-- ASCII path with n non-final blocks and one final block. -/
def marchTo (d p : Nat) : Nat → List Event
  | 0 => blockTo d p ++ code yes
  | n+1 => blockTo d p ++ code stride ++ marchTo d (p+512) n

abbrev block := blockTo 0
abbrev march := marchTo 0

def record (p n : Nat) := code entry ++ march p n

variable {e : Slice.Entry} {s : Vex.State} {p n : Nat}

theorem exit (e : Slice.Entry) (s : Vex.State) :
    ∃ t, Trip e 143 s (code yes) t ∧ gpr t.cpu 0 = 1 := by
  have start : Cursor.Linear linear program 143 [.imm 0 1,.vzu] := by decide +kernel
  have go : Leg e 143 s (code [.imm 0 1,.vzu]) 145 (act s [.imm 0 1,.vzu]) :=
    (start.run (straight e Text.constants) (show Safe e s _ from ⟨trivial,trivial,trivial⟩)).track
  exact ⟨_,go.returnAt (by change program[145]? = some .ret; decide +kernel),rfl⟩

/-- The scanner hands a complete remaining slice to its continuation.
    The short-input handler and the accepting return are unchanged. -/
structure Entry (e : Slice.Entry) (image : List Op) (dst : Nat) : Prop where
  target : image[134]? = some (.branch .above dst true)
  same : ∀ (pc : Nat) i, i ≠ escape → program[pc]? = some i → image[pc]? = some i
  suffix : ∀ {pc s tr t}, 143 ≤ pc → Trip e pc s tr t →
    (cursor e Text.constants).From observe image pc s tr t
  send : ∀ {s p n}, Rest e s p n →
    ∃ t tr, (cursor e Text.constants).From observe image dst s tr t ∧ gpr t.cpu 0 = answer p n e.data

variable {image : List Op} {dst : Nat}

theorem Entry.copy {pc j : Nat} {tr : List Event} {t : Vex.State} (link : Entry e image dst)
    (go : Leg e pc s tr j t) (away : escape ∉ tr.map Event.op) :
    (cursor e Text.constants).Track observe image pc s tr j t := by
  apply go.unaffected
  intro k u i mem
  apply link.same
  intro eq
  subst i
  exact away (List.mem_map.mpr ⟨_,mem,rfl⟩)

/-- Trace the handoff over arbitrary slices, including a clamped
    final window. Specialized prices may inspect the callee's log. -/
inductive March (e : Slice.Entry) (image : List Op) (dst : Nat) : Nat → Nat → List Event → Prop
  | done {p : Nat} : March e image dst p 512 (blockTo dst p ++ code yes)
  | onward {p n : Nat} {tr : List Event} : 512 < n → March e image dst (p+skip n) (n-skip n) tr →
      March e image dst p n ((blockTo dst p ++ motion n) ++ tr)
  | land {p n : Nat} {s t : Vex.State} {tr : List Event} : 512 ≤ n → ¬ Seven e.data p 512 → Rest e s p n →
      (cursor e Text.constants).From observe image dst s tr t →
      March e image dst p n ((checked p ++ code [.branch .above dst true]) ++ tr)

theorem March.plain {tr : List Event} (h : March e image dst p n tr)
    (j : Nat) (eq : n = 512*(j+1)) (white : Seven e.data p n) : tr = marchTo dst p j := by
  induction h generalizing j with
  | done => rw [show j = 0 by omega,marchTo]
  | @onward p n tr more _ ih =>
    cases j with
    | zero => omega
    | succ j =>
      have large : 1024 ≤ n := by omega
      rw [ih j (by unfold skip; omega) (white.within (by unfold skip; omega) (by unfold skip; omega))]
      rw [marchTo,motion,if_pos large,List.append_nil,skip,Nat.min_eq_left (by omega)]
  | land _ dark _ _ => exact (dark (white.within (by omega) (by omega))).elim

theorem loop (link : Entry e image dst) (ok : Legal e) (r : Rest e s p n) (big : 512 ≤ n) :
    ∃ t tr, (cursor e Text.constants).From observe image 115 s tr t ∧ gpr t.cpu 0 = answer p n e.data ∧
      March e image dst p n tr := by
  induction n using Nat.strongRecOn generalizing s p with
  | ind n ih =>
    obtain ⟨u,read,ready,live,mask⟩ := r.reads ok big
    have go := link.copy read (by
      change escape ∉ scan
      decide +kernel)
    by_cases clean : Seven e.data p 512
    · have test : (cursor e Text.constants).Track observe image 134 u
          (code [.branch .above dst true]) 135 u :=
        branchAt (pc:=134) (cc:=.above) (dst:=dst) (wide:=true) link.target live
          (by rw [mask.mpr clean]; rfl)
      have paid : (cursor e Text.constants).Track observe image 115 s (blockTo dst p) (if n = 512 then 143 else 137)
          (step Text.constants u (.sub 6 512)) := go.link (test.link
            (link.copy (deduct n ready.count big) (by decide +kernel)))
      by_cases last : n = 512
      · subst n
        obtain ⟨t,out,value⟩ := exit e (step Text.constants u (.sub 6 512))
        exact ⟨_,_,paid.transfer (link.suffix (by decide) out),value.trans (seven clean).symm,.done⟩
      rw [if_neg last] at paid
      obtain ⟨v,stepOn,next⟩ := ready.more ok (by omega)
      have move := link.copy stepOn (by unfold motion; split <;> decide +kernel)
      have delta : skip n ≤ 512 ∧ 512 ≤ n-skip n ∧ n-skip n < n := by unfold skip; omega
      obtain ⟨t,tr,tail,sound,path⟩ := ih _ delta.2.2 next delta.2.1
      refine ⟨_,_,(paid.link move).transfer tail,?_,?_⟩
      · have someClean : Seven e.data p (skip n) := clean.within (by omega) (by omega)
        have same := strip someClean (n-skip n)
        rw [Nat.add_sub_of_le (by omega)] at same
        exact sound.trans same.symm
      exact .onward (by omega) path
    have issue : Cond.above.holds u.cpu = true := by
      cases h : Cond.above.holds u.cpu
      · exact (clean (mask.mp h)).elim
      rfl
    have jump : (cursor e Text.constants).Track observe image 134 u (code [.branch .above dst true]) dst u :=
      branchAt (pc:=134) (cc:=.above) (dst:=dst) (wide:=true) link.target live
        (by rw [issue];rfl)
    obtain ⟨t,tr,run,valid⟩ := link.send ready
    exact ⟨_,_,(go.link jump).transfer run,valid,.land big clean ready run⟩

end Accelerando.Utf8.Guard
