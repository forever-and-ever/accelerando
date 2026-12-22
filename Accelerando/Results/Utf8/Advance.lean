import Accelerando.Results.Utf8.Vanguard

namespace Accelerando.Utf8.Guard
open ISA Scan X86 X86.Vex X86.SysV

set_option maxRecDepth 8192
variable {e : Slice.Entry} {s : Vex.State} {p n : Nat}

/-- Consume one window and jump, retaining the old pointer. -/
theorem deduct (n : Nat) (count : gpr s.cpu 6 = n) (big : 512 ≤ n) :
    Leg e 135 s (code [.sub 6 512,done]) (if n = 512 then 143 else 137)
      (step Text.constants s (.sub 6 512)) := by
  let u := step Text.constants s (.sub 6 512)
  have start : Leg e 135 s (code [.sub 6 512]) 136 u :=
    Cursor.Track.one (c:=cursor e Text.constants) (i:=.sub 6 512) (s:=s) (observe:=Vex.observe)
      (pc:=135) (by decide +kernel) (by simp [cursor]) trivial
  refine start.link (branchAt (pc:=136) (cc:=.equal) (dst:=143) (wide:=false)
    (by decide +kernel) rfl ?_)
  change (if (s.cpu.g 6 - BitVec.ofNat 64 512 == 0) then 143 else 137) = _
  simp only [beq_iff_eq,BitVec.toNat_eq,minus count big,show (0 : Word).toNat = 0 by rfl]
  split <;> split <;> omega

private def bumped (s : Vex.State) := act s [.add 7 512,.cmpImm 6 512]

private theorem ahead (m : Nat) (count : gpr s.cpu 6 = m) :
    Leg e 137 s (code stride) (if 512 ≤ m then 115 else 140) (bumped s) := by
  have block : Cursor.Linear linear program 137 [.add 7 512,.cmpImm 6 512] := by decide +kernel
  have start : Leg e 137 s (code [.add 7 512,.cmpImm 6 512]) 139 (bumped s) :=
    (block.run (straight e Text.constants) (show Safe e s _ from
      ⟨trivial,trivial,trivial⟩)).track
  refine start.link (branchAt (pc:=139) (cc:=.atLeast) (dst:=115) (wide:=true)
    (by decide +kernel) rfl ?_)
  change (if !decide (gpr s.cpu 6 < 512) then 115 else 140) = _
  simp [count]

private def back (s : Vex.State) := act s [.lea 7 ⟨7,-512,some 6⟩,.imm 6 512]

private theorem slide (head : gpr s.cpu 7 = p) (count : gpr s.cpu 6 = n)
    (carry : s.cpu.carry = some true)
    (fit : p+n < 2^64) (enough : 512 ≤ p) :
    Leg e 140 s (code clamp) 115 (back s) ∧ gpr (back s).cpu 7 = p+n-512 := by
  have pos : Addr.Live ⟨7,-512,some 6⟩ s.cpu := by
    change 512 ≤ gpr s.cpu 7 + gpr s.cpu 6 + 0 ∧
      gpr s.cpu 7 + gpr s.cpu 6 + 0 - 512 < 2^64
    omega
  have block : Cursor.Linear linear program 140 [.lea 7 ⟨7,-512,some 6⟩,.imm 6 512] :=
    by decide +kernel
  have start : Leg e 140 s (code [.lea 7 ⟨7,-512,some 6⟩,.imm 6 512]) 142 (back s) :=
    (block.run (straight e Text.constants) (show Safe e s _ from ⟨pos,trivial,trivial⟩)).track
  constructor
  · refine start.link (branchAt (pc:=142) (cc:=.below) (dst:=115) (wide:=true)
      (by decide +kernel) ?_ ?_)
    · change s.cpu.carry.isSome
      rw [carry]; rfl
    change (if s.cpu.carry.getD false then 115 else 143) = _
    rw [carry]; rfl
  change (BitVec.ofNat 64 (gpr s.cpu 7 + gpr s.cpu 6 + 0 - 512)).toNat = _
  rw [head,count,exactWord (by omega),Nat.add_zero]

def skip (n : Nat) := min 512 (n-512)
def motion (n : Nat) := code stride ++ if 1024 ≤ n then [] else code clamp

theorem Rest.more (ok : Legal e) (r : Rest e s p n) (more : 512 < n) :
    ∃ t, Leg e 137 (step Text.constants s (.sub 6 512)) (motion n) 115 t ∧
      Rest e t (p+skip n) (n-skip n) := by
  let u := step Text.constants s (.sub 6 512)
  have sub : gpr u.cpu 6 = n-512 := minus r.count (by omega)
  have go := ahead (e:=e) (n-512) sub
  have space := ok.2.2.1
  obtain ⟨lo,hi⟩ := r.inside
  have next : gpr (bumped u).cpu 7 = p+512 := plus r.ptr (by omega)
  unfold motion skip
  split
  · rw [if_pos (by omega)] at go
    rw [List.append_nil,Nat.min_eq_left (by omega)]
    exact ⟨_,go,next,sub,r.stack,r.pred,r.same,by unfold Input; omega⟩
  rw [if_neg (by omega)] at go
  have flag : (bumped u).cpu.carry = some true := by
    change some (decide (gpr u.cpu 6 < 512)) = _
    rw [sub,decide_eq_true (by omega)]
  obtain ⟨move,endAt⟩ := slide (e:=e) next sub flag (by omega) (by omega)
  rw [Nat.min_eq_right (by omega),show n-(n-512) = 512 by omega]
  exact ⟨_,go.link move,by rw [endAt];omega,rfl,r.stack,r.pred,r.same,by unfold Input; omega⟩

end Accelerando.Utf8.Guard
