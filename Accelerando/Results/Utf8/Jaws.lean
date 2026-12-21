import Accelerando.Results.Utf8.Piece

namespace Accelerando.Utf8.Guard
open ISA X86 X86.Vex X86.SysV Scan Stencil

set_option maxRecDepth 8192

def Result (e : Slice.Entry) (pc : Nat) (s : Vex.State) (p n : Nat) :=
  ∃ t tr, Trip e pc s tr t ∧ gpr t.cpu 0 = answer p n e.data

variable {e : Slice.Entry} {s u : Vex.State} {p n l r pc j : Nat} {tr : List Event}

theorem Result.prepend (leg : Leg e pc s tr j u) (tail : Result e j u p n) :
    Result e pc s p n := by
  obtain ⟨t,_,run,valid⟩ := tail
  exact ⟨_,_,leg.transfer run,valid⟩

theorem accept (s : Vex.State) (clean : Seven e.data p n) : Result e 143 s p n := by
  obtain ⟨t,done,one⟩ := exit e s
  exact ⟨_,_,done,one.trans (seven clean).symm⟩

private theorem compare {k : Nat} {cc : Cond}
    (rest : Rest e s p n)
    (found : Cursor.Linear linear program pc [.cmpImm 6 k])
    (jump : program[pc+1]? = some (.branch cc 0 true))
    (dest : (if cc.holds (Vex.test s.cpu n k) then 0 else pc+2) = j) :
    ∃ u tr, Leg e pc s tr j u ∧ Rest e u p n := by
  have head := straightAt found (show Safe e s _ from ⟨trivial,trivial⟩)
  refine ⟨_,_,head.link (branchAt jump rfl ?_),rest.ptr,rest.count,rest.stack,
    rest.pred,rest.same,rest.inside⟩
  change (if cc.holds (Vex.test s.cpu (gpr s.cpu 6) k) then 0 else pc+2) = _
  rw [rest.count,dest]

theorem Rest.check (law : LaneLaw) (ok : Legal e) (rest : Rest e s p n) :
    Result e 166 s p n := by
  obtain ⟨u,_,head,first⟩ := compare (pc:=166) (k:=128) (cc:=.atLeast)
    (j:=if 128 ≤ n then 0 else 168) rest (by decide +kernel) (by decide +kernel)
    (by simp [Cond.holds,Vex.test])
  apply Result.prepend head
  split
  · exact first.handoff law ok
  obtain ⟨v,_,next,second⟩ := compare (pc:=168) (k:=35) (cc:=.below)
    (j:=if n < 35 then 0 else 170) first (by decide +kernel) (by decide +kernel)
    (by simp [Cond.holds,Vex.test])
  apply Result.prepend next
  split
  · exact second.handoff law ok
  exact second.narrow law ok (by omega)

structure Jaws (e : Slice.Entry) (s : Vex.State) (p n l r : Nat) : Prop extends Rest e s p n where
  lo : gpr s.cpu 2 = l
  hi : gpr s.cpu 1 = r
  first : p+32 ≤ l
  last : r+32 ≤ p+n
  covered : Scan.NoSign 32 (s.cpu.v 0) → Rim (fun i => (e.data i).toNat < 128) p (p+n) l r

theorem Jaws.full (h : Jaws e s p n l r) (met : r ≤ l)
    (mask : Scan.NoSign 32 (s.cpu.v 0)) : Seven e.data p n := by
  simpa only [Nat.add_sub_cancel_left,Band,Seven] using (h.covered mask).close met

private theorem bits {m : X86.Memory} {a : Nat} (ok : Scan.NoSign 32 (Block.read32 m a)) :
    Band (fun i => (m i).toNat < 128) a 32 := by
  intro i hi
  simpa only [Block.read32,Block.readBytes,if_pos hi] using ok i hi

theorem Jaws.next (ok : Legal e) (h : Jaws e s p n l r) (room : l < r) :
    ∃ u tr, Leg e 157 s tr (if l+32 < r-32 then 157 else 163) u ∧ Jaws e u p n (l+32) (r-32) := by
  obtain ⟨start,stop⟩ := h.inside
  have := h.first
  have := h.last
  have := ok.2.2.1
  have go : Safe e s pair := by
    refine ⟨⟨⟨Nat.zero_le _,?_⟩,Or.inl ?_⟩,⟨⟨?_,?_⟩,Or.inl ?_⟩,trivial,trivial,trivial,trivial⟩
    · change gpr s.cpu 2 < _
      rw [h.lo]; omega
    · change Input e (gpr s.cpu 2) 32
      rw [h.lo]; unfold Input; omega
    · change 32 ≤ gpr s.cpu 1
      rw [h.hi]; omega
    · change gpr s.cpu 1 - 32 < _
      rw [h.hi]; omega
    change Input e (gpr s.cpu 1 - 32) 32
    rw [h.hi]; unfold Input; omega
  let t := act s pair
  have left : gpr t.cpu 2 = l+32 := plus h.lo (by omega)
  have right : gpr t.cpu 1 = r-32 := minus h.hi (by omega)
  have head : Leg e 157 s _ 162 t := straightAt (pc:=157) (by decide +kernel) go
  have jump : Leg e 162 t (code [.branch .below 157]) (if l+32 < r-32 then 157 else 163) t := by
    refine branchAt (pc:=162) (cc:=.below) (dst:=157) (wide:=false) (by decide +kernel) rfl ?_
    change (if decide (gpr t.cpu 2 < gpr t.cpu 1) then 157 else 163) = _
    simp [left,right]
  refine ⟨_,_,head.link jump,⟨h.ptr,h.count,h.stack,h.pred,h.same,h.inside⟩,
    left,right,by omega,by omega,?_⟩
  change Scan.NoSign 32 (fun i => s.cpu.v 0 i ||| Block.read32 s.mem (gpr s.cpu 2) i |||
    Block.read32 s.mem (gpr s.cpu 1 - 32) i) → _
  rw [Scan.merge,Scan.merge,h.lo,h.hi,h.same]
  exact fun ⟨⟨old,a⟩,b⟩ => (h.covered old).advance (bits a) (bits b)

private theorem close (law : LaneLaw) (ok : Legal e)
    (h : Jaws e s p n l r) (met : r ≤ l) : Result e 163 s p n := by
  let ops : List Op := [.signs 0 0,.cmpImm 0 0]
  let t := act s ops
  have go : Leg e 163 s _ 165 t := straightAt (pc:=163) (ops:=ops) (by decide +kernel)
    (show Safe e s _ from ⟨trivial,trivial,trivial⟩)
  have test : Leg e 165 t (code [.branch .equal 143])
      (if Cond.equal.holds t.cpu then 143 else 166) t :=
    branchAt (pc:=165) (cc:=.equal) (dst:=143) (wide:=false) (by decide +kernel) rfl rfl
  apply Result.prepend (go.link test)
  split
  · next mask =>
    apply accept
    apply h.full met
    exact (Block.signs_zero (s.cpu.v 0)).mp (of_decide_eq_true mask)
  have rest : Rest e t p n := ⟨h.ptr,h.count,h.stack,h.pred,h.same,h.inside⟩
  exact rest.check law ok

theorem Jaws.scan {s : Vex.State} {l r : Nat} (law : LaneLaw) (ok : Legal e)
    (h : Jaws e s p n l r) (gap : l < r) : Result e 157 s p n := by
  obtain ⟨u,_,go,pair⟩ := h.next ok gap
  apply Result.prepend go
  split
  · exact pair.scan law ok (by omega)
  exact close law ok pair (by omega)
termination_by r-l

private theorem initial (ok : Legal e) (rest : Rest e s p n) (big : 32 ≤ n) :
    ∃ t tr, Leg e 148 s tr 154 t ∧ Jaws e t p n (p+32) (p+n-32) ∧ t.cpu.carry.isSome ∧
      (Cond.above.holds t.cpu = false → Scan.NoSign 32 (t.cpu.v 0)) := by
  obtain ⟨start,stop⟩ := rest.inside
  have := ok.2.2.1
  let a := (step Text.constants s (.lea 1 ⟨7,-32,some 6⟩)).cpu
  have right : gpr a 1 = p+n-32 := by
    change (BitVec.ofNat 64 (gpr s.cpu 7 + gpr s.cpu 6 + 0 - 32)).toNat = _
    rw [rest.ptr,rest.count,exactWord (by omega),Nat.add_zero]
  have go : Safe e s ends := by
    refine ⟨?_,⟨⟨Nat.zero_le _,?_⟩,Or.inl ?_⟩,⟨⟨Nat.zero_le _,?_⟩,Or.inl ?_⟩,
      ⟨Nat.zero_le _,?_⟩,trivial,trivial,trivial⟩
    · change 32 ≤ gpr s.cpu 7 + gpr s.cpu 6 + 0 ∧ gpr s.cpu 7 + gpr s.cpu 6 + 0 - 32 < 2^64
      rw [rest.ptr,rest.count]; omega
    · change gpr s.cpu 7 < _
      rw [rest.ptr]; omega
    · change Input e (gpr s.cpu 7) 32
      rw [rest.ptr]; unfold Input; omega
    · change gpr a 1 < _
      omega
    · change Input e (gpr a 1) 32
      unfold Input; omega
    change gpr s.cpu 7 + 32 < _
    rw [rest.ptr]; omega
  let t := act s ends
  have left : gpr t.cpu 2 = p+32 := by
    change (BitVec.ofNat 64 (gpr s.cpu 7 + 32)).toNat = _
    rw [rest.ptr,exactWord (by omega)]
  refine ⟨t,_,straightAt (pc:=148) (by decide +kernel) go,
    ⟨⟨rest.ptr,rest.count,rest.stack,rest.pred,rest.same,rest.inside⟩,left,right,
      Nat.le_refl _,by omega,?_⟩,rfl,?_⟩
  · change Scan.NoSign 32 (fun i => Block.read32 s.mem (gpr s.cpu 7) i |||
      Block.read32 s.mem (gpr a 1) i) → _
    rw [Scan.merge,rest.ptr,right,rest.same]
    have zero : Rim (fun i => (e.data i).toNat < 128) p (p+n) p (p+n) :=
      fun _ _ _ _ => by omega
    exact fun ⟨x,y⟩ => zero.advance (bits x) (bits y)
  rw [← Block.signs_zero]
  let z := ((Block.signs (t.cpu.v 0)).setWidth 64).toNat
  change (!decide (z < 0) && !decide (z = 0)) = false → z = 0
  simp

private theorem search (law : LaneLaw) (ok : Legal e) (rest : Rest e s p n) (big : 32 ≤ n) :
    Result e 148 s p n := by
  obtain ⟨t,_,go,h,live,mask⟩ := initial ok rest big
  have splitAt : Leg e 154 t (code [.branch .above 166])
      (if Cond.above.holds t.cpu then 166 else 155) t :=
    branchAt (pc:=154) (cc:=.above) (dst:=166) (wide:=false) (by decide +kernel) live rfl
  apply Result.prepend (go.link splitAt)
  split
  · exact h.toRest.check law ok
  next clean =>
    let u := step Text.constants t (.cmp 2 1)
    have cmp : Leg e 155 t _ 156 u := straightAt (pc:=155) (ops:=[.cmp 2 1])
      (by decide +kernel) (show Safe e t _ from ⟨trivial,trivial⟩)
    have jmp : Leg e 156 u (code [.branch .atLeast 143])
        (if p+32 < p+n-32 then 157 else 143) u := by
      refine branchAt (pc:=156) (cc:=.atLeast) (dst:=143) (wide:=false)
        (by decide +kernel) rfl ?_
      change (if !decide (gpr t.cpu 2 < gpr t.cpu 1) then 143 else 157) = _
      rw [h.lo,h.hi]
      by_cases lt : p+32 < p+n-32 <;> simp [lt]
    apply Result.prepend (cmp.link jmp)
    split
    · have next : Jaws e u p n (p+32) (p+n-32) :=
        ⟨⟨h.ptr,h.count,h.stack,h.pred,h.same,h.inside⟩,h.lo,h.hi,h.first,h.last,h.covered⟩
      exact next.scan law ok (by omega)
    exact accept _ (h.full (by omega) (mask (Bool.eq_false_iff.mpr clean)))

theorem Rest.small (law : LaneLaw) (ok : Legal e) (rest : Rest e s p n) :
    Result e 146 s p n := by
  obtain ⟨u,_,go,next⟩ := compare (pc:=146) (k:=32) (cc:=.below)
    (j:=if n < 32 then 0 else 148) rest (by decide +kernel) (by decide +kernel)
    (by simp [Cond.holds,Vex.test])
  apply Result.prepend go
  split
  · exact next.handoff law ok
  exact search law ok next (by omega)

end Accelerando.Utf8.Guard
