import Accelerando.Results.Utf8.March

namespace Accelerando.Utf8.Guard
open ISA X86 X86.Vex X86.SysV X86.Packed Stencil

set_option maxRecDepth 8192
variable {e : Slice.Entry} {s : Vex.State} {d : Buffer e 35}
    {k p n : Nat} {m : Memory}

theorem straightAt {pc : Nat} {ops : List Op}
    (found : Cursor.Linear linear program pc ops) (ok : Safe e s ops) :
    Leg e pc s (trace s ops) (pc+ops.length) (act s ops) :=
  (found.run (straight e Text.constants) ok).track

/-- The most recent vector ends at offset k. -/
structure Swept (d : Buffer e 35) (s : Vex.State) (k : Nat) : Prop extends d.Fixed s 32 where
  min : 32 ≤ k
  max : k ≤ d.n
  atEnd : gpr s.cpu 7 + 32 = d.ptr+k
  tests : Clear (s.cpu.v 0) ↔ Seen d.bytes k

private theorem begin (law : LaneLaw) (same : s.mem = d.mem) (origin : gpr s.cpu 7 = d.ptr)
    (len : gpr s.cpu 6 = d.n) :
    ∃ t tr, Leg e 170 s tr 200 t ∧ Swept d t 32 := by
  have := d.long
  have := d.fits
  have allowed : Safe e s init := by
    refine ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,?_,trivial⟩
    change 32 ≤ gpr s.cpu 7 + gpr s.cpu 6 + 0 ∧
      gpr s.cpu 7 + gpr s.cpu 6 + 0 - 32 < 2^64
    omega
  let u := act s init
  have run : Leg e 170 s _ 180 u := straightAt (pc:=170) (by decide +kernel) allowed
  have ready : d.Ready u := by
    refine ⟨same,origin,len,rfl,?_⟩
    funext i
    exact BitVec.xor_self
  have fixed : d.Fixed u 32 := by
    refine ⟨same,rfl,?_,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
    change (BitVec.ofNat 64 (gpr s.cpu 7 + gpr s.cpu 6 + 0 - 32)).toNat = _
    rw [origin,len,exactWord (by omega),Nat.add_zero]
  have next := straightAt (pc:=180) (by decide +kernel) (Buffer.frontSafe ready (by omega))
  have clean : Clear (u.cpu.v 0) := by rw [ready.clean]; exact fun _ _ => rfl
  refine ⟨_,_,run.link next,fixed.through (by decide +kernel),Nat.le_refl _,by omega,?_,?_⟩
  · have saved : Frozen [7] [] Text.front := by decide +kernel
    exact congrArg (·+32) ((saved.g (by decide : 7 ∈ [7])).trans ready.origin)
  rw [frontEq,clear,and_iff_right clean,ready.eval law fixed.tables]
  rfl

private theorem result (h : Swept d s d.n)
    (sound : Valid (Stencil.block d.n d.bytes) ↔ Valid (Stencil.block n (fun i => m (p+i)))) :
    ∃ t tr, Trip e 219 s tr t ∧ gpr t.cpu 0 = answer p n m := by
  have pos := h.atEnd
  have := d.long
  have safe : Read e s.cpu {base := 7} 32 :=
    d.read (addr:=gpr s.cpu 7) (Nat.zero_le _) rfl (by omega) (by omega)
  have go := straightAt (pc:=219) (ops:=conclude) (by decide +kernel)
    (show Safe e s _ from ⟨safe,trivial,trivial,trivial,trivial,trivial,trivial⟩)
  refine ⟨_,_,go.returnAt (by change program[225]? = some .ret; decide +kernel),
    Buffer.verdict (v:=d) {base := 7} (by omega) h.same h.zero ?_ h.tests sound⟩
  change gpr s.cpu 7 = _
  omega

private theorem clampAt (h : Swept d s k) :
    let u := act s move
    gpr u.cpu 7 = d.ptr+min k (d.n-32) ∧
      u.cpu.carry = some (decide (k+32 < d.n)) := by
  have := d.long
  have := d.fits
  have := h.max
  have pos := h.atEnd
  let u := step Text.constants s (.add 7 32)
  have left : gpr u.cpu 7 = d.ptr+k := (plus (b:=32) rfl (by change gpr s.cpu 7+32 < _; omega)).trans pos
  have right : gpr u.cpu 8 = d.ptr+d.n-32 := h.stop
  constructor
  · change (if Cond.above.holds (Vex.test u.cpu (gpr u.cpu 7) (gpr u.cpu 8))
        then u.cpu.g 8 else u.cpu.g 7).toNat = _
    have cc := meets (s:=u.cpu) 7 left (gpr u.cpu 8)
    split
    · next yes =>
      have := cc.mp yes
      change gpr u.cpu 8 = _
      omega
    next no =>
    have := mt cc.mpr no
    change gpr u.cpu 7 = _
    omega
  change some (decide (gpr u.cpu 7 < gpr u.cpu 8)) = _
  simp only [left,right,Option.some.injEq,decide_eq_decide]
  omega

private theorem preserved (s : Vex.State) :
    (act s piece).cpu.carry = s.cpu.carry ∧ gpr (act s piece).cpu 7 = gpr s.cpu 7 ∧
    (act s piece).cpu.v 0 = union (s.cpu.v 0) (signalAt s 0) := by
  refine ⟨?_,?_,rfl⟩ <;>
    simp [act,piece,Text.window,Text.lastNibble,Text.pack,step,registers,Block.vector,gpr]

private theorem turn (law : LaneLaw) (h : Swept d s k) (lt : k < d.n) :
    ∃ t tr, Leg e 200 s tr (if k+32 < d.n then 200 else 219) t ∧
      Swept d t (min (k+32) d.n) := by
  have := d.long
  have := h.min
  let a := min k (d.n-32)
  have lo : 3 ≤ a := by omega
  have hi : a+32 ≤ d.n := by omega
  obtain ⟨loc,flag⟩ := clampAt h
  let u := act s move
  have go : Leg e 200 s _ 203 u :=
    straightAt (pc:=200) (ops:=move) (by decide +kernel)
      (show Safe e s _ from ⟨trivial,trivial,rfl,trivial⟩)
  have f : d.Fixed u 32 := h.toFixed.through (by decide +kernel)
  have row := d.loadAt u f.same loc a 0 (by omega) lo hi
  have permitted : Safe e u piece := by
    apply (row.safeWindow.append (by exact ⟨row.safe 1 (by decide),trivial⟩)).append
    repeat' constructor
  have mix := straightAt (pc:=203) (by decide +kernel) permitted
  let v := act u piece
  obtain ⟨carry,pos,value⟩ := preserved u
  have jump : Leg e 218 v (code [more]) (if k+32 < d.n then 200 else 219) v := by
    refine branchAt (pc:=218) (cc:=.below) (dst:=200) (wide:=false) (by decide +kernel) ?_ ?_
    · change (act u piece).cpu.carry.isSome
      rw [carry,flag]; rfl
    change (if (act u piece).cpu.carry.getD false then 200 else 219) = _
    rw [carry,flag]; simp
  have stable : d.Fixed v 32 := f.through (ops:=piece) (by decide +kernel)
  refine ⟨v,_,(go.link mix).link jump,stable,by omega,by omega,?_,?_⟩
  · rw [pos,loc]; omega
  have signal : v.cpu.v 0 = union (s.cpu.v 0) (signalAt u 0) := value
  rw [signal,clear,h.tests,row.eval law f.tables lo,show min (k+32) d.n = a+32 by omega]
  exact cover (by omega) (by omega)

private theorem sweep {s : Vex.State} {k : Nat} (law : LaneLaw) (h : Swept d s k) (lt : k < d.n)
    (sound : Valid (Stencil.block d.n d.bytes) ↔ Valid (Stencil.block n (fun i => m (p+i)))) :
    ∃ t tr, Trip e 200 s tr t ∧ gpr t.cpu 0 = answer p n m := by
  obtain ⟨t,tr,go,done⟩ := turn law h lt
  split at go
  · next more =>
    rw [Nat.min_eq_left (Nat.le_of_lt more)] at done
    obtain ⟨v,_,run,ok⟩ := sweep law done more sound
    exact ⟨_,_,go.transfer run,ok⟩
  · next last =>
    rw [Nat.min_eq_right (by omega)] at done
    obtain ⟨v,_,run,ok⟩ := result done sound
    exact ⟨_,_,go.transfer run,ok⟩
termination_by d.n-k

theorem Rest.narrow (law : LaneLaw) (ok : Legal e) (r : Rest e s p n) (large : 35 ≤ n) :
    ∃ t tr, Trip e 170 s tr t ∧ gpr t.cpu 0 = answer p n e.data := by
  let d : Buffer e 35 :=
    ⟨p,n,e.data,large,Nat.lt_of_le_of_lt r.inside.2 ok.2.2.1,Or.inl r.inside⟩
  obtain ⟨u,tr,front,head⟩ := begin (d:=d) law r.same r.ptr r.count
  obtain ⟨v,_,run,valid⟩ := sweep (p:=p) (n:=n) (m:=e.data) law head
    (by have := d.long;omega) Iff.rfl
  exact ⟨_,_,front.transfer run,valid⟩

end Accelerando.Utf8.Guard
