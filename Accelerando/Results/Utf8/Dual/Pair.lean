import Accelerando.Results.Utf8.Dual.Twin

namespace Accelerando.Utf8.Dual
open X86 X86.SysV X86.Vex X86.Packed ISA Stencil

set_option maxRecDepth 8192
variable {e : Slice.Entry} {s : Vex.State} {d : Buffer e} {i : Nat}

private theorem finish (s : Vex.State) :
    let t := act s fourth
    gpr t.cpu 1 = (s.cpu.g 1 + 64).toNat ∧ gpr t.cpu 6 = (s.cpu.g 6 - 64).toNat ∧
    t.cpu.v 0 = union (s.cpu.v 0) (signalAt s 32 1) ∧
    t.cpu.carry = some (decide (gpr s.cpu 6 < 64)) ∧
    (Cond.above.holds t.cpu = true ↔ 64 < gpr s.cpu 6) :=
  ⟨rfl,rfl,rfl,rfl,noBorrow (x:=s.cpu.g 6) (b:=64) rfl (by decide)⟩

private theorem log (s : Vex.State) :
    trace s fourth = group (gpr s.cpu 1) 0 fourth := by rfl

theorem close {z : Pitch} {image : List Op} {pc : Nat} (atEnd : Cursor.Linear linear image pc fourth)
    (test : image[pc+17]? = some (.branch .above z.pc true)) (law : LaneLaw) (big : 32768 ≤ d.n)
    (h : Return d s i z) (more : i < depth d.n) :
    ∃ t, (cursor e Text.constants).Track observe image pc s (group (d.ptr+high d.n i) 0 fourth ++ code [.branch .above z.pc true])
      (if i+1 < depth d.n then z.pc else pc+18) t ∧ Flow d t (i+1) z ∧
      t.cpu.carry = some false := by
  have bounds := range big more z
  have frame := d.fits
  have x := d.loadAt s h.same h.right (high d.n i+32) 32 (by omega) (by omega) (by omega)
  have safe : Safe e s fourth := by
    apply x.safeWindow.append
    exact ⟨x.safe 1 (by decide),trivial,trivial,trivial,trivial,trivial,trivial,
      trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  have scan : (cursor e Text.constants).Track observe image pc s (trace s fourth) (pc+17) (act s fourth) :=
    (atEnd.run (straight e Text.constants) safe).track
  rw [log,h.right] at scan
  obtain ⟨right,count,status,flag,branch⟩ := finish s
  have known : (act s fourth).cpu.carry = some false := by
    rw [flag,h.count,decide_eq_false (by omega)]
  have keep : Frozen [2,7,9] [] fourth := by decide +kernel
  have jump := branchAt (e:=e) (bank:=Text.constants) (s:=act s fourth) (pc:=pc+17)
    (p:=image) (dst:=z.pc) (cc:=.above) (wide:=true)
    (j:=if i+1 < depth d.n then z.pc else pc+18)
    test (by rw [known]; rfl) (by simp only [branch,h.count]; split <;> split <;> omega)
  refine ⟨_,scan.link jump,⟨h.toFixed.through (by decide +kernel),big,
    (keep.g (by decide : 7 ∈ [2,7,9])).trans h.left,?_,?_,
    fun hi => (keep.g (by decide : 9 ∈ [2,7,9])).trans (h.far hi),
    (keep.g (by decide : 2 ∈ [2,7,9])).trans h.hint,?_⟩,known⟩
  · rw [right]
    exact (plus (b:=64) h.right (by omega)).trans (by unfold high; omega)
  · rw [count]
    exact (minus (b:=64) h.count (by omega)).trans (by omega)
  rw [status,clear,h.passed,x.eval law h.tables (by omega),and_assoc,adjacent]
  exact frontier

theorem pair (law : LaneLaw) (h : Flow d s i) (more : i < depth d.n) :
    ∃ t, Path e 339 s (record d.ptr d.n i) (if i+1 < depth d.n then 339 else 411) t ∧
      Flow d t (i+1) ∧ t.cpu.carry = some false := by
  obtain ⟨u,a,p⟩ := steer law h more
  obtain ⟨v,b,q⟩ := cross law h.size p more
  obtain ⟨w,c,r⟩ := back law h.size q more
  obtain ⟨t,z,go,flag⟩ := close (image:=program) (pc:=393)
    (by decide +kernel) (by decide +kernel) law h.size r more
  rw [record, List.append_assoc _ _ (code [loop])]
  exact ⟨t,((a.link b).link c).link z,go,flag⟩

theorem cycle (law : LaneLaw) (h : Flow d s i) {k : Nat}
    (more : i < depth d.n) (total : i+k = depth d.n) :
    ∃ t, Path e 339 s (rounds d.ptr d.n i k) 411 t ∧ Flow d t (depth d.n) ∧
      t.cpu.carry = some false := by
  induction k generalizing s i with
  | zero => omega
  | succ k ih =>
    obtain ⟨t,leg,state,flag⟩ := pair law h more
    rw [rounds]
    by_cases again : i+1 < depth d.n
    · rw [if_pos again] at leg
      obtain ⟨_,later,go,clear⟩ := ih state again (by omega)
      exact ⟨_,leg.link later,go,clear⟩
    rw [if_neg again] at leg
    rw [show k = 0 by omega,rounds,List.append_nil]
    rw [show i+1 = depth d.n by omega] at state
    exact ⟨_,leg,state,flag⟩

end Accelerando.Utf8.Dual
