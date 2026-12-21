import Accelerando.Results.Utf8.Stride

namespace Accelerando.Utf8
open ISA X86 X86.Vex X86.SysV X86.Packed Stencil

def rounds (p n k : Nat) : Nat → List Event
  | 0 => []
  | j+1 => roundLog (p + min k (n-64)) (n-k) ++ rounds p n (k+64) j

namespace Buffer

variable {e : Slice.Entry} {d : Buffer e} {s : Vex.State} {k q : Nat}

def Done (d : Buffer e) (s : Vex.State) :=
  d.Fixed s ∧ (Clear (s.cpu.v 0) ↔ Seen d.bytes d.n)

theorem cycle (law : LaneLaw) (h : d.Scanning s k)
    (count : q = (d.n-k+63)/64) :
    ∃ t, Path e 70 s (rounds d.ptr d.n k q) 110 t ∧ d.Done t := by
  induction q generalizing s k with
  | zero => have := h.more; omega
  | succ q ih =>
    obtain ⟨t,ran,trip⟩ := step law h
    have jump : (if Cond.above.holds t.cpu then 70 else 110) =
        (if k+64 < d.n then 70 else 110) := by
      simp only [trip.taken]
    have one : Path e 70 s (roundLog (d.ptr + min k (d.n-64)) (d.n-k))
        (if k+64 < d.n then 70 else 110) t :=
      ran.link (jumpTo (pc:=109) (cc:=.above) (wide:=true)
        (dst:=70) (by decide) trip.live jump)
    rw [rounds]
    by_cases more : k+64 < d.n
    · rw [if_pos more] at one
      obtain ⟨u,rest,done⟩ := ih (trip.next more) (by omega)
      exact ⟨_,one.link rest,done⟩
    rw [if_neg more] at one
    rw [show q = 0 by omega,rounds,List.append_nil]
    have passed := trip.passed
    have last : d.atCut k+64 = d.n := by have := d.long; unfold atCut; omega
    rw [last] at passed
    exact ⟨_,one,trip.toFixed,passed⟩

private def lastWindow (s : Vex.State) := Block.read32 s.mem (gpr s.cpu 8+32)

private theorem finishTrace (s : Vex.State) :
    trace s Text.finish = group (gpr s.cpu 8) 0 Text.finish := by rfl

private def testCode : List Op := [.test 0,.sete,.vzu]

private theorem setBit (s : Vex.State) :
    gpr (act s testCode).cpu 0 =
      (BitVec.ofNat 64 (gpr s.cpu 0 / 256 * 256 + (decide (Clear (s.cpu.v 0))).toNat)).toNat := by
  rfl

private theorem flag (s : Vex.State) :
    gpr (act s Text.finish).cpu 0 =
      (BitVec.ofNat 64 (gpr s.cpu 0 / 256 * 256 +
        (decide (Clear (union (s.cpu.v 0) (ISA.Lanes.saturate (lastWindow s) flush)))).toNat)).toNat := by
  let endOps : List Op :=
    [.load 2 {base := 8,disp := 32},.subtract 4 2 7,.binary .bor 0 0 4]
  let r := act s endOps
  have split : act s Text.finish = act r testCode := by
    rw [show Text.finish = endOps ++ testCode from rfl]
    exact List.foldl_append
  have same : gpr r.cpu 0 = gpr s.cpu 0 := rfl
  have error : r.cpu.v 0 = union (s.cpu.v 0) (ISA.Lanes.saturate (lastWindow s) flush) := rfl
  rw [split,setBit,same,error]

theorem endPath (done : d.Done s) (sound : d.Sound) :
    ∃ t, Path e 110 s (group (d.ptr+d.n-64) 0 Text.finish) 116 t ∧
      gpr t.cpu 0 = answer (Slice.base e) (Slice.size e) e.data := by
  have size := d.long
  have stop := done.1.stop
  have ok : Safe e s Text.finish := by
    refine ⟨?_,trivial,trivial,trivial,trivial,trivial,trivial⟩
    exact d.read (a:={base := 8,disp := 32}) (s:=s) (addr:=gpr s.cpu 8+32) (Nat.zero_le _)
      rfl (by omega) (by omega)
  have run := line (pc:=110) (by decide) ok
  rw [finishTrace,stop] at run
  have endAt (i : Nat) (lt : i < 32) : lastWindow s i = d.bytes (d.n-32+i) := by
    simp only [lastWindow,Block.read32,Block.readBytes,if_pos lt,done.1.same,stop,bytes]
    congr 1; omega
  have result : Clear (union (s.cpu.v 0) (ISA.Lanes.saturate (lastWindow s) flush)) ↔
      Valid (block (Slice.size e) (fun i => e.data (Slice.base e+i))) := by
    unfold Sound at sound
    rw [clear,done.2,completion (by omega) endAt,← boundary,sound]
  refine ⟨_,run,?_⟩
  rw [flag,done.1.zero]
  unfold answer
  split
  · next yes => rw [decide_eq_true (result.mpr yes)]; rfl
  · next no => rw [decide_eq_false (mt result.mp no)]; rfl

end Buffer
end Accelerando.Utf8
