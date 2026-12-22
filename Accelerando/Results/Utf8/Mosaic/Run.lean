import Accelerando.Results.Utf8.Mosaic.Fork

namespace Accelerando.Utf8.Mosaic
open X86 X86.SysV X86.Vex X86.Packed ISA

set_option maxRecDepth 16384
set_option maxHeartbeats 550000

def home (p n k : Nat) :=
  code finish ++ (rounds p n k ((n-k+63)/64) ++ ending (p+n-64))

def patch (a : Nat) (near : Bool) :=
  fault a near ++ paid (a+extra near)

/-- A trace language with explicit misses. Each extra dense visit
    is charged to a high byte, not to a probability of taking a branch. -/
inductive Route (p n : Nat) (v : Stream) : Nat → List Event → Prop
  | tail {k} : k+64 ≤ n → n < k+448 → Route p n v k (home p n k)
  | clear {k rest} : k+448 ≤ n → Route p n v (k+256) rest →
      Route p n v k (pass (p+k) ++ rest)
  | dirty {k b rest} : k+448 ≤ n → bright v (k+extra b) →
      Route p n v (k+extra b+256) rest →
      Route p n v k ((patch (p+k) b ++ code reserve) ++ rest)
  | failed {k b} : k+448 ≤ n → bright v (k+extra b) →
      Route p n v k (patch (p+k) b ++ code reject)

variable {e : Slice.Entry} {d : Buffer e} {s : Vex.State} {k : Nat}

private theorem restore (h : Hub d s k) (short : d.n < k+448) :
    ∃ t, Leg e 581 s (code finish) 68 t ∧ d.Scanning t k := by
  have := h.room
  have := h.begun
  have := d.fits
  have := h.stop
  let ops : List Op := [lift,.lea 6 {base := 8,disp := 64},.diff 6 7]
  let t := act s ops
  have safe : Safe e s ops := by
    refine ⟨trivial,?_,trivial,trivial⟩
    change 0 ≤ gpr s.cpu 8 + 0 + 64 ∧ gpr s.cpu 8 + 0 + 64 - 0 < 2^64
    omega
  have start : Leg e 581 s (code ops) 584 t := Dual.segment (pc:=581) (by decide +kernel) safe
  have ptr : gpr t.cpu 7 = d.ptr+k := (moved h).2.1.ptr
  let endPtr := BitVec.ofNat 64 (gpr s.cpu 8+64)
  have endEq : endPtr.toNat = d.ptr+d.n :=
    (exactWord (a:=gpr s.cpu 8+64) (by omega)).trans (by omega)
  refine ⟨t,start.link (branchAt (pc:=584) (cc:=.atLeast) (dst:=68) (wide:=true)
    (by decide +kernel) rfl ?_),h.toFixed.through (by decide +kernel : Frozen [0,8]
    Buffer.constantRegs [lift,.lea 6 {base := 8,disp := 64},.diff 6 7]),
    by omega,by omega,?_,?_,by omega,h.tests⟩
  · change (if !decide (endPtr.toNat < gpr t.cpu 7) then 68 else 585) = 68
    rw [if_pos (by simp only [Bool.not_eq_true',decide_eq_false_iff_not]; omega)]
  · rw [ptr,Buffer.atCut,Nat.min_eq_left (by omega)]
  change (endPtr - t.cpu.g 7).toNat = _
  change (t.cpu.g 7).toNat = _ at ptr
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  omega

private theorem tail (law : LaneLaw) (sound : d.Sound) (h : Hub d s k) (short : d.n < k+448) :
    ∃ t, Trip e 581 s (home d.ptr d.n k) t ∧
      gpr t.cpu 0 = answer (Slice.base e) (Slice.size e) e.data := by
  obtain ⟨r,head,flow⟩ := restore h short
  obtain ⟨u,rest,done⟩ := Buffer.cycle law flow rfl
  obtain ⟨t,endAt,result⟩ := Buffer.endPath done sound
  have run := (rest.link endAt).returnAt (by change Text.program[112]? = some Op.ret; decide)
  have final := transfer (pc:=68) (by decide) (run.extend Guard.body)
  refine ⟨t,?_,result⟩
  unfold home ending
  simp only [List.append_assoc] at final ⊢
  exact head.transfer final

theorem journey (law : LaneLaw) (sound : d.Sound) (h : Hub d s k) :
    ∃ t tr, Trip e (port d.n k) s tr t ∧
      gpr t.cpu 0 = answer (Slice.base e) (Slice.size e) e.data ∧ Route d.ptr d.n d.bytes k tr := by
  generalize fuel : d.n-k = r
  induction r using Nat.strongRecOn generalizing k s with
  | ind r ih =>
    by_cases more : k+448 ≤ d.n
    · rw [port,if_pos more]
      rcases fork h more with ⟨t,go,ok⟩|⟨b,t,extraCost,go,pos⟩
      · obtain ⟨v,_,endAt,out,rest⟩ := ih _ (by omega) ok rfl
        exact ⟨v,_,go.transfer endAt,out,.clear more rest⟩
      have len : extra b ≤ 128 := by cases b <;> decide
      have := h.begun
      rcases paint law sound pos h.large (by omega) (by omega) with
        ⟨u,row,ready⟩|⟨v,row,out⟩
      · obtain ⟨v,_,endAt,out,rest⟩ := ih _ (by omega) ready rfl
        refine ⟨v,_,?_,out,.dirty more extraCost rest⟩
        rw [patch,Nat.add_assoc d.ptr,List.append_assoc (fault ..)]
        exact (go.link row).transfer endAt
      refine ⟨v,_,?_,out,.failed more extraCost⟩
      rw [patch,Nat.add_assoc d.ptr,List.append_assoc]
      exact go.transfer row
    rw [port,if_neg more]
    obtain ⟨t,go,out⟩ := tail law sound h (by omega)
    exact ⟨t,_,go,out,.tail h.room (by omega)⟩

end Accelerando.Utf8.Mosaic
