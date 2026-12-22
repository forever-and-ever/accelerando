import Accelerando.Results.Utf8.Mosaic.Probe

namespace Accelerando.Utf8.Mosaic
open X86 X86.SysV X86.Vex X86.Packed ISA

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

variable {e : Slice.Entry} {d : Buffer e} {s : Vex.State} {p k : Nat}

def port (n k : Nat) := if k+448 ≤ n then 562 else 581

/-- At a shared loop head RDI still points at the last paid block. -/
structure Hub (d : Buffer e) (s : Vex.State) (k : Nat) : Prop
    extends Mark d s (k-256) k where
  large : 704 ≤ d.n
  begun : 320 ≤ k
  room : k+64 ≤ d.n
  seed : Carry d s k

def paid (p : Nat) := group p 0 (slabs 0 8) ++ code verdict

theorem Hub.compare (h : Hub d s k) :
    let t := step Text.constants s (.cmp 6 7)
    Hub d t k ∧ (gpr s.cpu 6 < gpr s.cpu 7 ↔ d.n < k+448) := by
  have := h.large
  have := h.begun
  refine ⟨⟨⟨h.toFixed.through (ops:=[.cmp 6 7]) (by decide +kernel),
    h.ptr,h.bound,h.tests⟩,h.large,h.begun,h.room,h.seed⟩,?_⟩
  rw [h.bound,h.ptr]
  omega

private theorem guard (h : Hub d s k) :
    ∃ t, Leg e 560 s (code reserve) (port d.n k) t ∧ Hub d t k := by
  have a : Leg e 560 s (code [.cmp 6 7]) 561 (step Text.constants s (.cmp 6 7)) :=
    Cursor.Track.one (c:=cursor e Text.constants) (i:=.cmp 6 7) (s:=s) (pc:=560)
      (observe:=Vex.observe) (by decide +kernel) (by simp [cursor]) trivial
  obtain ⟨ok,cc⟩ := h.compare
  refine ⟨_,a.link (branchAt (pc:=561) (cc:=.below) (dst:=581) (wide:=false)
    (by decide +kernel) rfl ?_),ok⟩
  change (if decide (gpr s.cpu 6 < gpr s.cpu 7) then 581 else 562) = _
  simp only [decide_eq_true_eq,cc,port]
  split <;> split <;> omega

theorem coast (h : Hub d s k) :
    ∃ t, Leg e 579 s (code again) (port d.n k) t ∧ Hub d t k := by
  have a : Leg e 579 s (code [.cmp 6 7]) 580 (step Text.constants s (.cmp 6 7)) :=
    Cursor.Track.one (c:=cursor e Text.constants) (i:=.cmp 6 7) (s:=s) (pc:=579)
      (observe:=Vex.observe) (by decide +kernel) (by simp [cursor]) trivial
  obtain ⟨ok,cc⟩ := h.compare
  refine ⟨_,a.link (branchAt (pc:=580) (cc:=.atLeast) (dst:=562) (wide:=false)
    (by decide +kernel) rfl ?_),ok⟩
  change (if !decide (gpr s.cpu 6 < gpr s.cpu 7) then 562 else 581) = _
  simp [cc,port]

private theorem settle {t : Vex.State} (sound : d.Sound)
    (go : Leg e 435 s (group (d.ptr+k) 0 (slabs 0 8)) 556 t)
    (done : Mark d t k (k+256)) (seed : Carry d t (k+256))
    (large : 704 ≤ d.n) (lo : 64 ≤ k) (hi : k+320 ≤ d.n) :
    (∃ t, Leg e 435 s (paid (d.ptr+k) ++ code reserve) (port d.n (k+256)) t ∧
      Hub d t (k+256)) ∨
    (∃ t, Trip e 435 s (paid (d.ptr+k) ++ code reject) t ∧
      gpr t.cpu 0 = answer (Slice.base e) (Slice.size e) e.data) := by
  let u := step Text.constants t (.test 0)
  have check : Leg e 556 t (code [.test 0]) 557 u :=
    Cursor.Track.one (c:=cursor e Text.constants) (i:=.test 0) (s:=t) (pc:=556)
      (observe:=Vex.observe) (by decide +kernel) (by simp [cursor]) trivial
  have paidStep : Leg e 435 s (paid (d.ptr+k)) (if Clear (t.cpu.v 0) then 560 else 558) u :=
    go.link (check.link (branchAt (pc:=557) (cc:=.equal) (dst:=560) (wide:=false)
      (by decide +kernel) rfl (by
        change (if decide (Clear (t.cpu.v 0)) then 560 else 558) = _
        simp)))
  by_cases ok : Clear (t.cpu.v 0)
  · rw [if_pos ok] at paidStep
    have h : Hub d u (k+256) := by
      refine ⟨?_,large,by omega,by omega,seed⟩
      rw [Nat.add_sub_cancel]
      exact ⟨done.toFixed.through (ops:=[.test 0]) (by decide +kernel),
        done.ptr,done.bound,done.tests⟩
    obtain ⟨w,ran,r⟩ := guard h
    exact Or.inl ⟨w,paidStep.link ran,r⟩
  rw [if_neg ok] at paidStep
  have wipe : Leg e 558 u (code [.vzu]) 559 (step Text.constants u .vzu) :=
    Cursor.Track.one (c:=cursor e Text.constants) (i:=.vzu) (s:=u) (pc:=558)
      (observe:=Vex.observe) (by decide +kernel) (by simp [cursor]) trivial
  refine Or.inr ⟨_,paidStep.transfer (wipe.returnAt
    (by change program[559]? = some Op.ret; decide +kernel)),?_⟩
  have impossible : ¬ Valid (Stencil.block d.n d.bytes) := by
    intro valid
    have seen := ((boundary d.bytes d.n).mp valid).1
    exact ok (done.tests.mpr (fun i h => seen i (by omega)))
  rw [answer,if_neg (mt sound.mpr impossible)]
  exact done.zero

theorem paint (law : LaneLaw) (sound : d.Sound) (m : Mark d s k k)
    (large : 704 ≤ d.n) (lo : 64 ≤ k) (hi : k+320 ≤ d.n) :
    (∃ t, Leg e 435 s (paid (d.ptr+k) ++ code reserve) (port d.n (k+256)) t ∧
      Hub d t (k+256)) ∨
    (∃ t, Trip e 435 s (paid (d.ptr+k) ++ code reject) t ∧
      gpr t.cpu 0 = answer (Slice.base e) (Slice.size e) e.data) := by
  obtain ⟨safe,log,done,seed⟩ := sweep (k:=k) (i:=0) (u:=8) law m (by omega) (by omega)
  let t := act s (slabs 0 8)
  have go : Leg e 435 s (group (d.ptr+k) 0 (slabs 0 8)) 556 t := by
    rw [← log]
    exact Dual.segment (image:=program) (pc:=435) (by decide +kernel) safe
  exact settle sound go done (seed (by decide)) large lo hi

end Accelerando.Utf8.Mosaic
