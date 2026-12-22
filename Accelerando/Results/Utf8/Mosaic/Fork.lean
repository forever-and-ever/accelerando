import Accelerando.Results.Utf8.Mosaic.Gate

namespace Accelerando.Utf8.Mosaic
open X86 X86.SysV X86.Vex X86.Packed Scan ISA

set_option maxRecDepth 16384
set_option maxHeartbeats 600000

def extra (near : Bool) := if near then 128 else 0
def bright (v : Stream) (p : Nat) :=
  ∃ i, p ≤ i+32 ∧ i < p+128 ∧ 128 ≤ (v i).toNat

def first (a : Nat) := code [lift] ++ group a 0 (probe false) ++ code [hit false]
def second (a : Nat) := group a 0 (probe true) ++ code [hit true]
def pass (a : Nat) := first a ++ second a ++ code again
def fault (a : Nat) (near : Bool) :=
  if near then first a ++ second a ++ code adjust else first a

variable {e : Slice.Entry} {d : Buffer e} {s : Vex.State} {p k : Nat} {v : Stream}

private theorem charged (b : Bool) (lo : 32 ≤ k) (dark : ¬ clean v k b) :
    bright v (k+extra b) := by
  apply Classical.byContradiction
  intro blank
  have white (j : Nat) (left : k+extra b ≤ j+32) (right : j < k+extra b+128) :
      (v j).toNat < 128 :=
    Nat.lt_of_not_ge fun no => blank ⟨j,left,right,no⟩
  apply dark
  unfold clean
  unfold extra at white
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,Nat.add_zero,true_and] at *
  · exact ⟨fun i h => white _ (by omega) (by omega),fun i h => white _ (by omega) (by omega)⟩
  exact fun i h => white _ (by omega) (by omega)

theorem moved (h : Hub d s k) :
    let t := step Text.constants s lift
    Leg e 562 s (code [lift]) 563 t ∧ Mark d t k k ∧ Carry d t k := by
  have := h.begun
  have := h.room
  have := d.fits
  have eq := plus (b:=256) h.ptr (by omega)
  exact ⟨Cursor.Track.one (c:=cursor e Text.constants) (i:=lift) (s:=s) (pc:=562)
    (observe:=Vex.observe) (by decide +kernel) (by simp [cursor,lift]) trivial,
    ⟨h.toFixed.through (ops:=[lift]) (by decide +kernel),eq.trans (by omega),h.bound,h.tests⟩,h.seed⟩

private theorem adjustAt (h : Mark d s k (k+128)) (room : k+448 ≤ d.n) :
    ∃ t, Leg e 585 s (code adjust) 435 t ∧ Mark d t (k+128) (k+128) := by
  have := d.fits
  let t := step Text.constants s (.add 7 128)
  have stepAt : Leg e 585 s (code [.add 7 128]) 586 t :=
    Cursor.Track.one (c:=cursor e Text.constants) (i:=.add 7 128) (s:=s) (pc:=585)
      (observe:=Vex.observe) (by decide +kernel) (by simp [cursor]) trivial
  have addr : gpr t.cpu 7 = d.ptr+(k+128) :=
    (plus (b:=128) h.ptr (by omega)).trans (Nat.add_assoc ..)
  refine ⟨_,stepAt.link (branchAt (pc:=586) (cc:=.atLeast) (dst:=435) (wide:=true)
    (by decide +kernel) rfl ?_),⟨h.toFixed.through (ops:=[.add 7 128]) (by decide +kernel),
      addr,h.bound,h.tests⟩⟩
  change (if !decide (gpr t.cpu 7 < gpr s.cpu 7) then 435 else 587) = 435
  simp [addr,h.ptr]

def beginAt (b : Bool) := if b then 571 else 563
def endAt (b : Bool) := if b then 578 else 570

theorem leg (b : Bool) (h : Mark d s k p) (seed : b = false → Carry d s k)
    (top : k+448 ≤ d.n) :
    let t := act s (probe b)
    Leg e (beginAt b) s (group (d.ptr+k) 0 (probe b) ++ code [hit b])
      (if Cond.above.holds t.cpu then (if b then 585 else 435) else endAt b+1) t ∧
    Mark d t k p ∧ (Cond.above.holds t.cpu = false ↔ clean d.bytes k b) := by
  obtain ⟨safe,log,mark,live,cc⟩ := test b h seed (by omega)
  have row : Leg e (beginAt b) s (group (d.ptr+k) 0 (probe b)) (endAt b) (act s (probe b)) := by
    rw [← log]
    cases b <;> exact Dual.segment (image:=program) (by decide +kernel) safe
  refine ⟨?_,mark,cc⟩
  cases b
  · exact row.link (branchAt (pc:=570) (cc:=.above) (dst:=435) (wide:=true)
      (by decide +kernel) live rfl)
  exact row.link (branchAt (pc:=578) (cc:=.above) (dst:=585) (wide:=false)
    (by decide +kernel) live rfl)

def Miss (d : Buffer e) (s : Vex.State) (k : Nat) :=
  ∃ b t, bright d.bytes (k+extra b) ∧ Leg e 562 s (fault (d.ptr+k) b) 435 t ∧
    Mark d t (k+extra b) (k+extra b)

private theorem back {start : Vex.State}
    (head : Leg e 562 start (first (d.ptr+k)) 571 s)
    (h : Mark d s k (k+128)) (prev : Seven d.bytes k 128)
    (large : 704 ≤ d.n) (lo : 320 ≤ k) (top : k+448 ≤ d.n) :
    (∃ t, Leg e 562 start (pass (d.ptr+k)) (port d.n (k+256)) t ∧ Hub d t (k+256)) ∨
    Miss d start k := by
  let t := act s (probe true)
  obtain ⟨row,m,ok⟩ := leg true h (by simp) top
  change Leg e 571 s (second (d.ptr+k)) (if Cond.above.holds t.cpu then 585 else 579) t at row
  by_cases white : clean d.bytes k true
  · rw [(ok.mpr white),if_neg (by decide)] at row
    have next : Seven d.bytes (k+128) 128 := white.2
    have last : Seven d.bytes (k+256-32) 32 := next.within (by omega) (by omega)
    have seed := (plain true h (by simp)).mpr white
    have hub : Hub d t (k+256) := by
      refine ⟨?_,large,by omega,by omega,iff_of_true seed last⟩
      rw [Nat.add_sub_cancel]
      exact ⟨m.toFixed,m.ptr,m.bound,m.tests.trans
        (skip (by omega) (prev.within (by omega) (by omega)) next)⟩
    obtain ⟨u,last,done⟩ := coast hub
    exact Or.inl ⟨_,(head.link row).link last,done⟩
  have high : Cond.above.holds t.cpu = true := by
    cases cc : Cond.above.holds t.cpu
    · exact (white (ok.mp cc)).elim
    rfl
  rw [if_pos high] at row
  obtain ⟨u,last,done⟩ := adjustAt m top
  exact Or.inr ⟨true,u,charged true (by omega) white,(head.link row).link last,done⟩

theorem fork (h : Hub d s k) (top : k+448 ≤ d.n) :
    (∃ t, Leg e 562 s (pass (d.ptr+k)) (port d.n (k+256)) t ∧ Hub d t (k+256)) ∨
    Miss d s k := by
  obtain ⟨step,m,seed⟩ := moved h
  obtain ⟨row,n,ok⟩ := leg false m (fun _ => seed) top
  let t := act (Vex.step Text.constants s lift) (probe false)
  have head : Leg e 562 s (first (d.ptr+k)) (if Cond.above.holds t.cpu then 435 else 571) t := by
    rw [first,List.append_assoc]
    exact step.link row
  have lo := h.begun
  by_cases white : clean d.bytes k false
  · rw [ok.mpr white,if_neg (by decide)] at head
    exact back head ⟨n.toFixed,n.ptr,n.bound,n.tests.trans (skip (by omega) white.1 white.2)⟩
      white.2 h.large lo top
  have high : Cond.above.holds t.cpu = true := by
    cases cc : Cond.above.holds t.cpu
    · exact (white (ok.mp cc)).elim
    rfl
  rw [if_pos high] at head
  exact Or.inr ⟨false,t,charged false (by omega) white,head,n⟩

end Accelerando.Utf8.Mosaic
