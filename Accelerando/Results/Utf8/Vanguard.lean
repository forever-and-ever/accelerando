import Accelerando.ISA.X86.Stripes
import Accelerando.ISA.X86.Tail
import Accelerando.Results.Utf8.Machine
import Accelerando.Results.Utf8.Guard
import Accelerando.Specs.Utf8Prefix

namespace Accelerando.Utf8.Guard
open ISA Scan X86 X86.Vex X86.SysV

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

abbrev Leg (e : Slice.Entry) := (cursor e Text.constants).Track observe program
abbrev Trip (e : Slice.Entry) := (cursor e Text.constants).From observe program

variable {e : Slice.Entry} {s : Vex.State} {p n : Nat}

structure Rest (e : Slice.Entry) (s : Vex.State) (p n : Nat) : Prop where
  ptr : gpr s.cpu 7 = p
  count : gpr s.cpu 6 = n
  stack : s.cpu.g 4 = sp e.regs
  pred : s.cpu.pred = fun _ => none
  same : s.mem = e.data
  inside : Input e p n

theorem Rest.handoff (law : LaneLaw) (ok : Legal e) (r : Rest e s p n) :
    ∃ t tr, Trip e 0 s tr t ∧ gpr t.cpu 0 = answer p n e.data := by
  have space : Within (Vex.handoff e s) e := by
    refine ⟨r.stack,rfl,?_⟩
    change Input e (gpr s.cpu 7) (gpr s.cpu 6)
    rw [r.ptr,r.count]
    exact r.inside
  obtain ⟨t,run,result⟩ := executes law _ (space.legal ok rfl)
  refine ⟨_,_,Vex.tail space r.pred (r:=0) rfl run body,?_⟩
  change gpr t.cpu 0 = answer (gpr s.cpu 7) (gpr s.cpu 6) s.mem at result
  rw [r.ptr,r.count,r.same] at result
  exact result

private theorem mask (s : Vex.State) :
    gpr (act s scan).cpu 0 =
      ((Block.signs (Packed.folded s.mem (gpr s.cpu 7) 7)).setWidth 64).toNat := by
  rfl

theorem Rest.signs (r : Rest e s p n) :
    gpr (act s scan).cpu 0 = 0 ↔ Seven e.data p 512 := by
  rw [mask,r.same,r.ptr,Block.signs_zero,Packed.both]

private theorem silent (s : Vex.State) (ops : List Op) :
    (act s ops).cpu.pred = s.cpu.pred := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    refine (ih (step Text.constants s op)).trans ?_
    cases op <;> rfl

theorem Rest.stays (r : Rest e s p n) : Rest e (act s scan) p n := by
  have keep : Frozen [4,6,7] [] scan := by decide +kernel
  have reg (i : Nat) (h : i ∈ [4,6,7]) : gpr (act s scan).cpu i = gpr s.cpu i := keep.g h
  refine ⟨(reg 7 (by decide)).trans r.ptr,(reg 6 (by decide)).trans r.count,?_,
    (silent _ _).trans r.pred,keep.mem.trans r.same,r.inside⟩
  exact (BitVec.toNat_eq.mpr (reg 4 (by decide))).trans r.stack

private theorem scanLog (s : Vex.State) :
    trace s scan = group (gpr s.cpu 7) 0 scan := by rfl

theorem Rest.reads (ok : Legal e) (r : Rest e s p n) (big : 512 ≤ n) :
    Leg e 115 s (group p 0 scan) 134 (act s scan) := by
  have can (d : Nat) (h : d ≤ 480) :
      Read e s.cpu ⟨7,d,none⟩ 32 := by
    have := ok.2.2.1
    obtain ⟨lo,hi⟩ := r.inside
    simp only [Read,Addr.Live,Addr.value,Addr.top,Option.map_none,Option.getD_none,
      Nat.add_zero,Int.toNat_natCast,Int.toNat_neg_natCast,Nat.sub_zero,r.ptr,Input]
    omega
  have allowed : Safe e s scan :=
    ⟨can 0 (by decide),can 32 (by decide),can 64 (by decide),can 96 (by decide),
      can 128 (by decide),can 160 (by decide),can 192 (by decide),can 224 (by decide),
      can 256 (by decide),can 288 (by decide),can 320 (by decide),can 352 (by decide),
      can 384 (by decide),can 416 (by decide),can 448 (by decide),can 480 (by decide),
      trivial,trivial,trivial,trivial⟩
  have block : Cursor.Linear linear program 115 scan := by decide +kernel
  have walked := (block.run (straight e Text.constants) allowed).track (observe:=Vex.observe)
  rw [← r.ptr,← scanLog]
  exact walked

end Accelerando.Utf8.Guard
