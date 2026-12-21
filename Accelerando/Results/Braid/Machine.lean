import Accelerando.Bounds.Dirty
import Accelerando.ISA.AArch64.Routine
import Accelerando.Specs.Pattern
import Accelerando.Models.StoreMode

namespace Accelerando.Braid
open AArch64.Extend AArch64.AAPCS64 V3.Conveyor
open AArch64.Stencil (Reg initial returned)
open AArch64.Tile (Entry base)

structure Page (n : Nat) where
  dst : Nat
  aligned : dst % 16 = 0
  room : dst + 32*n ≤ 2^64
  live : 0 < n

variable {n : Nat} (p : Page n)

def contract : Contract Entry := abi.protect Call.regs
  ⟨fun s => base s.regs 0 = p.dst,
    fun s t => t.data = Pattern.paint s.regs.v s.data p.dst n⟩

def region : Region := ⟨0,p.dst,0,p.dst + 32*n⟩

def inc := Insn.core (.add 0 0 32)
def cell : Bool → List Insn
  | true => [.pair 0 1 0 0,inc]
  | false => [.write 0 0 0,.write 1 0 1,inc]

def image (w : List Bool) := w.flatMap cell ++ [AArch64.Extend.ret]
def bytesOf (w : List Bool) := bytes (image w)
def trace (w : List Bool) := enrich (image w)

theorem checked (w : List Bool) : (image w).all Insn.valid ∧
    (image w).all Insn.scratch ∧ (w.flatMap cell).all AArch64.Extend.straight := by
  induction w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b w ih =>
    have eq : image (b::w) = cell b ++ image w := by simp [image]
    rw [eq,List.flatMap_cons]
    simp only [List.all_append,ih.1,ih.2.1,ih.2.2]
    cases b <;> decide +kernel

theorem distinct {v w : List Bool} (eq : bytesOf v = bytesOf w) : v = w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons b w => cases b <;> cases eq
  | cons a v ih =>
    cases w with
    | nil => cases a <;> cases eq
    | cons b w =>
      cases a <;> cases b
      case false.true | true.false => cases eq
      all_goals
        apply congrArg (List.cons _)
        apply ih
        simp only [bytesOf,image,List.flatMap_cons,List.append_assoc,bytes,List.map_append,
          List.flatMap_append] at eq ⊢
        exact List.append_cancel_left eq

private theorem loop (s : State) (w : List Bool) (lo : p.dst ≤ s.reg.num 0)
    (aligned : s.reg.num 0 % 16 = 0)
    (space : s.reg.num 0 + 32*w.length ≤ p.dst + 32*n) :
    (cpu (region p)).Safe s (w.flatMap cell) ∧
    ((w.flatMap cell).foldl eval s).mem = Pattern.paint s.reg.v s.mem (s.reg.num 0) w.length := by
  induction w generalizing s with
  | nil => exact ⟨.intro,(Pattern.zero ..).symm⟩
  | cons b w ih =>
    rw [List.length_cons] at space
    let s' : State :=
      ⟨s.reg.setX 0 (BitVec.ofNat 64 (s.reg.num 0+32)),
        AArch64.write (AArch64.write s.mem (s.reg.num 0) 16 (s.reg.v 0))
          (s.reg.num 0+16) 16 (s.reg.v 1)⟩
    have next : (cpu (region p)).Safe s' (w.flatMap cell) ∧
        ((w.flatMap cell).foldl eval s').mem =
          Pattern.paint s.reg.v s'.mem (s.reg.num 0+32) w.length := by
      cases w with
      | nil => exact ⟨.intro,(Pattern.zero ..).symm⟩
      | cons a w =>
        have addr : s'.reg.num 0 = s.reg.num 0+32 :=
          Nat.mod_eq_of_lt (by rw [List.length_cons] at space; have := p.room; omega)
        rw [← addr]
        apply ih s' <;> rw [addr] <;> omega
    have a : (region p).put (s.reg.num 0+16*0) 16 := by unfold Region.put region;dsimp;omega
    have c : (region p).put (s.reg.num 0+16) 16 := by unfold Region.put region;dsimp;omega
    rw [List.flatMap_cons,List.foldl_append,List.length_cons]
    refine ⟨?_,?_⟩
    · cases b
      · exact ⟨a,c,.intro,next.1⟩
      exact ⟨⟨a,c⟩,.intro,next.1⟩
    cases b <;> exact next.2.trans (Pattern.tile ..)

def call (w : List Bool) := routine (region p) enrich (image w)

theorem correct {w : List Bool} (length : w.length = n) :
    Uniform (call p w (bytesOf w)) (contract p) (trace w) := by
  apply realize (checked w).1
  intro s legal
  let st : State := ⟨initial s.regs,s.data⟩
  have ptr : st.reg.num 0 = p.dst := legal.2
  obtain ⟨safe,answer⟩ := loop p st w (Nat.le_of_eq ptr.symm) (by rw [ptr,p.aligned])
    (by rw [ptr,length];exact Nat.le_refl _)
  have run := linear (checked w).2.2 safe
  rw [ptr,length] at answer
  exact ⟨_,_,run,rfl,(restores run (checked w).2.1).restores,answer⟩

end Accelerando.Braid
