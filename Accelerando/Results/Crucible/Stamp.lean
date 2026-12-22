import Accelerando.Bounds.Inventory
import Accelerando.Results.Widen.Adversary

namespace Accelerando.Crucible
open Widen
open AArch64 (Memory)
open AArch64.Tile (Entry)

structure Packed (x : Slice) (k : Nat) : Prop where
  base : x.d%16 = 0
  length : x.n*x.mode.dst = 128*k
  small : 8*k < 65536

variable {x : Slice} {k : Nat}

theorem Packed.sectors (h : Packed x k) : x.units = 8*k := by
  unfold Slice.units
  have := h.base
  have := h.length
  omega

theorem Packed.large (h : Packed x k) : 4 ≤ k := by
  have : 26 ≤ x.units := x.large
  have := h.sectors
  omega

theorem Packed.extent (h : Packed x k) : x.n = 8*k*x.mode.lanes := by
  apply Nat.eq_of_mul_eq_mul_right x.mode.t
  rw [Nat.mul_assoc,x.mode.full,h.length]
  omega

abbrev Block := Fin 16 → BitVec 8

def free (s : Entry) (v : Block) := ∃ r, ∀ i : Fin 16, s.regs.v r i.val = v i

def fresh (u v : Block) := ∀ i, u i ≠ v i
def cells (x : Slice) := sectors 16 x.d (x.n*x.mode.dst)

/-- Each sector gets its own two-byte serial number. Even widening
    byte → doubleword leaves room for exactly two input bytes. -/
def serial (m : Mode) (i : Nat) :=
  let e := i / m.src
  let label := e / m.lanes + 1
  BitVec.ofNat 8 (if e % m.lanes = 0 then label else label/256)

def input (x : Slice) : Memory := fun j => serial x.mode (j - x.p)

def hostile (x : Slice) := x.arms (x.poison (input x))

def output (x : Slice) (s : Entry) := sector 16 (x.render s.data x.n)

theorem legal (x : Slice) : (contract x).pre (hostile x) :=
  x.entry _

def challenge (x : Slice) (s : Entry) :=
  Inventory.Rich (cells x) (free s) fresh (sector 16 s.data) (output x s)

variable (h : Packed x k)
include h

theorem cell (z : Nat) : z ∈ cells x ↔ ∃ j < 8*k, z = x.d/16+j := by
  unfold cells sectors
  have := h.base
  have := h.large
  rw [h.length,List.mem_range']
  simp only [Nat.one_mul]
  rw [if_neg (by omega)]
  have keys : (x.d+128*k-1)/16 + 1 - x.d/16 = 8*k := by omega
  rw [keys]

theorem readCell {j : Nat} (ok : j < 8*k) (i : Fin 16) (s : Entry) :
    output x s (x.d/16+j) i = x.answer s.data (16*j+i.val) := by
  have := h.length
  have := h.base
  have index : (x.d/16+j)*16+i.val = x.d+(16*j+i.val) := by omega
  rw [output,sector,index,Slice.render,ByteBank.write,if_pos (by omega),Nat.add_sub_cancel_left]

private theorem digit {j : Nat} (ok : j < 8*k) {i : Nat} (lo : i < 2) :
    ∃ a : Fin 16, output x (hostile x) (x.d/16+j) a =
      BitVec.ofNat 8 (if i = 0 then j+1 else (j+1)/256) ∧ a.val = i*x.mode.dst := by
  have lanes : 2 ≤ x.mode.lanes := by
    generalize x.mode = m
    obtain ⟨size,sign⟩ := m
    cases size <;> cases sign <;> decide
  have addr : 16*j+i*x.mode.dst = (j*x.mode.lanes+i)*x.mode.dst := by
    rw [Nat.add_mul,Nat.mul_assoc,x.mode.full,Nat.mul_comm 16]
  have fits : i*x.mode.dst < 16 :=
    x.mode.full ▸ Nat.mul_lt_mul_of_pos_right (show i < x.mode.lanes by omega) x.mode.t
  refine ⟨⟨_,fits⟩,?_,rfl⟩
  rw [readCell h ok]
  change x.mode.extend (fun i => x.poison (input x) (x.p+i)) (16*j+i*x.mode.dst) = _
  rw [addr,x.mode.low]
  have bound := Nat.mul_le_mul_right x.mode.lanes ok
  rw [Nat.succ_mul] at bound
  have inside := Nat.mul_lt_mul_of_pos_right (show j*x.mode.lanes+i < x.n by rw [h.extent]; omega) x.mode.s
  have := x.separate
  rw [x.stable _ _ (by omega)]
  simp only [input,Nat.add_sub_cancel_left,serial,Nat.mul_div_cancel _ x.mode.s]
  rw [Nat.mul_comm j x.mode.lanes]
  simp [Nat.mul_add_div x.mode.l,Nat.div_eq_of_lt (show i < x.mode.lanes by omega),
    Nat.mod_eq_of_lt (show i < x.mode.lanes by omega)]

private theorem label {j : Nat} (ok : j < 8*k) :
    ∃ a b : Fin 16, ∀ u < 8*k, let y := output x (hostile x) (x.d/16+u)
      (y a).toNat + (y b).toNat*256 = u+1 := by
  obtain ⟨a,_,l⟩ := digit h ok (i:=0) (by decide)
  obtain ⟨b,_,r⟩ := digit h ok (i:=1) (by decide)
  refine ⟨a,b,?_⟩
  intro u hu
  obtain ⟨p,lo,pe⟩ := digit h hu (i:=0) (by decide)
  obtain ⟨q,hi,qe⟩ := digit h hu (i:=1) (by decide)
  have := h.small
  simp only [Fin.ext (l.trans pe.symm),Fin.ext (r.trans qe.symm),lo,hi,if_true,
    show ¬1 = (0:Nat) by decide,if_false,BitVec.toNat_ofNat]
  omega

/-- One hard input works for every tariff, issue policy and competitor. -/
theorem rich : challenge x (hostile x) := by
  have all (i : Nat) (m : i ∈ cells x) :
      fresh (sector 16 (hostile x).data i) (output x (hostile x) i) := by
    obtain ⟨j,ok,rfl⟩ := (cell h i).mp m
    intro a
    have := h.base
    have := h.length
    have index : (x.d/16+j)*16+a.val = x.d+(16*j+a.val) := by omega
    unfold output sector
    rw [index]
    exact x.hostile _ _ (by omega)
  refine ⟨?_,?_,fun i m eq => all i m 0 (congrFun eq 0),all⟩
  · apply List.pairwise_map.mpr
    have keys : (cells x).Nodup := List.nodup_range' 1 (by decide)
    apply keys.imp_of_mem
    intro z y mz my ne same
    obtain ⟨i,hi,rfl⟩ := (cell h z).mp mz
    obtain ⟨j,hj,rfl⟩ := (cell h y).mp my
    obtain ⟨a,b,d⟩ := label h hi
    have eq := d i hi
    dsimp only at eq
    rw [same] at eq
    have e := d j hj
    dsimp only at e
    exact ne (by omega)
  rintro z m ⟨r,eq⟩
  obtain ⟨i,hi,rfl⟩ := (cell h z).mp m
  obtain ⟨a,b,d⟩ := label h hi
  have e := d i hi
  dsimp only at e
  rw [← eq,← eq] at e
  have z : (hostile x).regs.v r = fun _ => 0 := rfl
  simp [z] at e

end Accelerando.Crucible
