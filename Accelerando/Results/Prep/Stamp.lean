import Accelerando.Bounds.Inventory
import Accelerando.Bounds.Observation
import Accelerando.Results.Prep.Limit

namespace Accelerando.Prep.Tract
open AArch64 (Memory write)
open AArch64.Tile (Entry)

variable (t : Tract)

/-- The two quotients matter: the decoder skips row gaps, but its
    consumer reads packed halfwords. -/
def addr (j : Nat) := t.p + j/64*t.s + j%64

def index (a : Nat) := (a-t.p)/t.s*64 + (a-t.p)%t.s

theorem invert (j : Nat) : t.index (t.addr j) = j := by
  have := t.pitch
  have low : j%64 < t.s := by omega
  rw [index,addr,Nat.add_assoc t.p,Nat.add_sub_cancel_left,
    Nat.mul_comm (j/64),Nat.mul_add_div (by omega),Nat.div_eq_of_lt low]
  simp [Nat.mod_eq_of_lt low]
  <;> omega

def pixels := (List.range 4096).map t.addr

theorem listed : t.pixels.Nodup := by
  apply List.pairwise_map.mpr
  apply List.nodup_range.imp
  intro a b ne eq
  exact ne (by rw [← t.invert a,eq,t.invert])

def bytes (m : Memory) (j : Fin 8192) := t.answer m j.val

theorem readAll (m : Memory) : DeterminesAt id t.bytes m t.pixels := by
  intro n equal
  funext j
  have same : m (t.addr (j.val/2)) = n (t.addr (j.val/2)) :=
    equal _ (List.mem_map.mpr ⟨_,List.mem_range.mpr (by omega),rfl⟩)
  simp only [addr] at same
  rw [bytes,bytes,answer,answer,same]

private theorem injective (m n : Memory) (eq : t.bytes m = t.bytes n)
    (j : Nat) (inside : j < 4096) : m (t.addr j) = n (t.addr j) := by
  have h := congrArg BitVec.toNat (congrFun eq ⟨2*j,by omega⟩)
  have k := congrArg BitVec.toNat (congrFun eq ⟨2*j+1,by omega⟩)
  simp only [bytes,answer,BitVec.toNat_ofNat,
    show 2*j/2 = j by omega,show (2*j+1)/2 = j by omega,
    show 2*j%2 = 0 by omega,show (2*j+1)%2 = 1 by omega] at h k
  have m8 := (m (t.addr j)).isLt
  have n8 := (n (t.addr j)).isLt
  apply BitVec.eq_of_toNat_eq
  unfold addr at *
  simp at h k
  omega

theorem necessary (m : Memory) (a : Nat) (mem : a ∈ t.pixels) :
    EssentialAt id t.bytes m a := by
  obtain ⟨j,inside,rfl⟩ := List.mem_map.mp mem
  let a := t.addr j
  let other : BitVec 8 := if m a = 0 then 1 else 0
  let n : Memory := fun k => if k = a then other else m k
  refine ⟨n,fun k ne => (if_neg ne).symm,?_⟩
  intro same
  have eq : m a = other := by
    have e := t.injective m n same j (List.mem_range.mp inside)
    exact e.trans (if_pos rfl)
  unfold other at eq
  split at eq <;> simp_all

abbrev Payload := Fin 16 → BitVec 8

/-- Stock depends only on the incoming vectors and public buffers.
    Row gaps, private tables and code bytes cannot dilute the bound. -/
def stock (s : Entry) (v : Payload) :=
  (∃ r, ∀ i : Fin 16, s.regs.v r i.val = v i) ∨
    ∃ i, v i = 0 ∨ v i = 255 ∨ ∃ a,
      (a ∈ t.pixels ∨ t.d ≤ a ∧ a < t.d+8192) ∧ s.data a = v i

def allChanged (x y : Payload) := ∀ i, x i ≠ y i

/-- Use three base-eight digits to number 512 sectors. The whole
    source alphabet is 11…18 hex. The output alphabet is disjoint. -/
def digit (j : Nat) :=
  match j%8 with
  | 0 => j/8%8
  | 1 => j/64%8
  | _ => j/512%8

theorem small (j : Nat) : digit j < 8 := by
  unfold digit
  split <;> exact Nat.mod_lt _ (by decide)

def ink (j : Nat) := BitVec.ofNat 8 (17 + digit j)

variable (ambient : Memory)

def hostile := t.entry (t.poison fun a => if a ∈ t.pixels then ink (t.index a) else ambient a)

theorem frame (a : Nat) (gap : a ∉ t.pixels) (out : a < t.d ∨ t.d+8192 ≤ a) :
    (t.hostile ambient).data a = ambient a := by
  simp [hostile,entry,poison,write,show ¬ (t.d ≤ a ∧ a < t.d+8192) by omega,gap]

theorem legal : (contract t).pre (t.hostile ambient) := t.ready _

def output := sector 16 (t.render (t.hostile ambient).data)

theorem cell {k : Nat} (h : k ∈ sectors 16 t.d 8192) :
    ∃ j < 512, k = t.d/16+j := by
  have := t.aligned
  simp only [sectors,List.mem_range',Nat.one_mul] at h
  rw [if_neg (by decide),show (t.d+8192-1)/16+1-t.d/16 = 512 by omega] at h
  exact h

theorem raw (j : Nat) (hj : j < 4096) : (t.hostile ambient).data (t.addr j) = ink j := by
  have upper := t.row_end (y:=j/64) (by omega)
  have := t.apart
  have mem : t.addr j ∈ t.pixels := List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  simp only [hostile,entry,poison,write]
  rw [if_neg (by unfold addr; omega),if_pos mem,invert]

theorem value {j : Nat} (hj : j < 512) (i : Fin 16) :
    (t.output ambient (t.d/16+j) i).toNat =
      if i.val%2 = 0 then 16*(digit (8*j+i.val/2)+1) else 1 := by
  have := t.aligned
  have atByte : (t.d/16+j)*16+i.val = t.d+(16*j+i.val) := by omega
  rw [output,sector,atByte,render,write,if_pos (by omega),Nat.add_sub_cancel_left,answer]
  have e : (16*j+i.val)/2 = 8*j+i.val/2 := by omega
  have pixel := t.raw ambient (8*j+i.val/2) (by omega)
  unfold addr at pixel
  rw [e,pixel,ink,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  have := small (8*j+i.val/2)
  split
  · rw [show (16*j+i.val)%2 = 0 by omega]
    simp; omega
  · rw [show (16*j+i.val)%2 = 1 by omega]
    simp; omega

theorem separate {a b : Nat} (ha : a < 512) (hb : b < 512)
    (same : t.output ambient (t.d/16+a) = t.output ambient (t.d/16+b)) : a = b := by
  have letter (i : Fin 16) := (t.value ambient ha i).symm.trans
    ((congrArg BitVec.toNat (congrFun same i)).trans (t.value ambient hb i))
  have digits (k : Nat) (h : k < 8) : digit (8*a+k) = digit (8*b+k) := by
    have p := letter ⟨2*k,by omega⟩
    simp at p
    omega
  have label (k : Nat) (h : k < 512) :
      digit (8*k+0) + 8*digit (8*k+1) + 64*digit (8*k+2) = k := by
    simp [digit]
    rw [show (8*k+1)/64 = k/8 by omega,show (8*k+2)/512 = k/64 by omega,
      Nat.mod_eq_of_lt (show k/64 < 8 by omega)]
    have hi := Nat.mod_add_div (k/8) 8
    rw [Nat.div_div_eq_div_mul] at hi
    rw [Nat.add_assoc,show 64*(k/64) = 8*(8*(k/64)) by rw [← Nat.mul_assoc],
      ← Nat.mul_add,hi,Nat.mod_add_div]
  exact (label a ha).symm.trans (by rw [digits 0 (by decide),digits 1 (by decide),
    digits 2 (by decide),label b hb])

theorem missing {k : Nat} (mem : k ∈ sectors 16 t.d 8192) :
    ¬ t.stock (t.hostile ambient) (t.output ambient k) := by
  obtain ⟨j,hj,rfl⟩ := t.cell mem
  have outside (i : Fin 16) :
      let x := (t.output ambient (t.d/16+j) i).toNat
      x ≠ 0 ∧ x ≠ 255 ∧ (x < 17 ∨ 24 < x) := by
    rw [t.value ambient hj]
    have := small (8*j+i.val/2)
    split <;> omega
  rintro (⟨r,h⟩ | ⟨i,h|h|⟨a,ha,h⟩⟩)
  · exact (outside 0).1 (congrArg BitVec.toNat (h 0).symm)
  · exact (outside i).1 (congrArg BitVec.toNat h)
  · exact (outside i).2.1 (congrArg BitVec.toNat h)
  have out := outside i
  rw [← h] at out
  simp only [hostile,entry,poison,write] at out
  split at out
  · exact out.2.1 rfl
  rename_i gap
  rw [if_pos (ha.resolve_right gap)] at out
  simp only [ink,BitVec.toNat_ofNat] at out
  have := small (t.index a)
  omega

theorem rich :
    Inventory.Rich (sectors 16 t.d 8192) (t.stock (t.hostile ambient)) allChanged
      (sector 16 (t.hostile ambient).data) (t.output ambient) := by
  have change (k) (mem : k ∈ sectors 16 t.d 8192) :
      allChanged (sector 16 (t.hostile ambient).data k) (t.output ambient k) := by
    intro i eq
    have pos : t.d ≤ k*16+i.val ∧ k*16+i.val < t.d+8192 := by
      obtain ⟨j,hj,rfl⟩ := t.cell mem
      have := t.aligned
      omega
    exact t.missing ambient mem (.inr ⟨i,.inr (.inr ⟨_,.inr pos,eq⟩)⟩)
  refine ⟨?_,fun _ h => t.missing ambient h,fun k h e => change k h 0 (congrFun e 0),change⟩
  apply List.pairwise_map.mpr
  have nd : (sectors 16 t.d 8192).Nodup := List.nodup_range' 1 (by decide)
  apply nd.imp_of_mem
  intro a b ha hb ne same
  obtain ⟨i,hi,rfl⟩ := t.cell ha
  obtain ⟨j,hj,rfl⟩ := t.cell hb
  exact ne (congrArg _ (t.separate ambient hi hj same))

end Accelerando.Prep.Tract
