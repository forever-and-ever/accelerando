import Accelerando.Results.Json.Bound
import Accelerando.Results.Json.Image
import Accelerando.Results.Json.Lanes

namespace Accelerando.Json
open ISA.Lanes X86.Block X86.SysV Slice

def input (s : Entry) : Region := ⟨s.data,base s,base s + size s⟩
def machine (s : Entry) := step image cuts (input s)

def Saved (s : Entry) (c : CPU) :=
  ∀ j, j ≠ 0 → j ≠ 2 → j ≠ 6 → c.g j = s.regs.gpr j

structure Ready (s : Entry) (p lastStart : Nat) (c : CPU) : Prop where
  saved : Saved s c
  cursor : (c.g 0).toNat = p
  last : (c.g 6).toNat = lastStart
  lut : c.v 0 = table
  threshold : c.v 1 = bias

abbrev Live (s : Entry) (p : Nat) := Ready s p (size s-32)

variable {s : Entry} {p limit : Nat} {c : CPU}

theorem prime (s : Entry) :
    ∃ c, machine s 0 (initial s.regs) = some (if size s < 32 then 100 else 42,c,[]) ∧
      Ready s 0 (c.g 6).toNat c ∧ c.g 6 = s.regs.gpr 6 - 32 := by
  let r := initial s.regs
  let pre := vector (vector (put r 0 0x00003d0003000000) 0 (move 8 0x00003d0003000000)) 0 table
  let next := vector (vector (put pre 0 31) 1 (move 4 31)) 1 bias
  let zero := low next 0 ^^^ low next 0
  let a := {put next 0 (zero.setWidth 64) with zero := (zero == 0), carry := some false}
  refine ⟨arithmetic a 6 true 32,?_,⟨?_,?_,rfl,rfl,rfl⟩,rfl⟩
  · rw [machine,step,setup]
    change some (if decide (size s < 32) = true then 100 else 42,arithmetic a 6 true 32,[]) = _
    simp only [decide_eq_true_eq]
  · intro j j0 _ j6
    simp [arithmetic,put,vector,pre,next,a,r,initial,j0,j6]
  · change (zero.setWidth 64).toNat = 0
    simp [zero]

theorem live (h : Ready s 0 (c.g 6).toNat c) (si : c.g 6 = s.regs.gpr 6 - 32)
    (fits : 32 ≤ size s) (ok : legal s) : Live s 0 c := by
  have hi := ok.1
  refine ⟨h.saved,h.cursor,?_,h.lut,h.threshold⟩
  rw [si,BitVec.toNat_sub]
  change (2^64 - 32 + size s) % 2^64 = size s - 32
  omega

private theorem plus32 (h : Live s p c) (fits : p+32 ≤ size s)
    (ok : legal s) : (c.g 0 + 32).toNat = p + 32 := by
  rw [BitVec.toNat_add,h.cursor]
  exact Nat.mod_eq_of_lt (show p+32 < 2^64 by have := ok.1; omega)

private theorem load (h : Live s p c) (fits : p+32 ≤ size s) (ok : legal s) :
    issue (input s) c (.load 2 7 0 1) =
      some (vector c 2 (read32 s.data (base s+p)),[base s+p]) := by
  have high := ok.2.1
  have addr : address c 7 0 1 = base s+p := by
    change (c.g 7 + c.g 0 * 1#64).toNat = _
    rw [BitVec.mul_one,BitVec.toNat_add,h.cursor,h.saved 7 (by decide) (by decide) (by decide)]
    exact Nat.mod_eq_of_lt (show base s+p < 2^64 by omega)
  simp [issue,guard,addr,input,show base s + p + 32 ≤ base s + size s by omega,
    show base s + p + 32 ≤ 2^64 by omega]

theorem loadFull (h : Live s p c) (fits : p+32 ≤ size s) (ok : legal s) :
    ∃ t, machine s 42 c = some (47,t,[base s+p]) ∧ Live s p t ∧
      t.v 2 = readBytes s.data (base s+p) 32 := by
  refine ⟨vector c 2 (read32 s.data (base s+p)),?_,
    ⟨h.saved,h.cursor,h.last,h.lut,h.threshold⟩,rfl⟩
  rw [machine,step,readFull]
  simp only [perform,load h fits ok,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem restore (h : Ready s 0 limit c) (si : c.g 6 = s.regs.gpr 6 - 32) :
    ∃ t, machine s 100 c = some (if size s = 0 then 128 else 106,t,[]) ∧
      Ready s 0 (size s) t := by
  let t := arithmetic c 6 false 32
  have back : c.g 6 + 32 = s.regs.gpr 6 := by rw [si,BitVec.sub_add_cancel]
  refine ⟨t,?_,?_,h.cursor,?_,h.lut,h.threshold⟩
  · have empty : t.zero = true ↔ size s = 0 := by
      change (c.g 6 + 32 == 0) = true ↔ _
      rw [beq_iff_eq,back,← BitVec.toNat_inj]
      rfl
    simp only [← empty]
    rw [machine,step,restoreLength]; rfl
  · intro j j0 j2 j6
    simpa [t,arithmetic,put,j6] using h.saved j j0 j2 j6
  · change (c.g 6 + 32).toNat = size s
    rw [back]; rfl

theorem loadShort (h : Ready s 0 (size s) c) (ok : legal s) (pos : 0 < size s)
    (fits : size s < 32) :
    ∃ t, machine s 106 c = some (47,t,[base s]) ∧ Ready s 0 (size s) t ∧
      t.v 2 = readBytes s.data (base s+0) (size s) := by
  let v := maskedState c 2 6 1 2 (readBytes s.data (base s) (size s))
  refine ⟨v,?_,⟨?_,h.cursor,h.last,h.lut,h.threshold⟩,rfl⟩
  · have addr : (c.g 7).toNat = base s := by
      rw [h.saved 7 (by decide) (by decide) (by decide)]; rfl
    have paid := maskedPrefix (mem := input s) (tmp := 2) (k := 1) (dst := 2)
      (by decide) (by decide) addr h.last (Nat.le_of_lt fits) (Nat.le_refl _)
      (Nat.le_of_lt ok.2.1)
    rw [if_neg (Nat.ne_of_gt pos)] at paid
    rw [machine,step,readPrefix]
    simp only [prefixOps] at paid
    simp only [Option.bind_eq_bind,Option.bind_some,paid]
    rfl
  · intro j j0 j2 j6
    simpa [v,maskedState,vector,predicate,setMask,cut,put,j2] using h.saved j j0 j2 j6

theorem inspect {n : Nat} (h : Ready s p limit c)
    (loaded : c.v 2 = readBytes s.data (base s+p) n) (fits : n ≤ 32) :
    ∃ t, machine s 47 c = some
      (if Scan.first Scan.escape (base s+p) n s.data < 32 then 86 else 68,t,[]) ∧
      Ready s p limit t ∧ firstSet (low t 2) = Scan.first Scan.escape (base s+p) n s.data := by
  let bytes := c.v 2
  let delta := saturate bytes (c.v 1)
  let result := equal (shuffle (c.v 0) delta) delta
  let bits := signs result
  let d := vector c 2 delta
  let v := vector (vector d 3 (shuffle (c.v 0) delta)) 3 result
  let u := put v 2 (bits.setWidth 64)
  let t := {u with zero := ((low u 2 &&& low u 2) == 0), carry := some false}
  have lowBits : low u 2 = bits := by
    change (bits.setWidth 64).setWidth 32 = bits
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  have pos : firstSet (low t 2) = Scan.first Scan.escape (base s+p) n s.data := by
    change firstSet (low u 2) = _
    rw [lowBits]
    unfold bits result delta
    unfold bytes
    rw [h.lut,h.threshold,loaded]
    exact locate _ _ fits
  refine ⟨t,?_,⟨?_,h.cursor,h.last,h.lut,h.threshold⟩,pos⟩
  · have next : dest t (.test false 86 68) =
        some (if Scan.first Scan.escape (base s+p) n s.data < 32 then 86 else 68) := by
      have bound := (Scan.least Scan.escape (base s+p) n s.data).bound
      change firstSet (low u 2) = _ at pos
      have iff : t.zero = true ↔ Scan.first Scan.escape (base s+p) n s.data = 32 := by
        change ((low u 2 &&& low u 2) == 0) = true ↔ _
        rw [BitVec.and_self,beq_iff_eq,all_clear,pos]
      unfold dest
      cases h : t.zero <;> simp only [h] at iff <;> simp at iff ⊢ <;> omega
    rw [machine,step,inspectBlock]
    change (dest t (.test false 86 68)).bind (fun pc => some (pc,t,[])) = _
    rw [next]; rfl
  · intro j j0 j2 j6
    simpa [t,u,put,v,d,vector,j2] using h.saved j j0 j2 j6

theorem compareLast (h : Live s p c) (fits : p+32 ≤ size s) :
    ∃ t, machine s 68 c = some (if p+32 = size s then 94 else 73,t,[]) ∧ Live s p t := by
  let t := {c with zero := (c.g 0 == c.g 6), carry := some (decide ((c.g 0).toNat < (c.g 6).toNat))}
  have done : t.zero = true ↔ p+32 = size s := by
    change (c.g 0 == c.g 6) = true ↔ _
    rw [beq_iff_eq,← BitVec.toNat_inj,h.cursor,h.last]
    omega
  refine ⟨t,?_,h.saved,h.cursor,h.last,h.lut,h.threshold⟩
  simp only [← done]
  rw [machine,step,edge]; rfl

theorem increment (h : Live s p c) (fits : p+32 ≤ size s) (ok : legal s) :
    ∃ t, machine s 73 c = some (42,t,[]) ∧ Live s (min (p+32) (size s-32)) t := by
  let a := arithmetic c 0 false 32
  let below := decide ((a.g 6).toNat < (a.g 0).toNat)
  let b := {a with zero := (a.g 6 == a.g 0),carry := some below}
  let t := if below then put b 0 (a.g 6) else b
  have ax : (a.g 0).toNat = p+32 := plus32 h fits ok
  have si : (a.g 6).toNat = size s-32 := h.last
  refine ⟨t,?_,?_,?_,?_,?_,?_⟩
  · rw [machine,step,advance]; rfl
  · intro j j0 j2 j6
    unfold t
    split <;> simpa [put,b,a,arithmetic,j0] using h.saved j j0 j2 j6
  · unfold t below
    rw [si,ax]
    split <;> rename_i cond <;> simp at cond
    · change (a.g 6).toNat = _
      rw [si]; omega
    · change (a.g 0).toNat = _
      rw [ax]; omega
  · unfold t; split <;> exact si
  · unfold t; split <;> exact h.lut
  · unfold t; split <;> exact h.threshold

theorem stopHit (h : Ready s p limit c) (fits : p ≤ size s) (ok : legal s)
    (nz : firstSet (low c 2) < 32) :
    ∃ t, machine s 86 c = some (128,t,[]) ∧ Saved s t ∧
      (t.g 0).toNat = p + firstSet (low c 2) := by
  let k := firstSet (low c 2)
  let u := {put c 2 (BitVec.ofNat 64 k) with zero := false,carry := none}
  have hit : issue (input s) c (.bsf32 2 2) = some (u,[]) := by
    have nonzero : low c 2 ≠ 0#32 := fun eq => Nat.ne_of_lt nz ((all_clear _).mp eq)
    simp [issue,guard,nonzero,u,k]
  refine ⟨arithmetic u 0 false (u.g 2),?_,?_,?_⟩
  · rw [machine,step,found]
    simp only [perform,hit,Option.bind_eq_bind,Option.bind_some]
    rfl
  · intro j j0 j2 j6
    simpa [arithmetic,u,put,j0,j2] using h.saved j j0 j2 j6
  · change (c.g 0 + BitVec.ofNat 64 k).toNat = _
    have small : k < 32 := nz
    rw [BitVec.toNat_add,h.cursor,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega)]
    exact Nat.mod_eq_of_lt (by have := ok.1; omega)

theorem stopMiss (h : Live s p c) (last : p+32 = size s) (ok : legal s) :
    ∃ t, machine s 94 c = some (128,t,[]) ∧ Saved s t ∧ (t.g 0).toNat = size s := by
  refine ⟨arithmetic c 0 false 32,?_,?_,(plus32 h (Nat.le_of_eq last) ok).trans last⟩
  · rw [machine,step,absent]; rfl
  intro j j0 j2 j6
  simpa [arithmetic,put,j0] using h.saved j j0 j2 j6

end Accelerando.Json
