import Accelerando.Results.Dense.Contract

namespace Accelerando.Dense
open AArch64.Block AArch64.Panel AArch64.AAPCS64 Mask

/-- Quotient out the dead caller-saved registers at a back edge.
    The deck checker starts with no live Q definitions at each entry. -/
structure Cursor where
  offset : Nat
  left : Nat
  bytes : Memory

def safe (r : Registers) (n : Nat) (c : Cursor) :=
  0 < c.left ∧ c.left < 2^64 ∧ c.offset + 512 ≤ 512*n ∧
    ∀ i ∈ [0,1,2], addr r i + c.offset + 512 ≤ 2^64

def step (r : Registers) (d : Deck) (c : Cursor) : Cursor :=
  let output := addr r 0 + c.offset
  let src := fun b i => c.bytes (addr r (if b then 2 else 1) + c.offset + i)
  let dst := fun i => c.bytes (output+i)
  ⟨c.offset+512,c.left-1,patch output 512 (d.run src dst) c.bytes⟩

def stop (c : Cursor) := c.left == 0

def inv (s : Entry) (f : Op) (n k : Nat) (c : Cursor) :=
  c.left = k ∧ c.offset + 512*k = 512*n ∧ c.bytes = written s f c.offset

private theorem fresh {s : Entry} {f : Op} {n k : Nat} {c : Cursor}
    (pre : valid (512*n) s.regs) (h : inv s f n (k+1) c)
    (b : Bool) {i : Nat} (lt : i < 512) :
    c.bytes (addr s.regs (if b then 2 else 1) + c.offset + i) =
      inputs s (b,c.offset+i) := by
  have sep := pre.2 (if b then 2 else 1) (by cases b <;> simp)
  have len := h.2.1
  rw [h.2.2,written,patch,if_neg (by unfold separated at sep; omega)]
  simp [inputs,Nat.add_assoc]

private theorem progress {s : Entry} {f : Logic} {n : Nat} {d : Deck} (ok : computes f d)
    (small : n < 65536)
    (pre : valid (512*n) s.regs) (k : Nat) (c : Cursor)
    (h : inv s (eval f) n (k+1) c) :
    safe s.regs n c ∧ inv s (eval f) n k (step s.regs d c) ∧
      (stop (step s.regs d c) = true ↔ k = 0) := by
  obtain ⟨left,pos,mem⟩ := h
  refine ⟨⟨by omega,by omega,by omega,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    have := (pre.1 i hi).2
    omega
  · simp [step,left]
  · simp only [step]; omega
  · funext j
    simp only [step,patch]
    split
    · next inside =>
      let i := j - (addr s.regs 0 + c.offset)
      have lt : i < 512 := by unfold i; omega
      rw [byte ok _ _ lt]
      change eval f (c.bytes (addr s.regs 1 + c.offset + i))
        (c.bytes (addr s.regs 2 + c.offset + i)) = _
      have read := fun b => fresh pre ⟨left,pos,mem⟩ b lt
      have a : c.bytes (addr s.regs 1 + c.offset + i) = inputs s (false,c.offset+i) :=
        read false
      have b : c.bytes (addr s.regs 2 + c.offset + i) = inputs s (true,c.offset+i) :=
        read true
      rw [a,b,written,patch,if_pos (by omega),atByte]
      rw [show j - addr s.regs 0 = c.offset + i by unfold i; omega]
    next outside =>
      rw [mem]
      simp only [written,patch]
      split <;> split <;> first | rfl | omega
  · simp [stop,step,left]

theorem counted {s : Entry} {n : Nat} {f : Logic} {d : Deck}
    (ok : computes f d) (lo : 0 < n) (hi : n < 65536)
    (pre : valid (512*n) s.regs) :
    ∃ c, ISA.Loop (safe s.regs n) (step s.regs d) stop
      ⟨0,n,s.data⟩ n c ∧ c.bytes = written s (eval f) (512*n) := by
  have base : inv s (eval f) n n ⟨0,n,s.data⟩ := by
    refine ⟨rfl,Nat.zero_add _,?_⟩
    funext i
    simp [written,patch]; omega
  obtain ⟨c,ran,_,pos,h⟩ := ISA.Loop.countdown _ (progress ok hi pre) lo base
  simp only [Nat.mul_zero,Nat.add_zero] at pos
  exact ⟨c,ran,by rw [h,pos]⟩

end Accelerando.Dense
