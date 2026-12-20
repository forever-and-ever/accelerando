import Accelerando.ISA.AArch64.Panel

namespace Accelerando.Dense
open AArch64 AArch64.Block AArch64.Panel

private def opcode : Logic → Nat
  | .xor => 0x6e201c00
  | .inter => 0x4e201c00
  | .union => 0x4ea01c00
  | .diff => 0x4e601c00

def text (op : Logic) : List Nat :=
  let mix := fun regs => opcode op + regs
  [0xad400420, 0xad440c22, 0xad481424, 0xad401c46, mix 0x060000,
   mix 0x070021, 0xad4c1c26, 0xad444450, mix 0x100042, mix 0x110063,
   0xad414430, 0xad484c52, mix 0x120084, mix 0x1300a5, 0xad454c32,
   0xad4c5454, mix 0x1400c6, mix 0x1500e7, 0xad495434, 0xad415c56,
   mix 0x160210, mix 0x170231, 0xad4d5c36, 0xad456458, mix 0x180252,
   mix 0x190273, 0xad426438, 0xad496c5a, mix 0x1a0294, mix 0x1b02b5,
   0xad466c3a, 0xad4d745c, mix 0x1c02d6, mix 0x1d02f7, 0xad4a743c,
   0xad427c5e, mix 0x1e0318, mix 0x1f0339, 0xad000400, 0xad4e0420,
   0xad467c5e, mix 0x1e035a, mix 0x1f037b, 0xad040c02, 0xad430c22,
   0xad4a7c5e, mix 0x1e039c, mix 0x1f03bd, 0xad081404, 0xad471424,
   0xad4e7c5e, mix 0x1e0000, mix 0x1f0021, 0xad0c1c06, 0xad4b1c26,
   0xad437c5e, mix 0x1e0042, mix 0x1f0063, 0xad014410, 0xad4f4430,
   0xad477c5e, mix 0x1e0084, mix 0x1f00a5, 0xad054c12, 0xad4b4c52,
   mix 0x1200c6, mix 0x1300e7, 0xad095414, 0xad4f5454, mix 0x140210,
   mix 0x150231, 0xad0d5c16, 0xad026418, 0xad066c1a, 0xad0a741c,
   0xad0e0400, 0xad030c02, 0xad071404, 0xad0b1c06, 0xad0f4410].flatMap le

def payload (op : Logic) := text op ++ end512 (text op).length
def image (op : Logic) (n : Nat) := le (0xd2800003 + 32*n) ++ payload op

def deck (op : Logic) := (open512 (payload op)).getD {}

/-- Traverse a four by four array of 32-byte pairs by column.
    The second stream lags by two pairs, stores by another eight. -/
def pair (f : Kind) (j : Nat) : List Panel.Name :=
  let i := 8*(j%4)+2*(j/4)
  [(f,i),(f,i+1)]

def wave (i : Nat) : List Panel.Name :=
  (if i < 16 then pair .left i else []) ++
  (if 2 ≤ i ∧ i < 18 then pair .right (i-2) ++ pair .mix (i-2) else []) ++
  (if 10 ≤ i then pair .write (i-10) else [])

def sweep := (List.range 26).flatMap wave

def expression (op : Logic) (i : Nat) : Panel.Expr :=
  .binary op (.read (false,i)) (.read (true,i))

def computes (op : Logic) (d : Deck) :=
  ∀ i : Fin 32, d.output.lookup i.val = some (expression op i.val)

instance (op : Logic) (d : Deck) : Decidable (computes op d) := by
  unfold computes; infer_instance

def correctDeck (op : Logic) :=
  (open512 (payload op)).isSome ∧ (deck op).order = sweep ∧ computes op (deck op)

instance (op : Logic) : Decidable (correctDeck op) := by unfold correctDeck; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem sectors (op : Logic) : correctDeck op := by
  cases op <;> decide +kernel

theorem decoded (op : Logic) {n : Nat} (lo : 0 < n) (hi : n < 65536) :
    decode512 (image op n) = some (n,deck op) := by
  rw [image,movz lo hi]
  have good := (sectors op).1
  unfold deck
  cases e : open512 (payload op) <;> simp [e] at good ⊢

/-- The same obligations apply to a supplied binary and to a generated one. -/
def Recognizes (op : Logic) (n : Nat) (code : List Nat) (d : Deck) :=
  decode512 code = some (n,d) ∧ d.order.Perm sweep ∧ computes op d

instance (op : Logic) (n : Nat) (code : List Nat) (d : Deck) :
    Decidable (Recognizes op n code d) := by unfold Recognizes; infer_instance

def scan (code : List Nat) := ((decode512 code).getD (0,{})).2

theorem reference (op : Logic) {n : Nat} (lo : 0 < n) (hi : n < 65536) :
    Recognizes op n (image op n) (deck op) :=
  ⟨decoded op lo hi,(sectors op).2.1 ▸ List.Perm.refl _,(sectors op).2.2⟩

theorem byte {op : Logic} {d : Deck} (ok : computes op d) (a : Bool → Nat → BitVec 8) (prior : Nat → BitVec 8)
    {i : Nat} (lt : i < 512) : d.run a prior i = eval op (a false i) (a true i) := by
  rw [Deck.run,ok ⟨i/16,by omega⟩]
  simp only [expression,Tape.Term.eval]
  rw [show 16*(i/16) + i%16 = i by omega]

end Accelerando.Dense
