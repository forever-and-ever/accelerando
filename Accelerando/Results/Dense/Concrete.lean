import Accelerando.ISA.AArch64.Sectors
import Accelerando.Results.Dense.Execution

namespace Accelerando.Dense
open AArch64.Block AArch64.Panel AArch64.AAPCS64 Mask

/-- MOVZ X3. No register receives a promised exit value. -/
def boot (s : Entry) (n : Nat) : Entry :=
  {s with regs := {s.regs with x := fun j => if j = 3 then BitVec.ofNat 64 n else s.regs.x j}}

/-- One panel, three independent ADDs, and SUBS. Only the Z flag
    survives to a consumer, represented by the test on X3. -/
def advance (code : Groups) (s : Entry) : Entry :=
  let file := execute (addr s.regs) code ⟨s.data,s.regs.v⟩
  let next := fun j => if j < 3 then s.regs.x j + 512
    else if j = 3 then s.regs.x j - 1 else s.regs.x j
  ⟨{s.regs with x := next, v := file.q},file.mem⟩

def finished (s : Entry) := addr s.regs 3 == 0

def permitted (r : Registers) (n : Nat) (code : Groups) (s : Entry) :=
  (∀ i ∈ [0,1,2], addr r i ≤ addr s.regs i ∧ addr s.regs i + 512 ≤ addr r i + 512*n) ∧
  ∀ op ∈ code.flatten, legal (addr s.regs) 32 op

structure Shadow (r : Registers) (c : Cursor) (s : Entry) : Prop where
  data : s.data = c.bytes
  aligned : c.offset % 16 = 0
  count : addr s.regs 3 = c.left
  pointers : ∀ i ∈ [0,1,2], s.regs.x i = BitVec.ofNat 64 (addr r i + c.offset)
  kept : abi.expect s.regs = abi.expect r

private theorem init (s : Entry) {n : Nat} (hi : n < 65536) :
    Shadow s.regs ⟨0,n,s.data⟩ (boot s n) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · intro i hi
    have : i ≠ 3 := by simp at hi; omega
    simp [boot,this,addr]
  simp [boot,abi,view]
  funext i
  rw [if_neg (by omega)]

private theorem pcs {code : Groups} {s : Entry}
    (kept : ∀ r, 8 ≤ r → r < 16 →
      (execute (addr s.regs) code ⟨s.data,s.regs.v⟩).q r = s.regs.v r) :
    abi.expect (advance code s).regs = abi.expect s.regs := by
  simp [advance,abi,view]
  constructor
  · funext i
    rw [if_neg (by omega),if_neg (by omega)]
  funext i j
  rw [kept _ (by omega) (by omega)]

private theorem lift {r : Registers} {n : Nat} {code : Groups} {d : Deck}
    (pre : valid (512*n) r) (parsed : summarize 32 code = some d)
    (c : Cursor) (s : Entry) (ok : safe r n c) (pair : Shadow r c s) :
    permitted r n code s ∧ Shadow r (step r d c) (advance code s) ∧
    stop (step r d c) = finished (advance code s) := by
  obtain ⟨nz,hi,span,room⟩ := ok
  have ptr (i : Nat) (h : i ∈ [0,1,2]) : addr s.regs i = addr r i + c.offset := by
    unfold addr
    rw [pair.pointers _ h,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := room i h; omega)
  have reg : Region (addr s.regs) 32 := by
    constructor
    · intro i h
      rw [ptr _ h]
      have := pair.aligned
      have := (pre.1 _ h).1
      have := room _ h
      omega
    intro i h
    have := pre.2 _ h
    rw [ptr _ (by simp),ptr _ (by simp at h ⊢; omega)]
    unfold separated at this
    omega
  obtain ⟨valid,data,preserve⟩ := AArch64.Panel.sound parsed reg ⟨s.data,s.regs.v⟩
  have dec : addr (advance code s).regs 3 = c.left-1 := by
    change (s.regs.x 3 - 1).toNat = _
    have cnt := pair.count
    unfold addr at cnt
    rw [BitVec.toNat_sub,cnt,show (1 : BitVec 64).toNat = 1 by decide]
    omega
  refine ⟨⟨?_,valid⟩,⟨?_,?_,dec,?_,(pcs preserve).trans pair.kept⟩,?_⟩
  · intro i h
    rw [ptr _ h]
    omega
  · change (execute _ _ _).mem = _
    rw [data]
    change render (addr s.regs) 32 s.data d = _
    simp only [step,render,pair.data,ptr 0 (by simp)]
    have src (b : Bool) : addr s.regs (if b then 2 else 1) =
        addr r (if b then 2 else 1) + c.offset := ptr _ (by cases b <;> simp)
    have eq : original (addr s.regs) c.bytes = fun b i =>
        c.bytes (addr r (if b then 2 else 1) + c.offset + i) := by
      funext b i; rw [original,src]
    rw [eq]
    rfl
  · have := pair.aligned; simp only [step]; omega
  · intro i h
    have lt : i < 3 := by simp at h; omega
    simp only [advance,if_pos lt,pair.pointers _ h,step,← Nat.add_assoc]
    rw [BitVec.ofNat_add (addr r i + c.offset) 512]
    rfl
  simp only [stop,step,finished,dec]

variable {T : Type} (record : Registers → Nat → Deck → T)

def routine (code : List Nat) : Behavior Entry T :=
  .graph fun s t tr => ∃ n ins d steps u, unpack code = some (n,ins) ∧
    summarize 32 ins = some d ∧
    ISA.Loop (permitted s.regs n ins) (advance ins) finished (boot s n) steps u ∧
    t = ⟨resume u.regs,u.data⟩ ∧ tr = record s.regs steps d

variable {f : Logic} {n : Nat} {code : List Nat} {d : Deck}

private theorem canonical {s : Entry} (matchCode : Recognizes f n code d)
    (lo : 0 < n) (hi : n < 65536)
    (pre : valid (512*n) s.regs) :
    ∃ t, (routine record code).returns s t (record s.regs n d) ∧
      (contract (512*n) (eval f)).post s t ∧
      ∀ u tr, (routine record code).returns s u tr →
        t = u ∧ record s.regs n d = tr := by
  obtain ⟨ins,code,parsed⟩ := raw matchCode.1
  obtain ⟨c,steps,bytes⟩ := counted matchCode.2.2 lo hi pre
  obtain ⟨v,ran,rel⟩ := steps.simulate (Shadow s.regs) (lift pre parsed) (init s hi)
  refine ⟨⟨resume v.regs,v.data⟩,⟨_,_,_,_,_,code,parsed,ran,rfl,rfl⟩,
    ⟨rel.kept,rel.data.trans bytes⟩,?_⟩
  rintro _ _ ⟨k,body,d,m,w,read,analyzed,exec,rfl,rfl⟩
  rw [code] at read
  cases read
  rw [parsed] at analyzed
  cases analyzed
  obtain ⟨rfl,rfl⟩ := ran.unique exec
  exact ⟨rfl,rfl⟩

theorem emitted {s t : Entry} {tr : T} (matchCode : Recognizes f n code d) (lo : 0 < n)
    (hi : n < 65536) (pre : valid (512*n) s.regs)
    (ran : (routine record code).returns s t tr) :
    tr = record s.regs n d := by
  obtain ⟨_,_,_,only⟩ := canonical record matchCode lo hi pre
  exact (only _ _ ran).2.symm

theorem correct (matchCode : Recognizes f n code d) (lo : 0 < n) (hi : n < 65536) :
    Implements (routine record code) (contract (512*n) (eval f)) := by
  apply Behavior.graph_implements
  intro s pre
  obtain ⟨t,h⟩ := canonical record matchCode lo hi (s := s) pre.2
  exact ⟨t,_,h⟩

end Accelerando.Dense
