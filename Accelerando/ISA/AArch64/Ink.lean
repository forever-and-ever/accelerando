import Accelerando.ISA.AArch64.Stencil
import Accelerando.ISA.AArch64.Tile
import Accelerando.Specs.Words

namespace Accelerando.AArch64.Stencil
open AAPCS64

/-- P0 and P1 track prefix lengths until a compare can leave a
    non-prefix mask. The projected state then forbids reuse of that
    predicate without initialization. Only C and Z are consulted. -/
structure File where
  x : Nat → Word
  v : Nat → Memory
  active : Nat → Option Nat
  carry : Bool
  z : Bool

def initial (r : Registers) : File :=
  ⟨r.x,r.v,fun _ => none,false,false⟩

def returned (r : Registers) (s : File) : Registers :=
  {r with x := s.x, v := s.v, pc := s.x 30}

def File.num (s : File) (i : Nat) := (s.x i).toNat

def File.setX (s : File) (d : Nat) (a : Word) :=
  {s with x := fun j => if j = d then a else s.x j}

def File.setV (s : File) (d : Nat) (a : Memory) :=
  {s with v := fun j => if j = d then a else s.v j}

def File.setP (s : File) (d : Nat) (a : Option Nat) :=
  {s with active := fun j => if j = d then a else s.active j}

def mask : Word := 0x8080808080808080

def qload (m : Memory) (a n : Nat) : Memory :=
  fun i => if i < n then m (a+i) else 0

def dload (m : Memory) (a : Nat) : Word := Words.pack fun i => m (a+i.val)

def nonnegative (v : Memory) := (List.range 16).all fun i => (v i).toNat < 128

def step (mem : Memory) (s : File) : Insn → File
  | .align d n => s.setX d (BitVec.ofNat 64 (s.num n / 16 * 16))
  | .nibble d n => s.setX d (BitVec.ofNat 64 (s.num n % 16))
  | .high d n => s.setX d (s.x n &&& mask)
  | .plus d n m => s.setX d (BitVec.ofNat 64 (s.num n + s.num m))
  | .minus d n m => s.setX d (BitVec.ofNat 64 (2^64 + s.num n - s.num m))
  | .add d n i => s.setX d (BitVec.ofNat 64 (s.num n + i))
  | .sub d n i => s.setX d (BitVec.ofNat 64 (2^64 + s.num n - i))
  | .subs d n i =>
      let v := BitVec.ofNat 64 (2^64 + s.num n - i)
      {s.setX d v with carry := decide (i ≤ s.num n), z := v == 0}
  | .zero d => s.setX d 0
  | .orX d n m => s.setX d (s.x n ||| s.x m)
  | .orV d n m => s.setV d (fun i => s.v n i ||| s.v m i)
  | .whilelo p m =>
      let count := min 16 (s.num m)
      {s.setP p (some count) with carry := decide (count < 16), z := count == 0}
  | .ld1b d p n => s.setV d (qload mem (s.num n) ((s.active p).getD 0))
  | .ldr d n off => s.setV d (qload mem (s.num n + 16*off) 16)
  | .ldp d e n off =>
      let a := s.num n + 8*off
      (s.setX d (dload mem a)).setX e (dload mem (a+8))
  | .vl16 => s.setP 0 (some 16)
  | .negative =>
      {s.setP 0 none with z := nonnegative (s.v 0), carry := decide ((s.v 0 15).toNat < 128)}
  | .test => {s with z := s.z && s.x 2 == 0, carry := s.z}
  | .result => s.setX 0 (if s.z then 1 else 0)
  | .again _ | .skip .. | .ret => s

def Insn.next (s : File) (pc : Nat) : Insn → Nat
  | .again dist => if s.carry then pc-dist else pc+1
  | .skip n i dist => if s.num n / 2^i % 2 = 0 then pc+dist else pc+1
  | _ => pc+1

def inside (p n a len : Nat) :=
  p ≤ a ∧ a+len ≤ p+n ∧ 0 < len ∧ a%16+len ≤ 16

def permits (p len : Nat) (s : File) : Insn → Prop
  | .ld1b _ k n => ∃ count, s.active k = some count ∧ inside p len (s.num n) count
  | .ldr _ n i => inside p len (s.num n + 16*i) 16
  | .ldp _ _ n i => inside p len (s.num n + 8*i) 16
  | .negative => s.active 0 = some 16
  | _ => True

def execute (mem : Memory) (s : File) (path : List Insn) := path.foldl (step mem) s

def Safe (mem : Memory) (p n : Nat) (s : File) : List Insn → Prop
  | [] => True
  | i::is => permits p n s i ∧ Safe mem p n (step mem s i) is

/-- Program counters are word indices relative to the entry.
    Ordinary steps, including untaken branches, fetch at pc+1. -/
inductive Path (image : List Insn) (mem : Memory) (p n : Nat) :
    Nat → File → List Insn → Nat → File → Prop where
  | nil (pc s) : Path image mem p n pc s [] pc s
  | cons {pc s i is last t} (atPc : image[pc]? = some i) (live : i ≠ .ret)
      (valid : permits p n s i)
      (tail : Path image mem p n (i.next s pc) (step mem s i) is last t) :
      Path image mem p n pc s (i::is) last t

def Runs (image : List Insn) (mem : Memory) (p n : Nat) (s : File)
    (trace : List Insn) (t : File) :=
  ∃ path last, Path image mem p n 0 s path last t ∧
    image[last]? = some .ret ∧ trace = path ++ [.ret]

variable {mem : Memory} {p n pc j k : Nat} {s t u : File} {image path front back : List Insn}

theorem Path.thenDo (a : Path image mem p n pc s front j t) (b : Path image mem p n j t back k u) :
    Path image mem p n pc s (front ++ back) k u := by
  induction a with
  | nil => exact b
  | cons atPc live valid _ ih => exact .cons atPc live valid (ih b)

theorem Path.one {i : Insn} (fetch : image[pc]? = some i)
    (live : i ≠ .ret) (valid : permits p n s i) :
    Path image mem p n pc s [i] (i.next s pc) (step mem s i) :=
  .cons fetch live valid (.nil ..)

private theorem Path.unique (a : Path image mem p n pc s front j t)
    (b : Path image mem p n pc s back k u)
    (first : image[j]? = some .ret) (second : image[k]? = some .ret) :
    front = back ∧ t = u := by
  induction a generalizing back with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,rfl⟩
    | cons fetch live => exact absurd (Option.some.inj (fetch.symm.trans first)) live
  | cons fetch live valid tail ih =>
    cases b with
    | nil => exact absurd (Option.some.inj (fetch.symm.trans second)) live
    | cons fetch' _ _ rest =>
      cases Option.some.inj (fetch.symm.trans fetch')
      obtain ⟨rfl,rfl⟩ := ih rest first
      exact ⟨rfl,rfl⟩

theorem Runs.unique (a : Runs image mem p n s front t) (b : Runs image mem p n s back u) :
    front = back ∧ t = u := by
  obtain ⟨_,_,x,r,rfl⟩ := a
  obtain ⟨_,_,y,w,rfl⟩ := b
  obtain ⟨rfl,rfl⟩ := x.unique y r w
  exact ⟨rfl,rfl⟩

def straight : Insn → Bool
  | .again _ | .skip .. | .ret => false
  | _ => true

def Linear (image : List Insn) (pc : Nat) (path : List Insn) :=
  path.all straight ∧ (image.drop pc).take path.length = path

instance : Decidable (Linear image pc path) := by unfold Linear; infer_instance

theorem Linear.run (line : Linear image pc path) (safe : Safe mem p n s path) :
    Path image mem p n pc s path (pc+path.length) (execute mem s path) := by
  induction path generalizing pc s with
  | nil => exact .nil ..
  | cons i path ih =>
    obtain ⟨linear,fetch⟩ := line
    rw [List.all_cons,Bool.and_eq_true_iff] at linear
    have yes : i ≠ .ret ∧ i.next s pc = pc+1 := by
      cases i <;> simp [straight,Insn.next] at linear ⊢
    have ⟨here,after⟩ : image[pc]? = some i ∧ Linear image (pc+1) path := by
      rw [← List.head?_drop]
      refine ⟨?_,linear.2,?_⟩
      · cases e : image.drop pc <;> simp [e] at fetch ⊢
        exact fetch.1
      rw [← List.tail_drop]
      cases e : image.drop pc <;> simp [e] at fetch ⊢
      exact fetch.2
    apply Path.cons here yes.1 safe.1
    rw [yes.2,List.length_cons,show pc+(path.length+1)=pc+1+path.length by omega]
    exact ih after safe.2

end Accelerando.AArch64.Stencil
