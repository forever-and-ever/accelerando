import Accelerando.ISA.Lanes
import Accelerando.ISA.Path
import Accelerando.ISA.X86.Block
import Accelerando.ISA.X86.Calling

namespace Accelerando.X86.Block
open ISA Lanes SysV

/-- GPRs wrap at 64 bits. 32-bit writes zero-extend. Only ZF
    and CF have consumers in this vocabulary; reject undefined CF. -/
structure CPU where
  g : Nat → Word
  v : Nat → Vector
  zero : Bool
  carry : Option Bool
  pred : Nat → Option (BitVec 32)

def initial (r : Registers) : CPU := ⟨r.gpr,r.ymm,r.zero,none,fun _ => none⟩

def commit (r : Registers) (s : CPU) : Registers :=
  {r with gpr := s.g, ymm := s.v, zero := s.zero}

def put (s : CPU) (dst : Nat) (x : Word) :=
  {s with g := fun k => if k = dst then x else s.g k}

def vector (s : CPU) (dst : Nat) (x : Vector) :=
  {s with v := fun k => if k = dst then x else s.v k}

def low (s : CPU) (src : Nat) := (s.g src).setWidth 32

def move (bytes : Nat) (x : Word) : Vector :=
  fun i => if i < bytes then x.extractLsb' (8*i) 8 else 0

/-- VPSHUFB uses the low nibble inside each 128-bit lane. The high
    control bit zeros a byte rather than indexing the other half. -/
def shuffle (table control : Vector) : Vector := fun j =>
  let k := (control j).toNat
  if k < 128 then table (j / 16 * 16 + k % 16) else 0

def signs (v : Vector) := pack 32 fun j => (v j).getLsbD 7

def arithmetic (s : CPU) (dst : Nat) (sub : Bool) (y : Word) : CPU :=
  let x := s.g dst
  let z := if sub then x-y else x+y
  let c := if sub then x.toNat < y.toNat else z.toNat < x.toNat
  {put s dst z with zero := (z == 0), carry := some (decide c)}

structure Region where
  bytes : Memory
  first : Nat
  limit : Nat

def address (s : CPU) (base index scale : Nat) :=
  (s.g base + s.g index * BitVec.ofNat 64 scale).toNat

def readBytes (mem : Memory) (a width : Nat) : Vector :=
  fun j => if j < width then mem (a+j) else 0

def read32 (mem : Memory) (a : Nat) := readBytes mem a 32

def lowMask (n : Nat) : BitVec 32 := BitVec.ofNat 32 (2^n-1)

def active (mask : BitVec 32) := (mask.toNat+1).log2

theorem active_mask {n : Nat} (le : n ≤ 32) : active (lowMask n) = n := by
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) le
  have pos := Nat.pow_pos (n := n) (by decide : 0 < 2)
  unfold active lowMask
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.sub_add_cancel pos,Nat.log2_two_pow]

def cut (s : CPU) (d a i : Nat) :=
  let n := (s.g i).toNat % 256
  let value := low s a &&& lowMask (min n 32)
  {put s d (value.setWidth 64) with zero := (value == 0), carry := some (decide (32 ≤ n))}

def setMask (s : CPU) (d : Nat) (x : BitVec 32) :=
  {s with pred := fun k => if k = d then some x else s.pred k}

def predicate (s : CPU) (d a : Nat) := setMask s d (low s a)

/-- The masked form supports low prefixes including the empty prefix. Reject other
    masks rather than logging a discontiguous read as one window. -/
def issue (mem : Region) (s : CPU) : Op → Option (CPU × List Nat)
  | .imm d x => some (put s d (BitVec.ofNat 64 x),[])
  | .move n d a => some (vector s d (move n (s.g a)),[])
  | .broadcast n d a => some (vector s d (splat n (s.v a)),[])
  | .broadcastGPR n d a => some (vector s d (splat n (move (max n 4) (s.g a))),[])
  | .load d b i scale => do
    let a := address s b i scale
    guard (mem.first ≤ a && a+32 ≤ mem.limit && a+32 ≤ 2^64)
    return (vector s d (read32 mem.bytes a),[a])
  | .cut32 d a i => some (cut s d a i,[])
  | .predicate d a => some (predicate s d a,[])
  | .fromPredicate d a => do
    let mask ← s.pred a
    return (put s d (mask.setWidth 64),[])
  | .compareBytes d a b =>
    some (setMask s d (signs (equal (s.v a) (s.v b))),[])
  | .masked d b k => do
    let mask ← s.pred k
    let n := active mask
    let a := (s.g b).toNat
    guard (n ≤ 32 && mask = lowMask n)
    if n = 0 then return (vector s d (readBytes mem.bytes a 0),[])
    guard (mem.first ≤ a && a+n ≤ mem.limit && a+n ≤ 2^64)
    return (vector s d (readBytes mem.bytes a n),[a])
  | .subs d a b => some (vector s d (saturate (s.v a) (s.v b)),[])
  | .equal d a b => some (vector s d (equal (s.v a) (s.v b)),[])
  | .shuffle d a b => some (vector s d (shuffle (s.v a) (s.v b)),[])
  | .mask d a => some (put s d ((signs (s.v a)).setWidth 64),[])
  | .xor32 d a =>
    let v := low s d ^^^ low s a
    some ({put s d (v.setWidth 64) with zero := (v == 0), carry := some false},[])
  | .test32 a b =>
    some ({s with zero := ((low s a &&& low s b) == 0), carry := some false},[])
  | .cmp a b =>
    some ({s with zero := (s.g a == s.g b), carry := some (decide ((s.g a).toNat < (s.g b).toNat))},[])
  | .bsf32 d a => do
    let x := low s a
    guard (x ≠ 0)
    return ({put s d (BitVec.ofNat 64 (firstSet x)) with zero := false, carry := none},[])
  | .plus d a => some (arithmetic s d false (s.g a),[])
  | .adjust d sub k => some (arithmetic s d sub (BitVec.ofNat 64 k),[])
  | .below d a => do
    let below ← s.carry
    return (if below then put s d (s.g a) else s,[])

def perform (mem : Region) (s : CPU) : List Op → Option (CPU × List Nat)
  | [] => some (s,[])
  | op::ops => do
    let (next,reads) ← issue mem s op
    let (last,tail) ← perform mem next ops
    return (last,reads ++ tail)

theorem perform_append {mem : Region} {s t u : CPU} {a b : List Op} {x y : List Nat}
    (left : perform mem s a = some (t,x)) (right : perform mem t b = some (u,y)) :
    perform mem s (a ++ b) = some (u,x ++ y) := by
  induction a generalizing s x with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj left)
    exact right
  | cons op a ih =>
    cases h : issue mem s op with
    | none => simp [perform,h] at left
    | some z =>
      obtain ⟨c,seen⟩ := z
      cases step : perform mem c a with
      | none => simp [perform,h,step] at left
      | some z =>
        obtain ⟨d,more⟩ := z
        simp only [perform,h,step,Option.bind_eq_bind,Option.bind_some] at left
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj left)
        simp [perform,h,ih step]

def prefixOps (tmp len k dst base : Nat) : List Op :=
  [.imm tmp 0xffffffff,.cut32 tmp tmp len,.predicate k tmp,.masked dst base k]

def maskedState (c : CPU) (tmp len k dst : Nat) (bytes : Vector) :=
  vector (predicate (cut (put c tmp 0xffffffff) tmp tmp len) k tmp) dst bytes

/-- A length, not a pointer to a mask. BZHI consumes just the low
    byte of its index. In particular length 0 needs no readable byte. -/
theorem maskedPrefix {mem : Region} {c : CPU} {tmp len k dst base n : Nat}
    (disjoint : tmp ≠ len) (stable : tmp ≠ base)
    (address : (c.g base).toNat = mem.first) (length : (c.g len).toNat = n)
    (le : n ≤ 32) (fits : mem.first + n ≤ mem.limit) (high : mem.first + n ≤ 2^64) :
    perform mem c (prefixOps tmp len k dst base) =
      some (maskedState c tmp len k dst (readBytes mem.bytes mem.first n),
        if n = 0 then [] else [mem.first]) := by
  let all := put c tmp 0xffffffff
  let d := cut all tmp tmp len
  let u := predicate d k tmp
  have lenEq : (all.g len).toNat = n := by simp [all,put,Ne.symm disjoint,length]
  have ones : low all tmp = BitVec.allOnes 32 := by
    simp only [low,all,put]; rfl
  have mask : u.pred k = some (lowMask n) := by
    simp only [u,predicate,setMask,low,d,cut,put]
    change some (((low all tmp &&& lowMask (min ((all.g len).toNat % 256) 32)).setWidth
      64).setWidth 32) = _
    rw [ones,BitVec.allOnes_and,BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_eq,lenEq,Nat.mod_eq_of_lt (by omega),Nat.min_eq_left le]
  have addr : (u.g base).toNat = mem.first := by
    simp [u,predicate,setMask,d,cut,put,all,Ne.symm stable,address]
  let v := maskedState c tmp len k dst (readBytes mem.bytes mem.first n)
  have load : issue mem u (.masked dst base k) =
      some (v,if n = 0 then [] else [mem.first]) := by
    change _ = some (vector u dst (readBytes mem.bytes mem.first n),_)
    by_cases empty : n = 0
    · rw [empty] at mask ⊢
      simp [issue,mask,active_mask (by decide : 0 ≤ 32),addr,guard]
    · simp [issue,mask,active_mask le,empty,le,addr,guard,high,fits]
  have build : issue mem d (.predicate k tmp) = some (u,[]) := rfl
  have trim : issue mem all (.cut32 tmp tmp len) = some (d,[]) := rfl
  have init : issue mem c (.imm tmp 0xffffffff) = some (all,[]) := rfl
  simp only [prefixOps,perform,init,trim,build,load,Option.bind_eq_bind,Option.bind_some,
    List.append_nil,List.nil_append]
  rfl

def dest (s : CPU) : Exit → Option Nat
  | .go pc => some pc
  | .test zero taken fall => some (if s.zero = zero then taken else fall)
  | .carry taken fall => s.carry.map fun bit => if bit then taken else fall

def step (code cuts : List Nat) (mem : Region) : Step CPU Nat := fun pc s => do
  let block ← fetch code cuts pc
  let (next,reads) ← perform mem s block.ops
  return (← dest next block.out,next,reads)

end Accelerando.X86.Block
