import Accelerando.ISA.X86.Stripes

namespace Accelerando.X86.Vex.Braid
open ISA SysV Packed

/-- Two independent reductions over alternate 32-byte groups. -/
def pair (ptr : Nat) (k : Binary) : Nat → List Op
  | 0 => [.load 0 {base := ptr}, .load 1 {base := ptr,disp := 32}]
  | i+1 =>
    [.memory k 0 0 {base := ptr,disp := Int.ofNat ((i+1)*64)},
     .memory k 1 1 {base := ptr,disp := Int.ofNat ((i+1)*64+32)}]

def train (ptr : Nat) (k : Binary) : Nat → List Op
  | 0 => pair ptr k 0
  | i+1 => train ptr k i ++ pair ptr k (i+1)

def row (a : Nat) (ops : List Op) : List Event :=
  ops.map fun op => ⟨op, match op with
    | .load _ b | .memory _ _ _ b => .read (a+b.disp.toNat)
    | _ => .none⟩

structure Summary (s t : State) (k : Binary) (a n : Nat) : Prop where
  fixed : t.cpu.g = s.cpu.g
  pred : t.cpu.pred = s.cpu.pred
  same : t.mem = s.mem
  even : t.cpu.v 0 = strand k s.mem a 0 n
  odd : t.cpu.v 1 = strand k s.mem a 32 n

variable {ptr a n : Nat} {s : State} {e : Slice.Entry}

private theorem readAt (space : a+((n+1)*64) < 2^64)
    (input : Input e a ((n+1)*64)) (base : gpr s.cpu ptr = a)
    {d : Int} (lo : 0 ≤ d) (hi : d.toNat+32 ≤ (n+1)*64) :
    Read e s.cpu ⟨ptr,d,none⟩ 32 := by
  obtain ⟨_,_⟩ := input
  simp only [Read,Addr.Live,Addr.value,Addr.top,Option.map_none,Option.getD_none,
    Nat.add_zero,base,Input]
  omega

set_option maxHeartbeats 700000 in
theorem execute (bank : Bank) (k : Binary) (space : a+((n+1)*64) < 2^64)
    (input : Input e a ((n+1)*64)) (base : gpr s.cpu ptr = a) :
    (cursor e bank).Safe s (train ptr k n) ∧
    Cursor.log (step bank) observe s (train ptr k n) = row a (train ptr k n) ∧
    Summary s ((train ptr k n).foldl (step bank) s) k a n := by
  induction n with
  | zero =>
    refine ⟨⟨readAt space input base (d:=0) (by decide) (by decide),
      readAt space input base (d:=32) (by decide) (by decide),trivial⟩,?_,rfl,rfl,rfl,?_,?_⟩
    all_goals rw [← base]; rfl
  | succ n ih =>
    obtain ⟨lo,hi⟩ := input
    have le := Nat.add_le_add_left (Nat.mul_le_mul_right 64 (Nat.le_succ (n+1))) a
    obtain ⟨ok,log,res⟩ := ih (Nat.lt_of_le_of_lt le space) ⟨lo,Nat.le_trans le hi⟩
    let u := (train ptr k n).foldl (step bank) s
    have p : gpr u.cpu ptr = a := by unfold gpr u; rw [res.fixed]; exact base
    have next {d : Nat} (limit : d+32 ≤ (n+1+1)*64) :=
      readAt space (e:=e) (d:=Int.ofNat d) ⟨lo,hi⟩ p (Int.natCast_nonneg _) limit
    have address (u : Block.CPU) (d : Nat) :
        Addr.value ⟨ptr,Int.ofNat d,none⟩ u = gpr u ptr + d := by
      change (gpr u ptr + 0 + d) - (-Int.ofNat d).toNat = _
      rw [show (-Int.ofNat d).toNat = 0 from Int.toNat_neg_natCast _,Nat.sub_zero,Nat.add_zero]
    rw [train,Cursor.log_append,log,List.foldl_append]
    have one : Cursor.log (step bank) observe u (pair ptr k (n+1)) =
        row a (pair ptr k (n+1)) := by
      simp only [pair,Cursor.log,observe,address,step,registers,Block.vector,
        row,List.map_cons,List.map_nil]
      simp only [gpr] at p ⊢
      rw [p]
      rfl
    refine ⟨ok.append ?_,?_,?_⟩
    · exact ⟨next (d:=(n+1)*64) (by clear ok log res p next; omega),
        next (d:=(n+1)*64+32) (by clear ok log res p next; omega),trivial⟩
    · rw [one]; exact List.map_append.symm
    change Summary s ((pair ptr k (n+1)).foldl (step bank) u) k a (n+1)
    refine ⟨res.fixed,res.pred,res.same,?_,?_⟩
    all_goals
      change Summary s u k a n at res
      change _ = strand _ _ _ _ (n+1)
      simp only [pair,List.foldl_cons,List.foldl_nil,step,registers,Block.vector,address,store,
        res.even,res.odd,res.same,strand]
      simp [gpr] at p ⊢
      rw [p]

end Accelerando.X86.Vex.Braid
