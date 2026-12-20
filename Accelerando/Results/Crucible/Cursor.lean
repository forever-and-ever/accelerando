import Accelerando.Results.Crucible.Strip

namespace Accelerando.Crucible
open Widen
open AArch64.Extend
open AArch64 (Memory)
open AArch64.Stencil (File)

variable (x : Slice) {old : Memory} {count i : Nat}

abbrev At (x : Slice) (old : Memory) (count i j : Nat) :=
  x.Stripe old count i 0 none (8*j)

private theorem source (j : Nat) (live : i+span x.mode ≤ x.n) :
    x.bank.Block [.core (.add 0 0 (8*x.mode.stride))]
      (x.Stripe old count i 8 none (8*j)) (At x old count (i+span x.mode) (j+1)) := by
  intro s h
  have lo := (x.bounds live).1
  rw [span,x.input_group] at lo
  have a := h.base
  unfold File.num at a
  refine ⟨⟨trivial,trivial⟩,?_,?_,h.count,?_,h.full,h.last,?_,?_⟩
  · simp [Slice.bank,cpu,eval,AArch64.Stencil.step,File.num,File.setX,a,
      Nat.mod_eq_of_lt lo,x.input_group,span]
  · change s.reg.num 2 + 16*(8*(j+1)) = _
    rw [span,x.output_group]
    have := h.pointer
    omega
  · rintro (_|k) hk
    · simp [index]
    simpa [index,Slice.bank,cpu,eval,AArch64.Stencil.step,File.num,File.setX] using h.offsets (k+1) hk
  · rw [span,x.output_group]; have := h.alignment; omega
  rw [Nat.zero_mul,Nat.add_zero]
  exact h.wrote

theorem block (j : Nat) (live : i+span x.mode ≤ x.n) (aligned : x.output i % 16 = 0) :
    x.bank.Block (run x.mode j) (At x old count i j) (At x old count (i+span x.mode) (j+1)) := by
  have part := fun a h => x.pairAt (n:=8) (old:=old) (count:=count) (tail:=none)
    a (8*j) live aligned (by decide) h
  exact ((((part 0 (by decide)).thenDo (part 2 (by decide))).thenDo
    (part 4 (by decide))).thenDo (part 6 (by decide))).thenDo (source x j live)

theorem unroll (g : Nat) (live : i+amount x.mode g ≤ x.n) :
    x.bank.Block (strip x.mode g) (At x old count i 0)
      (At x old count (i+amount x.mode g) g) := by
  induction g with
  | zero =>
    simp only [strip,amount,Nat.zero_mul,Nat.add_zero]
    exact fun s h => ⟨trivial,h⟩
  | succ g ih =>
    have more : amount x.mode (g+1) = amount x.mode g + span x.mode := Nat.succ_mul ..
    rw [more,← Nat.add_assoc] at live
    rw [strip,more,← Nat.add_assoc]
    intro s h
    obtain ⟨first,u⟩ := ih (by omega) s h
    obtain ⟨last,v⟩ := block x g live u.alignment _ u
    exact ⟨first.append last,by rwa [List.foldl_append]⟩

theorem body (g : Nat) (live : i+amount x.mode g ≤ x.n) :
    x.bank.Block (frame x.mode g) (At x old count i 0) (At x old count (i+amount x.mode g) 0) := by
  apply (unroll x g live).thenDo
  intro s h
  refine ⟨⟨trivial,trivial⟩,h.base,?_,h.count,?_,h.full,h.last,h.alignment,h.wrote⟩
  · have addr : s.reg.num 2 + 128*g = x.output (i+amount x.mode g) := by
      have := h.pointer
      omega
    have bound := (x.bounds live).2
    unfold File.num at addr
    simp [Slice.bank,cpu,advance,eval,AArch64.Stencil.step,File.num,File.setX,addr,Nat.mod_eq_of_lt bound]
  rintro (_|k) hk
  · simp [index]
  simpa [index,Slice.bank,cpu,advance,eval,AArch64.Stencil.step,File.num,File.setX] using h.offsets (k+1) hk

theorem opening {g t : Nat} (fit : Fit x g t) (s : State)
    (p : s.reg.num 0 = x.p) (n : s.reg.num 1 = x.n) (d : s.reg.num 2 = x.d)
    (mask : s.reg.active 0 = none) (data : s.mem = old) :
    x.bank.Safe s (setup x.mode g) ∧
    At x old ((t-1)*amount x.mode g) 0 0 ((setup x.mode g).foldl eval s) := by
  have size := fit.total
  have bytes := x.inRange
  have eq : (2^64 + x.n - amount x.mode g) % 2^64 = (t-1)*amount x.mode g := by
    have := fit.trips
    rw [Nat.sub_mul,Nat.one_mul]
    cases t with
    | zero => contradiction
    | succ t => rw [Nat.succ_mul] at *; omega
  have narrow := x.mode.narrow
  have bound (k : Nat) (a : k ≤ 7) : k*x.mode.lanes < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul a narrow) (by decide)
  refine ⟨by exact ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Slice.input,Nat.zero_mul,Nat.add_zero]; exact p
  · change s.reg.num 2 + 16*(8*0) = x.d + 0*x.mode.dst
    simpa using d
  · change (BitVec.ofNat 64 (2^64+s.reg.num 1-amount x.mode g)).toNat = _
    rw [BitVec.toNat_ofNat,n,eq]
  · intro k lt
    have list : k ∈ [0,1,2,3,4,5,6,7] := by simp; omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at list
    rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [index]
    all_goals
      change (BitVec.ofNat 64 (_*x.mode.lanes)).toNat = _
      exact Nat.mod_eq_of_lt (bound _ (by decide))
  · rfl
  · exact mask
  · simpa [Slice.output] using fit.base
  change s.mem = _
  rw [Nat.zero_mul,Nat.zero_add,x.empty]
  exact data

end Accelerando.Crucible
