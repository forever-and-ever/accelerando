import Accelerando.Models.V3.Memory
import Accelerando.ISA.AArch64.Tile

namespace Accelerando.V3.Slice
open AArch64 Tile Palette Joint Packets

abbrev Phase := Fin 8 × Fin 8
def bank (n : Nat) : Fin 8 := ⟨n%8, Nat.mod_lt _ (by decide)⟩

def phase (s : Entry) : Phase :=
  let d := Tile.base s.regs 0 / 16 % 8
  (bank (Tile.base s.regs 1 / 16 + 8 - d),bank (Tile.base s.regs 2 / 16 + 8 - d))

variable {width : Nat}

def slice (p : Phase) (answer : Contents width → Fin width → Byte) : Contract Entry :=
  (contract answer).restrict (fun s => phase s = p)

private def left (p : Phase) := 69632 + 16*p.1.val
private def right (p : Phase) := 73728 + 16*p.2.val

private def origin (p : Phase) : AArch64.AAPCS64.Registers :=
  {caller with x := fun i =>
    if i = 1 then BitVec.ofNat 64 (left p)
    else if i = 2 then BitVec.ofNat 64 (right p)
    else caller.x i}

def sample (p : Phase) (x : Contents width) : Entry :=
  ⟨origin p,patch (left p) (fun j => x (false,j))
    (patch (right p) (fun j => x (true,j)) (fun _ => 0xaa))⟩

private theorem left_base (p : Phase) : Tile.base (origin p) 1 = left p := by
  simp [Tile.base,origin,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show left p < 2^64 by unfold left; omega)]

private theorem right_base (p : Phase) : Tile.base (origin p) 2 = right p := by
  simp [Tile.base,origin,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show right p < 2^64 by unfold right; omega)]

theorem sample_keys (small : width ≤ 3984) (p : Phase) (x : Contents width) : Tile.input (width := width) (sample p x) = x := by
  funext k
  obtain ⟨b,j⟩ := k
  cases b <;> simp [sample,Tile.input,left_base,right_base,patched]
  rw [patch,dif_neg (by unfold left right; omega),patched]

def trial (small : width ≤ 3984) (p : Phase) (answer : Contents width → Fin width → Byte) :
    Experiment (slice p answer) answer where
  start := sample p
  legal x := by
    have zero : Tile.base (origin p) 0 = 65536 := rfl
    refine ⟨⟨⟨by change caller.sp.toNat % 16 = 0; decide +kernel,rfl⟩,?_⟩,?_⟩
    · change spans width (origin p)
      simp [spans,separate,zero,left_base,right_base,left,right]
      all_goals omega
    · simp only [phase,sample,zero,left_base,right_base]
      apply Prod.ext <;> apply Fin.ext <;> simp only [bank,left,right] <;> omega
  extract := extract
  result := by
    intro x t post
    have mem := post.2
    change t.data = patch 65536 (answer (Tile.input (sample p x))) _ at mem
    rw [sample_keys small] at mem
    funext j
    exact (congrFun mem _).trans (patched _ _ _ j)

theorem initial (small : width ≤ 3984) (p : Phase) (answer : Contents width → Fin width → Byte) (x : Contents width) (j : Fin width) :
    (trial small p answer).extract ((trial small p answer).start x) j = 0xaa := by
  simp only [trial,extract,sample]
  rw [patch,dif_neg (by unfold left; omega),patch,dif_neg (by unfold right; omega)]

abbrev Location := Nat × Nat

def tag (width : Nat) : Sites (Block.Input width) (Fin width) Location where
  source k := (if k.1 then 2 else 1,k.2.val / 16)
  dest j := (0,j.val / 16)

def color (p : Phase) (z : Location) : V3.Unit :=
  let start := match z.1 with
    | 1 => p.1.val
    | 2 => p.2.val
    | _ => 0
  .bank ((start + z.2) % 8)

abbrev Track := Packets.Trace Location

def admits (small : width ≤ 3984) (p : Phase) (answer : Contents width → Fin width → Byte)
    (full : Contents width) (q : Behavior Entry Track) :=
  ∀ t tr, q.returns ((trial small p answer).start full) t tr → formed tr ∧
    ∃ l : Ledger (Block.Input width) (Fin width) Byte, Local V3.alphabet tr.ops full l ∧
      (tag width).Charged V3.alphabet tr.ops l full (Packet.labels (bookings tr)) ∧
      l.initial = (trial small p answer).extract ((trial small p answer).start full) ∧
      ∀ y, SameChoices V3.alphabet tr.ops l full y →
        ∃ u r, q.returns ((trial small p answer).start y) u r ∧
          (trial small p answer).extract u = result V3.alphabet tr.ops l y

def routine (n : Nat) (bytes : List Nat) := (Tile.routine n bytes).annotate (annotate bytes)

def complete (width : Nat) (tr : Track) := formed tr ∧
  ∀ r ∈ [0,1,2], ∀ i ∈ List.range ((width+15)/16), (r,i) ∈ Packet.labels (bookings tr)

theorem admitted {answer : Contents width → Fin width → Byte}
    {bytes : List Nat} {rows : Block.Lines width}
    (solution : Solves bytes rows answer)
    (paid : complete width (annotate bytes (Tape.path rows))) (small : width ≤ 3984)
    (p : Phase) (full : Contents width) :
    admits small p answer full (routine width bytes) := by
  rintro _ _ ⟨_,⟨body,eq,rfl,rfl⟩,rfl⟩
  rw [solution.compiled,Option.some.injEq] at eq
  subst body
  let init := (trial small p answer).extract ((trial small p answer).start full)
  refine ⟨paid.1,_,Tape.accounts (a := alphabet) solution.checked init 0 Block.eval full,?_,rfl,?_⟩
  · constructor
    · intro key _
      exact paid.2 (if key.1 then 2 else 1) (by split <;> simp) _
        (List.mem_range.mpr (by have := key.2.isLt; omega))
    intro j _
    exact paid.2 0 (by simp) _ (List.mem_range.mpr (by omega))
  intro y _
  refine ⟨Tile.execute rows (sample p y),_,⟨_,⟨_,solution.compiled,rfl,rfl⟩,rfl⟩,?_⟩
  change Tile.extract (Tile.execute rows (sample p y)) = Tape.execute alphabet rows 0 Block.eval y init
  unfold Tile.execute
  rw [sample_keys small,solution.writes,solution.writes]
  funext j
  exact patched 65536 (answer y) (sample p y).data j

end Accelerando.V3.Slice
