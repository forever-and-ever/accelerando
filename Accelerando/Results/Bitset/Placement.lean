import Accelerando.Models.V3.Packets
import Accelerando.Results.Bitset.Contract

namespace Accelerando.Bitset.Spatial
open Palette Joint V3.Packets

abbrev Phase := Fin 8 × Fin 8
def bank (n : Nat) : Fin 8 := ⟨n%8, Nat.mod_lt _ (by decide)⟩

def phase (s : Entry) : Phase :=
  let d := base s.regs 0 / 16 % 8
  (bank (base s.regs 1 / 16 + 8 - d),bank (base s.regs 2 / 16 + 8 - d))

def slice (p : Phase) : Contract Entry :=
  contract.restrict (fun s => phase s = p)

private def left (p : Phase) := 69632 + 16*p.1.val
private def right (p : Phase) := 73728 + 16*p.2.val

private def origin (p : Phase) : AArch64.AAPCS64.Registers :=
  {caller with x := fun i =>
    if i = 1 then BitVec.ofNat 64 (left p)
    else if i = 2 then BitVec.ofNat 64 (right p)
    else caller.x i}

def sample (p : Phase) (x : Input) : Entry :=
  ⟨origin p,patch (left p) (fun j => x (false,j))
    (patch (right p) (fun j => x (true,j)) (fun _ => 0xaa))⟩

private theorem left_base (p : Phase) : base (origin p) 1 = left p := by
  simp [base,origin,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show left p < 2^64 by unfold left; omega)]

private theorem right_base (p : Phase) : base (origin p) 2 = right p := by
  simp [base,origin,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show right p < 2^64 by unfold right; omega)]

theorem sample_keys (p : Phase) (x : Input) : input (sample p x) = x := by
  funext k
  obtain ⟨b,j⟩ := k
  cases b <;> simp [sample,input,left_base,right_base,patched]
  rw [patch,dif_neg (by unfold left right; omega),patched]

def trial (p : Phase) : Experiment (slice p) difference where
  start := sample p
  legal x := by
    have zero : base (origin p) 0 = 65536 := rfl
    refine ⟨⟨⟨by change caller.sp.toNat % 16 = 0; decide +kernel,rfl⟩,?_⟩,?_⟩
    · change spans (origin p)
      simp [spans,separate,zero,left_base,right_base,left,right]
      all_goals omega
    · simp only [phase,sample,zero,left_base,right_base]
      apply Prod.ext <;> apply Fin.ext <;> simp only [bank,left,right] <;> omega
  extract := extract
  result := by
    intro x t post
    have mem := post.2
    change t.data = patch 65536 (difference (input (sample p x))) _ at mem
    rw [sample_keys] at mem
    funext j
    exact (congrFun mem _).trans (patched _ _ _ j)

theorem old (p : Phase) (x : Input) (j : Cell) :
    (trial p).extract ((trial p).start x) j = 0xaa := by
  simp only [trial,extract,sample]
  rw [patch,dif_neg (by unfold left; omega),patch,dif_neg (by unfold right; omega)]

abbrev Location := Nat × Nat

def tag : Sites Key Cell Location where
  source k := (if k.1 then 2 else 1,k.2.val / 16)
  dest j := (0,j.val / 16)

def color (p : Phase) (z : Location) : V3.Unit :=
  let start := match z.1 with
    | 1 => p.1.val
    | 2 => p.2.val
    | _ => 0
  .bank ((start + z.2) % 8)

def tags : List Location := [(1,0),(1,1),(2,0),(2,1),(0,0),(0,1)]

theorem force (p : Phase) : tag.Mandatory (trial p) full tags := by
  intro z mem
  have src (b : Bool) (j : Cell) := essential (b,j)
  have dst (j : Cell) : (trial p).extract ((trial p).start full) j ≠ difference full j := by
    rw [old]
    simp [full,difference]
  simp only [tags,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨(false,0),rfl,src false 0⟩
  · exact Or.inl ⟨(false,16),rfl,src false 16⟩
  · exact Or.inl ⟨(true,0),rfl,src true 0⟩
  · exact Or.inl ⟨(true,16),rfl,src true 16⟩
  · exact Or.inr ⟨0,rfl,dst 0⟩
  · exact Or.inr ⟨16,rfl,dst 16⟩

abbrev Track := Trace Location

def admits (p : Phase) (q : Behavior Entry Track) :=
  ∀ t tr, q.returns ((trial p).start full) t tr → formed tr ∧
    ∃ l : Ledger Key Cell Byte, Local V3.alphabet tr.ops full l ∧
      tag.Charged V3.alphabet tr.ops l full (Packet.labels (bookings tr)) ∧
      l.initial = (trial p).extract ((trial p).start full) ∧
      ∀ y, SameChoices V3.alphabet tr.ops l full y →
        ∃ u r, q.returns ((trial p).start y) u r ∧
          (trial p).extract u = result V3.alphabet tr.ops l y

end Accelerando.Bitset.Spatial
