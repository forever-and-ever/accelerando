import Accelerando.Bounds.Volley

namespace Accelerando.Symmetric
open Palette

abbrev Byte := BitVec 8

def difference {J : Type} (x : Bool × J → Byte) (i : J) := x (false,i) ^^^ x (true,i)
def full {J : Type} : Bool × J → Byte := fun _ => 255

private def shades := (List.range 127).map fun n => BitVec.ofNat 8 (n+1)

private theorem outside (stock : List Byte) (limit : stock.length < 127) :
    ∃ v : Byte, v ∉ stock ∧ 0 < v.toNat ∧ v.toNat < 128 := by
  have distinct : shades.Nodup := by
    apply List.pairwise_map.mpr
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt eq
    have h := congrArg BitVec.toNat eq
    simp only [List.getElem_range,BitVec.toNat_ofNat] at h
    simp only [List.length_range] at hi hj
    omega
  have miss : ∃ v ∈ shades, v ∉ stock := by
    apply Classical.byContradiction
    intro no
    have le := distinct.length_le_of_subset
      (show shades ⊆ stock from fun v mem => Classical.byContradiction fun h => no ⟨v,mem,h⟩)
    simp [shades] at le
    omega
  obtain ⟨v,mem,out⟩ := miss
  obtain ⟨n,h,rfl⟩ := List.mem_map.mp mem
  rw [List.mem_range] at h
  refine ⟨_,out,?_⟩
  simp only [BitVec.toNat_ofNat]
  omega

/-- Choose answers from the lower half of the byte alphabet. Their
    preimages on either side are in the upper half, so even a crossbar
    connecting every input lane to every output cannot copy them. -/
theorem volley {C J : Type} {a : Alphabet C Byte} (extra : a.extra = [0,255])
    {colors : Nat} (bound : colors < 127) :
    Volley a (difference (J := J)) full colors := by
  classical
  intro seen stock narrow side
  have free (i : J) := outside (stock i) (Nat.lt_of_le_of_lt (narrow i) bound)
  let v (i : J) := Classical.choose (free i)
  have hue (i : J) : v i ∉ stock i ∧ 0 < (v i).toNat ∧ (v i).toNat < 128 :=
    Classical.choose_spec (free i)
  let y := fun k : Bool × J => if k.1 = side ∧ k ∉ seen then ~~~(v k.2) else (255 : Byte)
  refine ⟨y,fun k mem => by simp [y,full,mem],?_⟩
  intro j miss
  have right : difference y j = v j := by
    have complement (z : Byte) : (~~~z) ^^^ (255 : Byte) = z := by
      change (~~~z) ^^^ BitVec.allOnes 8 = _
      rw [BitVec.xor_allOnes,BitVec.not_not]
    cases side
    · simpa [difference,y,miss] using complement (v j)
    rw [difference,BitVec.xor_comm]
    simpa [y,miss] using complement (v j)
  rw [right]
  refine ⟨(hue j).1,?_⟩
  have lo := (hue j).2
  rintro (lit|⟨k,same⟩)
  · simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at lit
    rcases lit with eq | eq <;> rw [eq] at lo <;> revert lo <;> decide
  have high : 128 ≤ (y k).toNat := by
    have := (hue k.2).2
    unfold y
    split
    · rw [BitVec.toNat_not]; omega
    decide
  rw [same] at high
  omega

end Accelerando.Symmetric
