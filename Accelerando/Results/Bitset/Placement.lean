import Accelerando.Models.V3.Slice
import Accelerando.Results.Bitset.Contract

namespace Accelerando.Bitset.Spatial
open Palette Joint V3.Packets

export V3.Slice (Phase bank phase Location color Track)

abbrev slice (p : Phase) := V3.Slice.slice p difference
abbrev sample : Phase → Input → Entry := V3.Slice.sample
abbrev trial (p : Phase) : Experiment (slice p) difference :=
  V3.Slice.trial (by decide) p difference

theorem sample_keys (p : Phase) (x : Input) : input (sample p x) = x :=
  V3.Slice.sample_keys (by decide) _ _

theorem old (p : Phase) (x : Input) (j : Cell) :
    (trial p).extract ((trial p).start x) j = 0xaa :=
  V3.Slice.initial (by decide) _ difference _ _

abbrev tag := V3.Slice.tag 32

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

abbrev admits (p : Phase) := V3.Slice.admits (by decide) p difference full

end Accelerando.Bitset.Spatial
