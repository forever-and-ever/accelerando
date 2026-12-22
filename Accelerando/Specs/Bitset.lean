import Accelerando.Bounds.Service

namespace Accelerando.Bitset
open Palette

abbrev Byte := BitVec 8
abbrev Cell := Fin 32
abbrev Key := Bool × Cell
abbrev Input := Key → Byte

def difference (x : Input) (i : Cell) := x (false,i) ^^^ x (true,i)

def full : Input := fun _ => 255

def cells := List.finRange 32
def keys := cells.map (false,·) ++ cells.map (true,·)

theorem size : keys.length = 64 := by simp [keys,cells]

theorem all (k : Key) : k ∈ keys := by
  obtain ⟨side,i⟩ := k
  cases side <;> simp [keys,cells]

theorem unique : keys.Nodup := by
  unfold keys cells
  apply List.nodup_append.mpr
  refine ⟨List.pairwise_map.mpr ((List.nodup_finRange _).imp ?_),
    List.pairwise_map.mpr ((List.nodup_finRange _).imp ?_),?_⟩
  · intro i j ne eq
    exact ne (congrArg Prod.snd eq)
  · intro i j ne eq
    exact ne (congrArg Prod.snd eq)
  simp

/-- Change just the unseen cells of one input. The other input is all ones. -/
def change (side : Bool) (seen : List Key) (v : Byte) : Input :=
  fun k => if k.1 = side ∧ k ∉ seen then v ^^^ 255 else 255

theorem fresh (side : Bool) (seen : List Key) (v : Byte) (j : Cell)
    (miss : (side,j) ∉ seen) : difference (change side seen v) j = v := by
  cases side
  · simp [change,difference,miss,BitVec.xor_assoc]
  rw [difference,BitVec.xor_comm]
  simp [change,miss,BitVec.xor_assoc]

theorem essential (k : Key) : EssentialAt (fun x i => x i) difference full k := by
  obtain ⟨b,j⟩ := k
  let y : Input := fun i => if i = (b,j) then 0 else 255
  refine ⟨y,fun i ne => (if_neg ne).symm,?_⟩
  intro eq
  have hit := congrFun eq j
  cases b <;> simp [y,full,difference] at hit

def shades : List Byte := (List.range 80).map fun n => BitVec.ofNat 8 (n+1)

private theorem distinct : shades.Nodup := by
  apply List.pairwise_map.mpr
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt eq
  have h := congrArg BitVec.toNat eq
  simp only [List.getElem_range, BitVec.toNat_ofNat] at h
  simp only [List.length_range] at hi hj
  omega

private theorem novel {v : Byte} (mem : v ∈ shades) :
    v ≠ 0 ∧ v ≠ 255 ∧ v ^^^ 255 ≠ v := by
  obtain ⟨n,lt,rfl⟩ := List.mem_map.mp mem
  rw [List.mem_range] at lt
  refine ⟨?_,?_,?_⟩
  · intro eq
    have := congrArg BitVec.toNat eq
    simp [BitVec.toNat_ofNat] at this
    omega
  · intro eq
    have := congrArg BitVec.toNat eq
    simp [BitVec.toNat_ofNat] at this
    omega
  intro eq
  have h := (BitVec.xor_left_inj (BitVec.ofNat 8 (n+1))).mp
    (show (255 : Byte) ^^^ _ = (0 : Byte) ^^^ BitVec.ofNat 8 (n+1) by
      rw [BitVec.xor_comm (255 : Byte),eq]; simp)
  contradiction

variable {C : Type} {a : Alphabet C Byte}

theorem variety (extra : a.extra = [0,255]) (k : Key) :
    Variety a difference full k 74 := by
  obtain ⟨side,j⟩ := k
  refine ⟨j,shades,distinct,by simp [shades],?_⟩
  intro v mem
  let y : Input := fun i => if i = (side,j) then v ^^^ 255 else 255
  have h := novel mem
  refine ⟨y,fun i ne => (if_neg ne).symm,?_,?_⟩
  · cases side
    · simp [y,difference,BitVec.xor_assoc]
    rw [difference,BitVec.xor_comm]
    simp [y,BitVec.xor_assoc]
  rintro (e|⟨i,e⟩)
  · simp only [extra,List.mem_cons,List.not_mem_nil,h.1,h.2.1,or_self] at e
  unfold y at e
  split at e
  · exact h.2.2 e
  exact h.2.1 e.symm

theorem collective {early prepared exceptions : Nat} (extra : a.extra = [0,255])
    (bound : prepared ≤ 48) (spill : Spill difference a full early prepared exceptions) :
    64 ≤ early + 2 * exceptions := by
  obtain ⟨seen,stock,read,width,cover⟩ := spill
  have new : ∃ v ∈ shades, v ∉ stock := by
    apply Classical.byContradiction
    intro no
    have le := distinct.length_le_of_subset
      (show shades ⊆ stock from fun v mem => Classical.byContradiction fun h => no ⟨v,mem,h⟩)
    simp only [shades,List.length_map,List.length_range] at le
    omega
  obtain ⟨v,mem,outside⟩ := new
  have one (b : Bool) : ∃ late : List Cell, late.length ≤ exceptions ∧
      ∀ j, (b,j) ∉ seen → j ∈ late := by
    obtain ⟨late,small,forced⟩ := cover (change b seen v) (fun k known => by
      simp [full,change,known])
    refine ⟨late,small,?_⟩
    intro j miss
    have eq := forced j
    rw [fresh b seen v j miss] at eq
    apply eq.resolve_right
    have h := novel mem
    rintro (old | literal | ⟨k,copy⟩)
    · exact outside old
    · simp only [extra,List.mem_cons,List.not_mem_nil,h.1,h.2.1,or_self] at literal
    unfold change at copy
    split at copy
    · exact h.2.2 copy
    exact h.2.1 copy.symm
  obtain ⟨left,l,needsL⟩ := one false
  obtain ⟨right,r,needsR⟩ := one true
  have count : keys ⊆ seen ++ (left.map (false,·) ++ right.map (true,·)) := by
    rintro ⟨side,j⟩ _
    apply List.mem_append.mpr
    by_cases h : (side,j) ∈ seen
    · exact .inl h
    right
    cases side
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,needsL j h,rfl⟩)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,needsR j h,rfl⟩)
  have le := unique.length_le_of_subset count
  simp only [size,List.length_append,List.length_map] at le
  omega

end Accelerando.Bitset
