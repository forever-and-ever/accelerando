import Accelerando.Bounds.Basis
import Accelerando.Core.Capacity

namespace Accelerando

variable {X Y A B K J V W : Type} {o : X → K → V} {p : Y → J → W}
    {a : X → A} {b : Y → B} {x : X} {y : Y} {w : Nat}

/-- Independent channels cannot share a paid observation. This is a
    restriction on the observation itself, not a sum of worst cases. -/
theorem DeterminesAt.split {ks : List (K ⊕ J)}
    (h : DeterminesAt (Basis.joint o p) (Prod.map a b) (x,y) ks) :
    ∃ left right, DeterminesAt o a x left ∧ DeterminesAt p b y right ∧
      ks.length = left.length + right.length := by
  let l : K ⊕ J → Option K := Sum.elim some (fun _ => none)
  let r : K ⊕ J → Option J := Sum.elim (fun _ => none) some
  refine ⟨ks.filterMap l,ks.filterMap r,?_,?_,?_⟩
  · intro z same
    apply congrArg Prod.fst (h (z,y) ?_)
    rintro (k|j) hk
    · exact congrArg Sum.inl (same k (List.mem_filterMap.mpr ⟨_,hk,rfl⟩))
    · rfl
  · intro z same
    apply congrArg Prod.snd (h (x,z) ?_)
    rintro (k|j) hk
    · rfl
    · exact congrArg Sum.inr (same j (List.mem_filterMap.mpr ⟨_,hk,rfl⟩))
  · clear h
    induction ks with
    | nil => rfl
    | cons k ks ih => cases k <;> simp [l,r,List.filterMap_cons] at ih ⊢ <;> omega

/-- A contiguous observation, with no alignment restriction. -/
def readWindow (w : Nat) (m : Nat → V) (addr : Nat) (i : Fin w) := m (addr + i.val)

namespace ReadWindow

def Covers (w base len : Nat) (starts : List Nat) :=
  ∀ j, j < len → ∃ addr ∈ starts, addr ≤ base+j ∧ base+j < addr+w

structure Tight (w base len : Nat) (starts : List Nat) : Prop where
  covers : Covers w base len starts
  length : starts.length = pressure len w

theorem Tight.empty {base : Nat} (pos : 0 < w) : Tight w base 0 [] := by
  refine ⟨fun _ lt => by omega,?_⟩
  exact (Nat.div_eq_of_lt (by omega : 0+w-1 < w)).symm

theorem Tight.single {base len : Nat} (pos : 0 < len) (fits : len ≤ w) :
    Tight w base len [base] := by
  refine ⟨fun j lt => ⟨base,by simp,by omega,by omega⟩,?_⟩
  unfold pressure
  change 1 = _
  symm
  apply Nat.div_eq_of_lt_le <;> omega

theorem Covers.same {base len : Nat} {starts : List Nat} (cover : Covers w base len starts)
    {m m' : Nat → V} (agree : ∀ k ∈ starts, readWindow w m k = readWindow w m' k) :
    ∀ j, j < len → m (base+j) = m' (base+j) := by
  intro j lt
  obtain ⟨addr,inList,_,_⟩ := cover j lt
  have eq := congrFun (agree addr inList) ⟨base+j-addr,by omega⟩
  simpa only [readWindow,show addr + (base+j-addr) = base+j by omega] using eq

/-- Give a competitor all w bytes per observation. They may pick a
    different unaligned start each time. -/
theorem bound {m : Nat → V} {report : (Nat → V) → A}
    (basis : Basis id report m) (pos : 0 < w) {starts : List Nat}
    (h : DeterminesAt (readWindow w) report m starts) :
    pressure basis.keys.length w ≤ starts.length := by
  let cells := fun addr => List.range' addr w
  have det : DeterminesAt id report m (starts.flatMap cells) := by
    intro u same
    apply h
    intro addr hk
    funext i
    exact same _ (List.mem_flatMap.mpr ⟨_,hk,List.mem_range'.mpr ⟨i.val,i.isLt,by simp⟩⟩)
  have enough := det.count basis.distinct basis.essential
  have count : (starts.flatMap cells).length = starts.length*w := by
    clear enough det h
    induction starts with
    | nil => simp
    | cons _ _ ih => simp [cells, Nat.succ_mul] at ih ⊢; omega
  rw [count] at enough
  unfold pressure
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
  omega

theorem separate {m : Nat → V} {report : (Nat → V) → A}
    (input : Basis id report m) (other : Basis p b y) (pos : 0 < w)
    {ks : List (Nat ⊕ J)}
    (h : DeterminesAt (Basis.joint (readWindow w) p) (Prod.map report b) (m,y) ks) :
    pressure input.keys.length w + other.keys.length ≤ ks.length := by
  obtain ⟨_,_,l,r,eq⟩ := h.split
  rw [eq]
  exact Nat.add_le_add (bound input pos l) (r.count other.distinct other.essential)

end ReadWindow
end Accelerando
