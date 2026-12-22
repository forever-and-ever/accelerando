import Accelerando.Bounds.Observation

namespace Accelerando.Mask

abbrev Byte := BitVec 8
abbrev Key := Bool × Nat
abbrev Input := Key → Byte
abbrev Op := Byte → Byte → Byte

def atByte (f : Op) (x : Input) (i : Nat) := f (x (false,i)) (x (true,i))
def answer (n : Nat) (f : Op) (x : Input) (i : Fin n) := atByte f x i.val

def keys (n : Nat) := (List.range n).map (false,·) ++ (List.range n).map (true,·)

theorem length (n : Nat) : (keys n).length = 2*n := by simp [keys]; omega

theorem unique (n : Nat) : (keys n).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.pairwise_map.mpr (List.nodup_range.imp ?_),
    List.pairwise_map.mpr (List.nodup_range.imp ?_),?_⟩
  · intro i j ne eq; exact ne (congrArg Prod.snd eq)
  · intro i j ne eq; exact ne (congrArg Prod.snd eq)
  simp

/-- Both arguments matter at a *common* reference. Dependence at
    unrelated inputs would not force both arrays on one path. -/
structure Pivot (f : Op) where
  value : Bool → Byte
  other : Bool → Byte
  changeLeft : f (value false) (value true) ≠ f (other false) (value true)
  changeRight : f (value false) (value true) ≠ f (value false) (other true)

def Pivot.input {f : Op} (p : Pivot f) : Input := fun k => p.value k.1

theorem Pivot.essential {f : Op} (p : Pivot f) (n : Nat) :
    ∀ k ∈ keys n, EssentialAt id (answer n f) p.input k := by
  rintro ⟨b,i⟩ mem
  have lt : i < n := by cases b <;> simpa [keys] using mem
  let y : Input := fun j => if j = (b,i) then p.other b else p.input j
  refine ⟨y,fun j ne => (if_neg ne).symm,?_⟩
  intro eq
  have hit := congrFun eq ⟨i,lt⟩
  cases b
  · exact p.changeLeft (by simpa [answer,atByte,y,Pivot.input] using hit)
  exact p.changeRight (by simpa [answer,atByte,y,Pivot.input] using hit)

end Accelerando.Mask
