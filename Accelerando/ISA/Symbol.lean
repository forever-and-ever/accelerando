import Accelerando.Core.Calling

namespace Accelerando.ISA

/-- The split is a witness label. The linked bytes must include both parts. -/
structure Symbol where
  region : List Nat
  suffix : List Nat

def Symbol.bytes (image : Symbol) := image.region ++ image.suffix

variable {S M Path T : Type}

/-- Bind state and price to the same executed path. A rejected lowering
    cannot yield a zero-cost trace. -/
def decode (exec : S → M → Path → Prop) (merge : S → M → S)
    (lower : Path → Option T) : Behavior S T :=
  .graph fun s t tr => ∃ m path, exec s m path ∧ t = merge s m ∧ lower path = some tr

/-- The postcondition and the trace invariant must hold on the same
    decoded executions. No uniform path or cost is required. -/
theorem traced {M P T : Type} {exec : S → M → P → Prop} {merge : S → M → S}
    {lower : P → Option T} {c : Contract S} {record : S → T → Prop}
    (total : ∀ s, c.pre s → ∃ m path tr, exec s m path ∧ lower path = some tr ∧
      c.post s (merge s m) ∧ record s tr)
    (unique : ∀ {s m n a b}, exec s m a → exec s n b → a = b ∧ m = n) :
    Implements (decode exec merge lower) c ∧
      ∀ {s t tr}, c.pre s → (decode exec merge lower).returns s t tr → record s tr := by
  constructor
  · apply Behavior.graph_implements
    intro s ok
    obtain ⟨m,path,tr,ran,paid,result,_⟩ := total s ok
    refine ⟨_,_,⟨m,path,ran,rfl,paid⟩,result,?_⟩
    rintro _ _ ⟨_,_,other,rfl,price⟩
    obtain ⟨rfl,rfl⟩ := unique ran other
    exact ⟨rfl,Option.some.inj (paid.symm.trans price)⟩
  rintro s _ tr ok ⟨_,_,other,rfl,price⟩
  obtain ⟨_,_,_,ran,paid,_,log⟩ := total s ok
  obtain ⟨rfl,rfl⟩ := unique ran other
  exact Option.some.inj (paid.symm.trans price) ▸ log

theorem lift {exec : S → M → Path → Prop} {merge : S → M → S}
    {lower : Path → Option T} {path : Path} {tr : T} {c : Contract S}
    (price : lower path = some tr)
    (total : ∀ s, c.pre s → ∃ m, exec s m path ∧ c.post s (merge s m))
    (unique : ∀ {s m n a b}, exec s m a → exec s n b → a = b ∧ m = n) :
    Uniform (decode exec merge lower) c tr := by
  obtain ⟨ok,exactPath⟩ := traced (exec := exec) (lower := lower) (c := c) (merge := merge)
    (record := fun _ t => t = tr) (fun s h => by
      obtain ⟨m,ran,out⟩ := total s h
      exact ⟨m,path,tr,ran,price,out,rfl⟩) unique
  exact ⟨ok,exactPath⟩

end Accelerando.ISA
