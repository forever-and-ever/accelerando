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

theorem lift {exec : S → M → Path → Prop} {merge : S → M → S}
    {lower : Path → Option T} {path : Path} {tr : T} {c : Contract S}
    (price : lower path = some tr)
    (total : ∀ s, c.pre s → ∃ m, exec s m path ∧ c.post s (merge s m))
    (unique : ∀ {s m n a b}, exec s m a → exec s n b → a = b ∧ m = n) :
    Uniform (decode exec merge lower) c tr := by
  apply Uniform.graph
  intro s ok
  obtain ⟨m,ran,out⟩ := total s ok
  refine ⟨_,⟨m,path,ran,rfl,price⟩,out,?_⟩
  rintro _ _ ⟨n,p,other,rfl,h⟩
  obtain ⟨rfl,rfl⟩ := unique ran other
  exact ⟨rfl,Option.some.inj (price.symm.trans h)⟩

end Accelerando.ISA
