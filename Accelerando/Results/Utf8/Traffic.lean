import Accelerando.Bounds.Poison
import Accelerando.Specs.Utf8

namespace Accelerando.Utf8
open Stencil

variable {w base n : Nat} {m : Nat → Byte}

/-- Each accepted input separately, including multilingual strings. -/
def basis (pos : 0 < w) (yes : answer base n m = 1) :
    Basis (sector w) (answer base n) m :=
  Basis.sensitive (n := n) (base := base) pos _ (by
    intro y eq
    have same : block n (fun i => m (base+i)) = block n (fun i => y (base+i)) :=
      congrArg List.ofFn (funext eq)
    unfold answer
    rw [same]) (by
    intro i
    refine ⟨0xff,?_⟩
    rw [yes]
    unfold answer
    rw [if_neg ?_]
    · decide
    intro ok
    apply ok.alphabet
    exact List.mem_ofFn.mpr ⟨i,by simp⟩)

end Accelerando.Utf8
