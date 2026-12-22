import Accelerando.Bounds.Palette

namespace Accelerando.AArch64.Block
open Palette

inductive Form where
  | single | pair | wide
  | store | vectorStore | predicate
  | integer | vector | choice | ret
  deriving Repr, DecidableEq

def role : Form → Role
  | .single => .probe 8
  | .pair | .wide => .probe 16
  | .store | .vectorStore => .emit 16
  | .predicate => .emit 2
  | .integer | .vector => .compute
  | .choice => .choice
  | .ret => .leave

def alphabet : Alphabet Form (BitVec 8) := ⟨role,[0,255]⟩

end Accelerando.AArch64.Block
