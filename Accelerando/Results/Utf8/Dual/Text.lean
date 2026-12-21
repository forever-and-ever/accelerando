import Accelerando.Results.Utf8.Guard

namespace Accelerando.Utf8

/-- Distance ahead on each side, in pairs. Only the three measured
    front-end layouts named here are certified. -/
inductive Pitch where
  | h12 | h16 | h28
  deriving DecidableEq, Repr

def Pitch.lead : Pitch → Nat
  | .h12 => 12
  | .h16 => 16
  | .h28 => 28

theorem Pitch.bounds (z : Pitch) : 12 ≤ z.lead ∧ z.lead ≤ 28 := by
  cases z <;> decide

def Pitch.pc (z : Pitch) := 283 + 2*z.lead

end Accelerando.Utf8

namespace Accelerando.Utf8.Dual
open X86.Vex

def base := 226
def entry : List Op := [.cmpImm 6 32768,.branch .below 0 true]

def point (z : Pitch) : List Op := [
  .zero 0,.binary .bxor 0 0 0,.lea 8 ⟨7,-64,some 6⟩,.lea 1 ⟨7,-3584,some 6⟩,
  .sub 6 3521,.shr 6 7,.shl 6 6,.diff 1 6,
  .lea 9 {base := 7,disp := ↑(64+64*z.lead : Nat)},.lea 2 {base := 1,disp := ↑(64*z.lead : Nat)}]

def seed := point .h28

def warm (i : Nat) : Nat → List Op
  | 0 => []
  | m+1 => .hint {base := 7,disp := 64*(i : Int)} ::
      .hint {base := 1,disp := 64*(i : Int)-64} :: warm (i+1) m

def head := Text.front ++ Text.window 32 ++ [Text.lastNibble 32] ++
  Text.pack [] [] ++ [.add 7 64]

def first := Text.window 0 ++ [.cmpImm 6 1856,Text.lastNibble 0] ++
  Text.pack [.lea 10 {base := 2,disp := 64}] [.cmov .below 9 2] ++ [.cmov .below 2 10]

def second := Text.window 32 ++ [.hint {base := 9},Text.lastNibble 32] ++
  Text.pack [.add 9 64] [.add 7 64]

def third := Text.window 0 1 ++ [.hint {base := 2},Text.lastNibble 0 1] ++
  Text.pack [.add 2 64] []

def fourth := Text.window 32 1 ++ [Text.lastNibble 32 1] ++
  Text.pack [.add 1 64] [.sub 6 64]

def loop := Op.branch .above 339 true
def tail := Op.branch .atLeast 68 true
def reset : List Op := [.mov 7 1,.imm 2 1536,.imm 6 3584]

def body := entry ++ seed ++ warm 0 29 ++ Text.tables ++ head ++
  first ++ second ++ third ++ fourth ++ [loop] ++ reset ++ [tail]

def program := Guard.program ++ body

def bytes :=
  Text.constants.flatMap (fun v => (List.range 32).map fun i => (v i).toNat) ++
    assemble Text.constants.length program

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem linked :
    encodable Text.constants.length program = true ∧
    offset Text.constants.length program base = 1362 ∧
    bytes.take 1362 = Guard.bytes ∧ bytes.length = 2393 := by
  decide +kernel

end Accelerando.Utf8.Dual
