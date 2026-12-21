import Accelerando.Results.Utf8.Dual.Layout
import Accelerando.ISA.Replant

namespace Accelerando.Utf8.Brake
open X86 X86.Vex
open Dual (base entry seed warm head third fourth loop reset tail ahead next depth)

def check : List Op := [.test 0,.branch .equal 343]
def stop : List Op := [.vzu,.ret]

/-- The checkpoint established zero. Replace the accumulator rather
    than merging the first signal into a known zero vector. -/
def fresh := Text.window 0 ++ [.cmpImm 6 1856,Text.lastNibble 0] ++
  (Text.pack [.lea 10 {base := 2,disp := 64}] [.cmov .below 9 2]).take 10 ++
  [.binary .plus 0 6 4]

def follow := (Text.window 32).take 1 ++ [.cmov .below 2 10] ++
  (Text.window 32).drop 1 ++ [Text.lastNibble 32,.hint {base := 9},
  .right 6 6 4,.right 7 7 4,.binary .above 4 4 15,.binary .shuffle 7 9 7,
  .add 9 64,.binary .shuffle 3 10 3,.binary .shuffle 6 11 6,
  .binary .band 6 6 7,.binary .band 6 6 3,.add 7 64,
  .binary .plus 6 6 4,.binary .bor 0 0 6]

def left := fresh ++ follow

def body := entry ++ seed ++ warm 0 29 ++ Text.tables ++ head ++
  check ++ stop ++ left ++ third ++ fourth ++ [loop] ++ reset ++ [tail]
def program := Guard.program ++ body

def bytes := Text.constants.flatMap (fun v => (List.range 32).map fun i => (v i).toNat) ++
  assemble Text.constants.length program

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem linked :
    encodable Text.constants.length program = true ∧
    offset Text.constants.length program base = 1362 ∧
    bytes.take 1362 = Guard.bytes ∧ bytes.length = 2400 := by
  decide +kernel

abbrev Path (e : SysV.Slice.Entry) := (cursor e Text.constants).Track observe program
abbrev Trip (e : SysV.Slice.Entry) := (cursor e Text.constants).From observe program

def record (p n i : Nat) := code check ++ group (p+Dual.low i) (ahead n i-Dual.low i) left ++
  group (p+Dual.high n i) (next n i-Dual.high n i) third ++ group (p+Dual.high n i) 0 fourth ++ code [loop]

def turns (p n i : Nat) : Nat → List Event
  | 0 => []
  | k+1 => record p n i ++ turns p n (i+1) k

def finish (p n k : Nat) :=
  if k < depth n then code check ++ code stop else Dual.resume p n

def route (p n k : Nat) := code entry ++ Dual.start p n ++ turns p n 0 k ++ finish p n k

end Accelerando.Utf8.Brake
