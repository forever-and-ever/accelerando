import Accelerando.Results.Utf8.Dual.Layout
import Accelerando.ISA.Replant

namespace Accelerando.Utf8.Brake
open X86 X86.Vex
open Dual (base entry point warm head third fourth reset tail ahead next depth)

def check (z : Pitch) : List Op := [.test 0,.branch .equal (z.pc+4)]
def stop : List Op := [.vzu,.ret]

/-- The checkpoint established zero. Replace the accumulator rather
    than merging the first signal into a known zero vector. -/
def fresh (z : Pitch) := Text.window 0 ++ [.cmpImm 6 (64+64*z.lead),Text.lastNibble 0] ++
  (Text.pack [.lea 10 {base := 2,disp := 64}] [.cmov .below 9 2]).take 10 ++
  [.binary .plus 0 6 4]

def follow := (Text.window 32).take 1 ++ [.cmov .below 2 10] ++
  (Text.window 32).drop 1 ++ [Text.lastNibble 32,.hint {base := 9},
  .right 6 6 4,.right 7 7 4,.binary .above 4 4 15,.binary .shuffle 7 9 7,
  .add 9 64,.binary .shuffle 3 10 3,.binary .shuffle 6 11 6,
  .binary .band 6 6 7,.binary .band 6 6 3,.add 7 64,
  .binary .plus 6 6 4,.binary .bor 0 0 6]

def left (z : Pitch) := fresh z ++ follow
def loop (z : Pitch) := Op.branch .above z.pc true

def body (z : Pitch) := entry ++ point z ++ warm 0 (z.lead+1) ++ Text.tables ++ head ++
  check z ++ stop ++ left z ++ third ++ fourth ++ [loop z] ++ reset ++ [tail]
def program (z : Pitch) := Guard.program ++ body z

def bytes (z : Pitch) := Text.constants.flatMap (fun v => (List.range 32).map fun i => (v i).toNat) ++
  assemble Text.constants.length (program z)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem linked (z : Pitch) :
    encodable Text.constants.length (program z) = true ∧
    offset Text.constants.length (program z) base = 1362 ∧
    (bytes z).take 1362 = Guard.bytes ∧ (bytes z).length = 2008+14*z.lead := by
  cases z <;> decide +kernel

abbrev Path (z : Pitch) (e : SysV.Slice.Entry) := (cursor e Text.constants).Track observe (program z)
abbrev Trip (z : Pitch) (e : SysV.Slice.Entry) := (cursor e Text.constants).From observe (program z)

def record (z : Pitch) (p n i : Nat) := code (check z) ++ group (p+Dual.low i) (ahead n i z-Dual.low i) (left z) ++
  group (p+Dual.high n i) (next n i z-Dual.high n i) third ++ group (p+Dual.high n i) 0 fourth ++ code [loop z]

def turns (z : Pitch) (p n i : Nat) : Nat → List Event
  | 0 => []
  | k+1 => record z p n i ++ turns z p n (i+1) k

def finish (z : Pitch) (p n k : Nat) :=
  if k < depth n then code (check z) ++ code stop else Dual.resume p n

def route (z : Pitch) (p n k : Nat) := code entry ++ Dual.start p n z ++ turns z p n 0 k ++ finish z p n k

end Accelerando.Utf8.Brake
