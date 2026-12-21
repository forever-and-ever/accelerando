import Accelerando.Results.Utf8.Text
import Accelerando.ISA.X86.Braid

namespace Accelerando.Utf8.Guard
open X86.Vex

def base := 113
def short := Op.branch .below 146 true
def entry : List Op := [.cmpImm 6 512,short]

def probe := Braid.train 7 .bor 7
def flag : List Op := [.binary .bor 0 0 1,.signs 0 0,.cmpImm 0 0]
def scan := probe ++ flag

def escape := Op.branch .above 0 true
def done := Op.branch .equal 143
def test := scan ++ [escape,.sub 6 512,done]

def cycle := Op.branch .atLeast 115 true
def stride : List Op := [.add 7 512,.cmpImm 6 512,cycle]
def wrap := Op.branch .below 115 true
def clamp : List Op := [.lea 7 ⟨7,-512,some 6⟩,.imm 6 512,wrap]
def yes : List Op := [.imm 0 1,.vzu,.ret]

def small : List Op := [.cmpImm 6 32,.branch .below 0 true]
def ends : List Op :=
  [.lea 1 ⟨7,-32,some 6⟩,.load 0 {base := 7},.memory .bor 0 0 {base := 1},
   .lea 2 {base := 7,disp := 32},.signs 0 0,.cmpImm 0 0]
def gap : List Op := [.branch .above 166,.cmp 2 1,.branch .atLeast 143]
def pair : List Op :=
  [.memory .bor 0 0 {base := 2},.memory .bor 0 0 {base := 1,disp := -32},
   .add 2 32,.sub 1 32,.cmp 2 1]
def testPair : List Op := [.branch .below 157,.signs 0 0,.cmpImm 0 0,.branch .equal 143]

def cut : List Op := [.cmpImm 6 128,.branch .atLeast 0 true,.cmpImm 6 35,.branch .below 0 true]
def init : List Op := [.zero 0,.binary .bxor 0 0 0] ++ Text.tables ++ [.lea 8 ⟨7,-32,some 6⟩]
def move : List Op := [.add 7 32,.cmp 7 8,.cmov .above 7 8]
def piece := Text.window 0 ++ [Text.lastNibble 0] ++ Text.pack [] []
def more := Op.branch .below 200
def conclude := Text.verdict {base := 7}

def body := entry ++ test ++ stride ++ clamp ++ yes ++
  small ++ ends ++ gap ++ pair ++ testPair ++ cut ++ init ++ Text.front ++
  move ++ piece ++ [more] ++ conclude ++ [.ret]
def program := Text.program ++ body

def bytes :=
  Text.constants.flatMap (fun v => (List.range 32).map fun i => (v i).toNat) ++
    assemble Text.constants.length program

set_option maxRecDepth 16384 in
theorem linked :
    encodable Text.constants.length program = true ∧
    offset Text.constants.length program base = 790 ∧
    bytes.take 790 = Text.bytes ∧ bytes.length = 1362 := by
  decide +kernel

end Accelerando.Utf8.Guard
