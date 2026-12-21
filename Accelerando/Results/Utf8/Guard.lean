import Accelerando.Results.Utf8.Text

namespace Accelerando.Utf8.Guard
open X86.Vex

def base := 113
def short := Op.branch .below 0 true
def entry : List Op := [.cmpImm 6 512,short]

def scan : List Op :=
  [.load 0 {base := 7},.load 1 {base := 7,disp := 32}] ++
    (List.range 14).map (fun i => Op.memory .bor (i%2) (i%2)
      {base := 7,disp := (i+2:Nat)*32}) ++
    [.binary .bor 0 0 1,.signs 0 0,.cmpImm 0 0]

def escape := Op.branch .above 0 true
def done := Op.branch .equal 143
def test := scan ++ [escape,.sub 6 512,done]

def cycle := Op.branch .atLeast 115 true
def stride : List Op := [.add 7 512,.cmpImm 6 512,cycle]
def wrap := Op.branch .below 115 true
def clamp : List Op := [.lea 7 ⟨7,-512,some 6⟩,.imm 6 512,wrap]
def yes : List Op := [.imm 0 1,.vzu,.ret]

def body := entry ++ test ++ stride ++ clamp ++ yes
def program := Text.program ++ body

def bytes :=
  Text.constants.flatMap (fun v => (List.range 32).map fun i => (v i).toNat) ++
    assemble Text.constants.length program

set_option maxRecDepth 8192 in
theorem linked :
    encodable Text.constants.length program = true ∧
    offset Text.constants.length program base = 790 ∧
    bytes.take 790 = Text.bytes ∧ bytes.length = 993 := by
  decide +kernel

end Accelerando.Utf8.Guard
