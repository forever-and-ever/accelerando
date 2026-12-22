import Accelerando.ISA.X86.Vex
import Accelerando.Results.Utf8.Lanes

namespace Accelerando.Utf8.Text
open X86.Vex X86.Packed

def constants : List Stream :=
  [table high,table low,table current,fill 15,fill 255,fill 240,fill 239,flush]

def entry : List Op := [.zero 0,.binary .bxor 0 0 0,.cmpImm 6 128]
def direct := Op.branch .atLeast 14

def copy : List Op :=
  [.mov 1 6,.mov 6 7,.lea 7 ⟨4,-128,none⟩,
   .store {base := 7} 0,.store {base := 7,disp := 32} 0,
   .store {base := 7,disp := 64} 0,.store {base := 7,disp := 96} 0,
   .movsb,.lea 7 ⟨4,-128,none⟩,.imm 6 128]

def size : Op := .cmpImm 6 1600
def skip := Op.branch .below 22
def seed : List Op := [.mov 1 7,.lea 8 {base := 7,disp := 1600}]
def warm : List Op := [.hint {base := 1},.add 1 64,.cmp 1 8]
def advance := Op.branch .below 18

def tables : List Op :=
  [.literal 9 0,.literal 10 1,.literal 11 2,.literal 12 3,
   .literal 13 4,.literal 14 5,.literal 15 6]

def setup : List Op := .imm 2 1536 :: tables ++ [.lea 8 ⟨7,-64,some 6⟩]

def bridge : List Op :=
  [.load 2 {base := 7},.permute 1 2 2 8,.align 3 2 1 15,.align 4 2 1 14,.align 5 2 1 13]

def window (d : Int) (reg : Nat := 7) : List Op :=
  [.memory .band 6 14 {base := reg,disp := d},.memory .band 7 14 {base := reg,disp := d-1},
   .memory .avg 4 13 {base := reg,disp := d-2},.memory .high 4 4 {base := reg,disp := d-3}]

def lastNibble (d : Int) (reg : Nat := 7) : Op := .memory .band 3 12 {base := reg,disp := d-1}

def pack (u v : List Op) : List Op :=
  [.right 6 6 4,.right 7 7 4] ++ u ++
  [.binary .above 4 4 15,.binary .shuffle 7 9 7,.binary .shuffle 3 10 3,.binary .shuffle 6 11 6] ++ v ++
  [.binary .band 6 6 7,.binary .band 6 6 3,.binary .plus 6 6 4,.binary .bor 0 0 6]

def front : List Op := bridge ++
  [.binary .band 7 14 3,.binary .band 6 14 2,.binary .avg 4 13 4,
   .binary .high 4 4 5,.binary .band 3 12 3] ++ pack [] []

def rest : List Op := window 32 ++ [lastNibble 32] ++ pack [] [] ++ [.add 7 64,.sub 6 64]

def first := front ++ rest

def left : List Op :=
  window 0 ++ [size,lastNibble 0] ++ pack [.cmov .below 2 0] [.hint ⟨7,0,some 2⟩] ++
  [.add 7 64]

def right : List Op :=
  window (-32) ++ [.cmp 7 8,lastNibble (-32)] ++ pack [.cmov .above 7 8] [.sub 6 64]

def turn := left ++ right
def again := Op.branch .above 68 true
def verdict (a : Addr) : List Op :=
  [.load 2 a,.subtract 4 2 7,.binary .bor 0 0 4,.test 0,.sete,.vzu]

def finish := verdict {base := 8,disp := 32}

def program := entry ++ [direct] ++ copy ++ [size,skip] ++ seed ++ warm ++ [advance] ++
  setup ++ first ++ turn ++ [again] ++ finish ++ [.ret]

def bytes :=
  constants.flatMap (fun v => (List.range 32).map fun i => (v i).toNat) ++
    assemble constants.length program

theorem linked : encodable constants.length program = true ∧ bytes.length = 790 := by
  decide +kernel

end Accelerando.Utf8.Text
