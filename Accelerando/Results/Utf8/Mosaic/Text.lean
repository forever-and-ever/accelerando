import Accelerando.Results.Utf8.Switch

namespace Accelerando.Utf8.Mosaic
open ISA X86 X86.Vex X86.SysV

def base := 386
def entry : List Op := [.cmpImm 6 704,.branch .below 0 true]
def prime : List Op := [.zero 0,.binary .bxor 0 0 0] ++ Text.tables ++ [.lea 8 ⟨7,-64,some 6⟩]
def seed := Text.first.dropLast
def limit : Op := .lea 6 {base := 8,disp := -640}

def slab (d : Int) (save : Bool) := Text.window d ++ [Text.lastNibble d] ++
  (if save then [.binary .bor 1 6 6] else []) ++ Text.pack [] []

def slabs (i : Nat) : Nat → List Op
  | 0 => []
  | k+1 => slab (32*(i : Int)) (decide (k = 0)) ++ slabs (i+1) k

def verdict : List Op := [.test 0,.branch .equal 560]
def reject : List Op := [.vzu,.ret]
def reserve : List Op := [.cmp 6 7,.branch .below 581]

def lift : Op := .add 7 256
def probe (second : Bool) : List Op :=
  let d : Int := if second then 128 else 0
  [if second then .load 1 {base := 7,disp := d} else .memory .bor 1 1 {base := 7},
   .load 2 {base := 7,disp := d+32},.memory .bor 1 1 {base := 7,disp := d+64},
   .memory .bor 2 2 {base := 7,disp := d+96},.binary .bor 1 1 2,
   .signs 1 1,.cmpImm 1 0]
def hit (second : Bool) :=
  if second then Op.branch .above 585 else .branch .above 435 true
def again : List Op := [.cmp 6 7,.branch .atLeast 562]

def finish : List Op := [lift,.lea 6 {base := 8,disp := 64},.diff 6 7,.branch .atLeast 68 true]
def adjust : List Op := [.add 7 128,.branch .atLeast 435 true]

def body := entry ++ prime ++ seed ++ [limit] ++ slabs 0 8 ++ verdict ++ reject ++ reserve ++
  [lift] ++ probe false ++ [hit false] ++ probe true ++ [hit true] ++ again ++ finish ++ adjust
def core := (Brake.program .h12).set 134 (.branch .above base true)
def program := core ++ body

def bytes := Text.constants.flatMap (fun v => (List.range 32).map fun i => (v i).toNat) ++
  assemble Text.constants.length program

set_option maxRecDepth 32768
set_option maxHeartbeats 14000000 in
theorem linked :
    encodable Text.constants.length program = true ∧
    offset Text.constants.length program Guard.base = 790 ∧
    offset Text.constants.length program Dual.base = 1362 ∧
    offset Text.constants.length program base = 2176 ∧
    (bytes.take 790) = Text.bytes ∧ bytes.length = 3195 := by decide +kernel

abbrev Leg (e : Slice.Entry) := (cursor e Text.constants).Track observe program
abbrev Trip (e : Slice.Entry) := (cursor e Text.constants).From observe program

private def keep (pc : Nat) := decide (pc < 113 ∨ 143 ≤ pc)

theorem enclave (e : Slice.Entry) :
    Cursor.Enclave (cursor e Text.constants) (Brake.program .h12) program keep := by
  refine island e ?_ (by decide +kernel)
  intro pc i inside found
  simp [keep] at inside
  apply Cursor.firstFetch
  rw [core,List.getElem?_set_ne (by omega)]
  exact found

theorem transfer {e : Slice.Entry} {s t : Vex.State} {pc : Nat} {tr : List Event}
    (inside : pc < 113 ∨ 143 ≤ pc) (run : Guard.Trip e pc s tr t) : Trip e pc s tr t :=
  (enclave e).run (by simpa [keep]) (run.extend (Brake.body .h12))

end Accelerando.Utf8.Mosaic
