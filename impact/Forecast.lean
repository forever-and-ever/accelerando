import Accelerando.Models.Zen2.HotV1

/- Hand translation of blocks.S, from entry through *_end.
   These are model forecasts, not verified instruction decodings. -/
open Accelerando Accelerando.Zen2.HotV1

def showCost (name : String) (ops : List Op) : IO Unit := do
  let c := measure ops
  IO.println s!"{name}: {c.issued} instructions, {c.bytes} bytes, {c.loads} reads, {c.stores} stores, {c.vec} vector, span {c.span}, cost {c.cycles}"

-- Registers 0–7 track YMM values. 8 and 9 are the pointers, 10 the
-- count and its loop condition, 11 the final scalar result/condition.
def alu (bytes dst : Nat) (data : List Nat := []) : Op :=
  { bytes, pipe := .integer, data, destinations := [dst] }

def vec (bytes dst : Nat) (data : List Nat) : Op :=
  { bytes, pipe := .vector, data, destinations := [dst] }

def repeatBody (count : Nat) (body : List Op) : List Op :=
  (List.replicate count body).flatten

def alignedPrefix (split : Bool) : List Op :=
  [{ bytes := 4, pipe := .move, reads := 1, address := [8], destinations := [0] },
   { (vec 8 0 [0]) with reads := if split then 2 else 1, address := [8] },
   alu 4 8 [8], alu 4 8 [8], alu 5 10] ++
  ((List.range 3).map fun i =>
    { bytes := if i = 0 then 4 else 5, pipe := .move, reads := 1,
      address := [8], destinations := [i+1] }) ++
  ((List.range 4).map fun i =>
    { (vec (if i = 0 then 5 else 8) i [i]) with reads := 1, address := [8] }) ++
  [alu 7 8 [8]]

def ascii (fold split : Bool) : List Op :=
  (if fold then alignedPrefix split else
    [alu 5 10] ++ ((List.range 4).map fun i => vec 4 i [])) ++
  repeatBody (if fold then 15 else 16) (((List.range 8).map fun i =>
     { (vec (if i = 0 then 4 else if i < 4 then 5 else 8) (i%4) [i%4]) with
       reads := if split && !fold then 2 else 1, address := [8] }) ++
    [alu 7 8 [8], alu 3 10 [10], { bytes := 2, pipe := .branch, data := [10] }]) ++
  [vec 4 0 [0,2], vec 4 1 [1,3], vec 4 0 [0,1], vec 4 11 [0], alu 2 11 [11], alu 3 11 [11]]

def hex : List Op :=
  [{ bytes := 8, pipe := .move, reads := 1, destinations := [6] },
   { bytes := 8, pipe := .move, reads := 1, destinations := [7] },
   alu 5 10] ++
  repeatBody 32 (((List.range 8).flatMap fun i =>
    [{ (vec (if i = 0 then 5 else 6) 0 []) with reads := 1, address := [8] },
     vec 4 0 [0,7], vec 5 0 [0], vec 5 0 [6,0],
     { bytes := if i = 0 then 4 else if i < 4 then 5 else 8, pipe := .move,
       writes := 1, address := [9], data := [0] }]) ++
    [alu 7 8 [8], alu 7 9 [9], alu 3 10 [10], { bytes := 6, pipe := .branch, data := [10] }])

def main : IO Unit := do
  showCost "eight" (ascii false false)
  showCost "eight (split)" (ascii false true)
  showCost "fold16 (0)" (ascii true false)
  showCost "fold16 (16)" (ascii true true)
  showCost "mul8" hex
