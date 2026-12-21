import Accelerando.Results.Utf8.Brake.Count

open Accelerando.Utf8

def rows (q : Nat) :=
  let z := Dual.fork q
  [q,0,1,q/4,z-1,z,3*q/4,q-56,q-1].map fun j =>
    let k := Brake.count q j
    [q,j,k,Brake.instructions q k]

#eval IO.println (Lean.toJson ([4096,4097,1310720,1310721].flatMap rows)).compress
