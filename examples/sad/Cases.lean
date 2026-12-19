import Accelerando.Specs.Sad

open Accelerando.Sad

def mem (seed : Nat) : Memory :=
  fun i => if seed == 0 then 0 else if seed == 1 then
    (if i < 4096 then 0 else 255)
  else BitVec.ofNat 8 (seed * (i * 13 + i / 39) + i * i / 17)

def vectors : List (Nat × Int × Nat × Int) := [
  (1024, 16, 4096, 16),
  (1025, 32, 4097, 32),
  (1024, 32, 4097, 19),
  (1024, 0, 4096, 0),
  (1024, 17, 1024, 17),
  (1023, 15, 1027, 15),
  (1025, -31, 4097, -33),
  (6400, -48, 4401, 31),
  (4097, 32, 4609, 32)]

def main : IO Unit := do
  for (a,s,b,t) in vectors do
    for seed in List.range 12 do
      IO.println s!"{a} {s} {b} {t} {seed} {score ⟨a,s⟩ ⟨b,t⟩ (mem seed)}"
