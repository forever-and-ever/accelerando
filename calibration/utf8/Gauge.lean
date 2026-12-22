import Accelerando.Results.Utf8.Mosaic.Gauge

open Accelerando.Utf8.Mosaic.Gauge

def profile (data : ByteArray) :=
  let sign := cache (fun i => (data[i]?.getD 0).toBitVec) data.size
  let price (wide : Bool) := (List.range 20).map fun k => threshold (lookup sign) data.size wide (k+2)
  (data.size,price false,price true)

def main (args : List String) : IO Unit := do
  for path in args do
    let data ← IO.FS.readBinFile path
    IO.println (Lean.toJson (profile data)).compress
