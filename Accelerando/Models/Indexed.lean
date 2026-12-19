import Accelerando.Models.Rendezvous

namespace Accelerando.AArch64.Indexed

/- Control adapter for loops with an inclusive-zero, exclusive-4096 byte
   index. A tile is checked once then translated by its stride. -/
private structure Tile where
  index : List (Nat × Nat) := [(5,0)]
  ops : Array Op := #[]
  loads : Array Sector := #[]
  stores : Array Nat := #[]

private def reg (r : Nat) := if r == 5 then 5 else 39 + r

private def append (tile : Tile) (w : Nat) : Option Tile := do
  let d := w % 32
  let n := w / 32 % 32
  let m := w / 65536 % 32
  if w &&& 0xffc003e0 == 0x910000a0 then
    let off := w / 1024 % 4096
    guard (5 ≤ d && d ≤ 12 && off > 0 && off % 16 == 0 && tile.index.lookup 5 == some 0)
    let op : Op := {bytes := 4, pipe := .integer, data := [5], destinations := [reg d]}
    return {tile with index := (d,off) :: tile.index, ops := tile.ops.push op}
  if w &&& 0xffe0fc00 == 0x6e201c00 then
    guard (d < 8 || d ≥ 16)
    return {tile with ops := tile.ops.push (service16 (.mix 16 d n m))}
  guard (w &&& 0xffa0fc00 == 0x3ca06800)
  let off ← tile.index.lookup m
  if w &&& 0x400000 != 0 then
    guard (1 ≤ n && n ≤ 4 && (d < 8 || d ≥ 16))
    let op := {service16 (.load 16 d n off) with indexed := true, address := [n,reg m]}
    return {tile with loads := tile.loads.push (n,off/16), ops := tile.ops.push op}
  guard (n == 0)
  let op := {service16 (.store 16 d n off) with indexed := true, address := [n,reg m]}
  return {tile with stores := tile.stores.push (off/16), ops := tile.ops.push op}

private def words : List Nat → Option (List Nat)
  | [] => some []
  | a::b::c::d::bs => do
    guard (a < 256 && b < 256 && c < 256 && d < 256)
    return (a + 256 * (b + 256 * (c + 256 * d))) :: (← words bs)
  | _ => none

def project (bytes : List Nat) : Option Schedule := do
  let 0xd2800005 :: rest ← words bytes | none
  let branch :: 0xf14004bf :: rev := rest.reverse | none
  let some (.bne back) := decodeWord branch | none
  guard (0 < back && back ≤ rev.length + 1)
  let padding := rev.drop (back-1)
  guard (padding.all (· == 0xd503201f))
  let tile ← ((rev.take (back-1)).reverse).foldlM append {}
  let stride ← tile.index.lookup 5
  guard (0 < stride && 4096 % stride == 0)
  let sectors := stride / 16
  guard (tile.loads.all (fun k => k.2 < sectors) && tile.stores.all (· < sectors))
  let count := 4096 / stride
  let setup := service16 (.init 0) :: padding.map (fun _ => {bytes := 4, pipe := .integer})
  let cmp : Op := {bytes := 4, pipe := .integer, data := [5], destinations := [6]}
  let body := tile.ops.toList ++ [cmp, service16 (.bne back)]
  let stores := (List.range count).flatMap fun i => tile.stores.toList.map (i * sectors + ·)
  let loads := (List.range count).flatMap fun i =>
    tile.loads.toList.map fun (b,k) => (b,i * sectors + k)
  return {ops := setup ++ (List.replicate count body).flatten, stores, loads, narrow := 0}

end Accelerando.AArch64.Indexed
