import Accelerando.Models.Footprint

namespace Accelerando.AArch64.Counted

/- Trace adapter for compiler loops with biased page pointers and a byte
   countdown. Not an execution proof. Normalize each pointer to the start
   of the iteration. Check the resulting accesses with the ordinary scan. -/

private def words : List Nat → Option (List Nat)
  | [] => some []
  | a::b::c::d::bs => do
    guard (a < 256 && b < 256 && c < 256 && d < 256)
    return (a + 256 * (b + 256 * (c + 256 * d))) :: (← words bs)
  | _ => none

private structure Loop where
  path : Array Insn := #[]
  extra : Array (List Nat) := #[]
  updated : List Nat := []
  decremented : Bool := false

private def Loop.emit (l : Loop) (i : Insn) (src : List Nat := []) :=
  {l with path := l.path.push i, extra := l.extra.push src}

private def Loop.bump (l : Loop) (b stride : Nat) :=
  {l.emit (.add b stride) with updated := b :: l.updated}

private def step (bases : List Nat) (stride : Nat) (l : Loop) (w : Nat) :
    Option Loop := do
  let d := w % 32
  let n := w / 32 % 32
  let m := w / 65536 % 32
  let t := w / 1024 % 32
  if w == 0xf10001ad + stride * 1024 then
    guard (!l.decremented)
    return {l.emit .dec with decremented := true}
  if w &&& 0xffe0fc00 == 0x6e201c00 then return l.emit (.mix 16 d n m)
  if w &&& 0xffe0fc00 == 0x04203800 then return l.emit (.mix 16 d n m) [7+d]
  guard (8 ≤ n && n ≤ 12)
  let b ← bases[n-8]?
  guard (!l.updated.contains b)
  if w == 0x91000000 + stride * 1024 + 33 * n then return l.bump b stride
  let post := w &&& 0xff800000 == 0xac800000
  let encoding := if post then 0xac800000 + stride / 16 * 32768
                  else 0xad000000 + (128 - stride / 32) * 32768
  guard (w &&& 0xffbf8000 == encoding)
  let off := if post then stride / 2 else 0
  let access := if w &&& 0x400000 == 0 then Insn.storePair d t b off
                else Insn.loadPair d t b off
  let next := l.emit access
  return if post then next.bump b stride else next

/-- The five live base copies are a permutation of X0–X4. The originals
    are dead, so assign each copy the same dependency ID as its input.
    Post-index updates split for scheduling, not retirement. -/
def project (bytes : List Nat) : Option (Footprint × Nat) := do
  let code ← words bytes
  let some (.bne back) := decodeWord (← code.getLast?) | none
  guard (back + 7 ≤ code.length)
  let header := code.length - back - 1
  let bias := (← code[0]?) / 1024 % 4096
  guard ((bias == 16 || bias == 32) && (← code[5]?) == 0x5282000d)
  let mut bases := []
  for i in [0:5] do
    let w ← code[i]?
    let b := w / 32 % 32
    guard (b ≤ 4 && !bases.contains b && w == 0x91000008 + bias * 1024 + 32 * b + i)
    bases := bases ++ [b]
  let padding := (code.take header).drop 6
  guard (padding.all (· == 0xd503201f))
  let stride := bias * 2
  let n := 4096 / stride
  let loop ← ((code.drop header).take back).foldlM (step bases stride) {}
  guard (loop.decremented && loop.updated.length == 5)
  let path := (List.replicate n (loop.path.toList ++ [.bne back])).flatten
  let extra := (List.replicate n (loop.extra.toList ++ [[]])).flatten
  let t ← footprint (.init n :: path)
  let setup := bases.map (fun b => service16 (.add b bias)) ++ [service16 (.init n)] ++
    padding.map (fun _ => {bytes := 4, pipe := .integer})
  let ops := List.zipWith (fun (op : Op) src => {op with data := src ++ op.data})
    t.ops.tail extra
  return ({ t with ops := setup ++ ops }, header + n * (back + 1))

end Accelerando.AArch64.Counted
