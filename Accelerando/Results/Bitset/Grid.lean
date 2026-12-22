import Accelerando.Results.Bitset.Period

namespace Accelerando.Bitset.Spatial.Body
open AArch64.Block

private def bytes (w : Nat) := [w%256,w/256%256,w/65536%256,w/16777216]

private def bankBase (block arg : Nat) :=
  match block with
  | 0 => arg
  | 1 => 11 + arg
  | _ => if arg = 0 then 14 else 15 + arg

private def setup :=
  bytes 0xaa0303ef ++ [1,2].flatMap fun b => (List.range 3).flatMap fun arg =>
    bytes (0x91000000 + 1024 * (b*512) + 32 * arg + bankBase b arg)

private def move (i : Nat) : Insn → Insn
  | .load how d b off => .load how d (bankBase (i/4) b) (i%4*128 + off)
  | .store how s b off => .store how s (bankBase (i/4) b) (i%4*128 + off)
  | x => x

private def safe : Insn → Bool
  | .load (.pair s) d .. => d < 11 && s < 11
  | .load .x d .. | .mix false _ d .. => d < 11
  | _ => true

theorem addresses : ∀ i ∈ List.range 12, 512*(i/4) + i%4*128 = 128*i ∧
    128*i%128 = 0 ∧ 128*i + 32 ≤ 1440 := by decide +kernel

/-- Compare groups, not just normalized beats. In particular STP Q
    may not be replaced by two STR Qs with the same offsets. -/
def linked (b : Body) (code : List Nat) : Bool := Id.run do
  let n := b.kernel.bytes.length - 4
  let body := (code.drop setup.length).take (12*n)
  let back := 0x54000001 + 32 * (2^19 - (3*n+1))
  let finish := bytes 0xf10005ef ++ bytes back ++ AArch64.AAPCS64.ret
  unless code.length == setup.length + 12*n + finish.length &&
    code == setup ++ body ++ finish do return false
  let some original := instructions b.kernel.bytes | return false
  unless original.flatten.all safe do return false
  return (List.range 12).all fun i =>
    let copy := (body.drop (i*n)).take n
    instructions (copy ++ AArch64.AAPCS64.ret) == some (original.map (List.map (move i)))

end Accelerando.Bitset.Spatial.Body
