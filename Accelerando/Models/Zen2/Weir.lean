import Accelerando.ISA.X86.Effect
import Accelerando.Schedule.Probe

namespace Accelerando.Zen2.Weir
open Joint X86.Vex

inductive Port where
  | front | vector | bytes | integer | branch | address | load | logic | packed | clear | blocked
  deriving DecidableEq, Repr

def supply (u : Port) (_ : Nat) : Nat := match u with
  | .front => 5
  | .vector | .logic => 4
  | .bytes => 32
  | .integer | .address => 3
  | .load | .packed => 2
  | .branch | .clear => 1
  | .blocked => 0

abbrev Reg := Fin 34
abbrev Tape := Station.Tape Nat Reg Port
abbrev Tile := Scoreboard.Tile Reg Port
abbrev Board := Scoreboard.File Reg Nat

def g (i : Nat) : Reg := Fin.ofNat _ i
def cc : Reg := 16
def v (i : Nat) : Reg := Fin.ofNat _ (i+17)
def tmp : Reg := 33

def address (a : Addr) := (a.base :: a.index.toList).map g

def vector : Op → Bool
  | .literal .. | .load .. | .store .. | .memory .. | .subtract .. | .binary ..
    | .permute .. | .align .. | .right .. | .test .. | .signs .. | .vzu => true
  | _ => false

def sources : Op → List Reg
  | .zero .. | .imm .. | .literal .. => []
  | .shr r _ | .shl r _ | .mov _ r | .cmpImm r _ | .add r _ | .sub r _ => [g r]
  | .lea _ a | .hint a | .load _ a => address a
  | .diff a b | .cmp a b => [g a,g b]
  | .cmov _ d r => [cc,g d,g r]
  | .branch .. => [cc]
  | .store a r => v r :: address a
  | .movsb => [1,6,7]
  | .subtract _ r _ | .memory _ _ r _ => [tmp,v r]
  | .binary _ _ a b | .permute _ a b _ | .align _ a b _ => [v a,v b]
  | .signs _ a | .right _ a _ | .test a => [v a]
  | .sete => [cc,g 0]
  | .vzu => (List.range 16).map v
  | .ret => [g 4]

def targets (o : Op) :=
  o.gOut.map g ++ o.vOut.map v ++ match o with
    | .diff .. | .shr .. | .shl .. => [cc]
    | .zero .. | .add .. | .sub .. | .cmp .. | .cmpImm .. | .test .. => [cc]
    | .ret => [g 4]
    | _ => []

def unit (u : Port) (n : Nat := 1) : Draw Port := ⟨u,0,n⟩

def rename (o : Op) : Route Port :=
  ⟨1,[unit .front,unit .bytes o.width] ++ if vector o then [unit .vector] else []⟩

def read (split : Bool) : Route Port :=
  let size := split.toNat+1
  ⟨5+2*split.toNat,[unit .load size,unit .address size]⟩

def execute (split : Bool) : Op → Route Port
  | .branch .. => ⟨1,[unit .branch]⟩
  | .hint .. => ⟨1,[unit .address]⟩
  | .load .. => read split
  | .literal .. => read false
  | .signs .. | .permute .. => ⟨3,[unit .logic,unit .packed]⟩
  | .align .. | .right .. | .subtract .. => ⟨1,[unit .logic,unit .packed]⟩
  | .binary k .. | .memory k .. =>
    ⟨1,[unit .logic] ++ if k == .shuffle || k == .avg || k == .subs then [unit .packed] else []⟩
  | .test .. => ⟨3,[unit .logic]⟩
  | .vzu => ⟨1,[unit .clear]⟩
  | .ret => ⟨5,[unit .load,unit .address,unit .branch]⟩
  | .movsb | .store .. => ⟨1,[unit .blocked]⟩
  | _ => ⟨1,[unit .integer]⟩

/-- Input lines relative to the aligned origin. Crossing offset 32
    by one byte makes the split load a simultaneous two-port job. -/
def observe (base : Nat) : Touch → Probe Nat
  | .fetch a => .request (a/64-base)
  | .read a =>
    let j := a/64-base
    .demand (if a%64 ≤ 32 then [j] else [j,j+1])
  | _ => .quiet

def splitAt : Touch → Bool
  | .read a => 32 < a%64
  | _ => false

def decode (o : Op) (split : Bool) (tag : Probe Nat) : Tape :=
  let op := fun front => Instruction.mk front (execute split o) (sources o) (targets o)
  let pair := fun regs => [Station.mk ⟨rename o,read split,regs,[tmp]⟩ tag,
    Station.mk (op ⟨1,[]⟩) .quiet]
  match o with
  | .memory _ _ _ addr => pair (address addr)
  | .subtract .. => pair []
  | _ => [⟨op (rename o),tag⟩]

def project (b : Nat) (e : Event) := decode e.op (splitAt e.touch) (observe b e.touch)

def tape (b : Nat) (es : List Event) := es.flatMap (project b)

end Accelerando.Zen2.Weir
