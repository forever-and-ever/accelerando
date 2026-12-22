import Accelerando.Schedule.Grant
import Accelerando.ISA.X86.AVX2

namespace Accelerando.Zen2.Mill
open Joint X86.AVX2

inductive Port where
  | front | vector | bytes | arithmetic | branch | address | read | write | shuffle | clear
  deriving DecidableEq, Repr

abbrev Reg := Fin 34

def supply (u : Port) (_ : Nat) : Nat := match u with
  | .front => 5
  | .vector => 4
  | .bytes => 32
  | .arithmetic | .address => 3
  | .read => 2
  | _ => 1

def fetch (n : Nat) (v : Bool) : Route Port :=
  ⟨1,[⟨.front,0,1⟩,⟨.bytes,0,n⟩] ++ if v then [⟨.vector,0,1⟩] else []⟩

def ymm (i : Nat) : Reg := Fin.ofNat _ (17+i)
def zf : Reg := 16

def project (shared : Bool) : Insn → Instruction Reg Port
  | .read _ v k => ⟨fetch (if k = 0 then 5 else 6) true,
      ⟨5,[⟨.read,0,1⟩,⟨.address,0,1⟩,⟨.shuffle,4,1⟩]⟩,[7],[ymm v]⟩
  | .write v k => ⟨fetch (if k = 0 then 4 else 5) true,
      ⟨1,[⟨.write,0,1⟩,⟨.address,0,1⟩]⟩,[2,ymm v],[]⟩
  | .indexedRead _ v _ k => ⟨fetch (if k = 0 then 6 else 7) true,
      ⟨5,[⟨.read,0,1⟩,⟨.address,0,1⟩,⟨.shuffle,4,1⟩]⟩,[7,0],[ymm v]⟩
  | .indexedWrite v _ k => ⟨fetch (if k = 0 then 5 else 6) true,
      ⟨1,[⟨.write,0,1⟩,⟨.address,0,1⟩] ++ if shared then [⟨.read,0,1⟩] else []⟩,[2,0,ymm v],[]⟩
  | .clear => ⟨fetch 2 false,⟨1,[⟨.arithmetic,0,1⟩]⟩,[],[0,zf]⟩
  | .pad => ⟨fetch 14 false,⟨1,[]⟩,[],[]⟩
  | .cmp _ => ⟨fetch 6 false,⟨1,[⟨.arithmetic,0,1⟩]⟩,[0],[zf]⟩
  | .add r n => ⟨fetch (if n < 128 then 4 else 7) false,
      ⟨1,[⟨.arithmetic,0,1⟩]⟩,[Fin.ofNat _ r],[Fin.ofNat _ r,zf]⟩
  | .sub _ => ⟨fetch 4 false,⟨1,[⟨.arithmetic,0,1⟩]⟩,[6],[6,zf]⟩
  | .jne => ⟨fetch 2 false,⟨1,[⟨.branch,0,1⟩]⟩,[zf],[]⟩
  | .vzu => ⟨fetch 3 true,⟨1,[⟨.clear,0,1⟩]⟩,[],[]⟩
  | .ret => ⟨fetch 1 false,⟨5,[⟨.read,0,1⟩,⟨.address,0,1⟩,⟨.branch,0,1⟩]⟩,[4],[4,33]⟩

abbrev expand := project true

abbrev Script := Scoreboard.Tile Reg Port
abbrev Board := Scoreboard.File Reg Nat

def tickets (xs : Image) := Scoreboard.jobs (xs.map expand)

end Accelerando.Zen2.Mill
