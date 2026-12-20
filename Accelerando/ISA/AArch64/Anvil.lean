import Accelerando.ISA.AArch64.Forms
import Accelerando.ISA.Spur

namespace Accelerando.AArch64.Anvil
open Spur Block

abbrev Reg := Nat
abbrev File (S : Type) := Reg → S
abbrev Ports := Nat × Bool

inductive Load
  | single | pair | wide

def Load.form : Load → Form
  | .single => .single
  | .pair => .pair
  | .wide => .wide

def Load.width : Load → Bool → Nat
  | .single,false | .pair,_ => 1
  | .wide,false => 2
  | _,_ => 0

/-- Each address operand may affect every byte selected. -/
structure Read (n c : Nat) (V S : Type) where
  kind : Load
  dst : Bool → Reg
  base : Reg
  index : Reg
  pick : Bool → S → S → Window n c
  take : Bool → S → S → (Fin c → List V) → S

structure Gate (S A : Type) where
  vector : Bool
  dst : Reg
  left : Reg
  right : Reg
  extra : Reg
  hint : S → A
  compute : S → S → A → S

inductive Code (n c : Nat) (V S A B : Type)
  | load (read : Read n c V S) (next : Code n c V S A B)
  | op (gate : Gate S A) (next : Code n c V S A B)
  | test (source : Reg) (take : S → B) (next : B → Code n c V S A B)
  | ret (source : Reg)

structure Event (n c : Nat) where
  form : Form
  args : List Reg
  dst : List Reg := []
  rows : Bool → Window n c := fun _ _ => []

structure Execution (n c : Nat) (S : Type) where
  value : S
  path : List (Event n c)

variable {n c : Nat} {V S A B T : Type}

def Execution.prepend (e : Event n c) (r : Execution n c S) : Execution n c S :=
  {r with path := e :: r.path}

def put (dst : Reg) (v : T) (s : File T) : File T :=
  fun i => if i = dst then v else s i

def putPair (dst : Bool → Reg) (v : Bool → T) (s : File T) : File T :=
  put (dst false) (v false) (put (dst true) (v true) s)

namespace Read
variable (r : Read n c V S)

def select (b : Bool) (u v : S) : Window n c :=
  fun j => ((r.pick b u v) j).take (r.kind.width b)

def event (s : File S) : Event n c :=
  ⟨r.kind.form,[r.base,r.index],[r.dst false,r.dst true],
    fun b => r.select b (s r.base) (s r.index)⟩

def step (x : Input n c V) (s : File S) : File S :=
  putPair r.dst (fun b => r.take b (s r.base) (s r.index)
    (Expr.cells x ((r.event s).rows b))) s

end Read

namespace Gate
variable (g : Gate S A)

def event (n c : Nat) : Event n c :=
  {form := if g.vector then .vector else .integer,
   args := [g.left,g.right,g.extra], dst := [g.dst]}

def step (s : File S) : File S :=
  put g.dst (g.compute (s g.left) (s g.right) (g.hint (s g.extra))) s

end Gate

/-- Concrete interpretation: no timing inputs, dependence trees,
    branch labels or externally supplied footprints. -/
def run (x : Input n c V) : Code n c V S A B → File S → Execution n c S
  | .load r next,s => Execution.prepend (r.event s) (run x next (r.step x s))
  | .op g next,s => Execution.prepend (g.event n c) (run x next (g.step s))
  | .test i pick next,s =>
    Execution.prepend {form := .choice,args := [i]} (run x (next (pick (s i))) s)
  | .ret i,s => ⟨s i,[{form := .ret,args := [i]}]⟩

end Accelerando.AArch64.Anvil
