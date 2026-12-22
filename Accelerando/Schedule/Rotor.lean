import Std

namespace Accelerando.Joint.Rotor

abbrev Phase := Fin 3

/-- A loses to C on path zero and to B on path three. The number
    of logical results, not the byte width, distinguishes a pair. -/
def collides (a b c : Bool) := c || (a && b)

structure Wave where
  a : Nat
  b : Nat
  c : Nat
  replay : Option Bool := none
  deriving Repr

def grant (time : Nat) (replay : Option Bool) (a b c : Bool) : Wave :=
  match replay with
  | none =>
    if collides a b c then ⟨time+2,time,time,some a⟩
    else ⟨time,time,time,none⟩
  | some old => ⟨if collides a b old then time+3 else time,time,time+2,none⟩

def turn (p : Phase) (time : Nat) (echo : Option Bool) (a b c : Bool) : Wave :=
  match p.val with
  | 0 => grant time echo a b c
  | 1 =>
    let w := grant time echo b c a
    ⟨w.c,w.a,w.b,w.replay⟩
  | _ =>
    let w := grant time echo c a b
    ⟨w.b,w.c,w.a,w.replay⟩

/-- Dynamic *access* order, not instruction order. A vacancy absorbs
    a replay. Pending notices after the last wave generate no new jobs. -/
def issue (p : Phase) : Nat → Option Bool → Option Bool → List Bool → List Nat
  | _,_,_,[] => []
  | t,_,_,[_] => [t]
  | t,_,_,[x,y] =>
    let w := turn p t none x y false
    [w.a,w.b]
  | t,current,waiting,x::y::z::rest =>
    let w := turn p t current x y z
    w.a :: w.b :: w.c :: issue p (t+1) waiting w.replay rest

theorem same_size (p : Phase) (t : Nat) (a b : Option Bool) (xs : List Bool) :
    (issue p t a b xs).length = xs.length := by
  induction t,a,b,xs using issue.induct p <;> try rfl
  next t a b x y z rest w ih => exact congrArg (· + 3) ih

def releases (p : Phase) (xs : List Bool) := issue p 0 none none xs

/-- Counterfactual: lose now, contend for the ports later, but send
    no advance warning. -/
def direct (p : Phase) : Nat → List Bool → List Nat
  | t,x::y::z::rest =>
    let w := turn p t none x y z
    w.a :: w.b :: w.c :: direct p (t+1) rest
  | t,xs => issue p t none none xs

end Accelerando.Joint.Rotor
