import Accelerando.Schedule.Grant

namespace Accelerando.Joint.Scoreboard
variable {A K R : Type}

/-- One bit per row: pay the loop controls here? -/
def switches (g t : Nat) :=
  (List.replicate t (List.replicate (g-1) false ++ [true])).flatten

theorem switches_length (g t : Nat) (pos : 0 < g) : (switches g t).length = t*g := by
  induction t with
  | zero => simp [switches]
  | succ t ih =>
    simp only [switches,List.replicate_succ,List.flatten_cons,List.length_append,
      List.length_cons,List.length_nil,List.length_replicate] at ih ⊢
    rw [ih,Nat.succ_mul]
    omega

/-- A local purchase for each kind of row. The first purchase also
    funds setup and the last one includes the return. -/
structure Refrain (A K R : Type) where
  width : Nat
  intro : List (Instruction K R)
  spine : A → List (Instruction K R)
  exit : List (Instruction K R)
  tile : Bool → A → Bool → Tile K R

namespace Refrain
variable (r : Refrain A K R)

def bar (first : Bool) (x : A) (last : Bool) :=
  (if first then r.intro else []) ++ r.spine x ++ if last then r.exit else []

def song (first : Bool) (xs : List A) :=
  (if first then r.intro else []) ++ xs.flatMap r.spine ++ r.exit

def play (a : Nat) (first : Bool) : List A → Tile K R
  | [] => []
  | b :: bs => stretch a a (r.tile first b bs.isEmpty) ++ play (a+r.width) false bs

variable [DecidableEq K] [DecidableEq R]

theorem composed {rail : Rail R} {age lag : Nat} {seam : File K Nat}
    (ok : ∀ t first x last, Grant rail age lag t r.width (if first then empty 0 else seam) seam
      (stretch t t (r.tile first x last)) (r.bar first x last))
    (a : Nat) (first : Bool) (b : A) (bs : List A) :
    Grant rail age lag a (r.width*(b::bs).length) (if first then empty 0 else seam) seam
      (r.play a first (b::bs)) (r.song first (b::bs)) := by
  induction bs generalizing b first a with
  | nil =>
    have eq : r.song first [b] = r.bar first b true := by simp [song,bar]
    rw [play,play,List.append_nil,eq,List.length_cons,List.length_nil,Nat.mul_one]
    exact ok ..
  | cons j js ih =>
    have eq : r.song first (b::j::js) = r.bar first b false ++ r.song false (j::js) := by
      simp [song,bar,List.append_assoc]
    rw [play,eq,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact (ok a first b false).thenDo (ih (a+r.width) false j)

theorem sequence {rail : Rail R} {age lag : Nat} {seam : File K Nat}
    (ok : ∀ t first x last, Grant rail age lag t r.width (if first then empty 0 else seam) seam
      (stretch t t (r.tile first x last)) (r.bar first x last))
    (a : Nat) (xs : List A) (live : 0 < xs.length) :
    Grant rail age lag a (r.width*xs.length) (empty 0) seam
      (r.play a true xs) (r.song true xs) := by
  cases xs with
  | nil => contradiction
  | cons b bs => exact r.composed ok a true b bs

end Refrain
end Accelerando.Joint.Scoreboard
