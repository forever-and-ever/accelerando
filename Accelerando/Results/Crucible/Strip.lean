import Accelerando.Results.Crucible.Stamp

namespace Accelerando.Crucible
open Widen
open AArch64.Extend

def span (m : Mode) := 8*m.lanes
def amount (m : Mode) (g : Nat) := g*span m

/-- p1 covers exactly the first 128 bits at every supported VL. -/
def setup (m : Mode) (g : Nat) : List Insn :=
  [.ptrue 1 m.b,.core (.sub 1 1 (amount m g))] ++
  (List.range 7).map fun j => .literal (j+3) ((j+1)*m.lanes)

def run (m : Mode) (j : Nat) : List Insn :=
  Slice.tandem m 0 (8*j) ++ Slice.tandem m 2 (8*j) ++
  Slice.tandem m 4 (8*j) ++ Slice.tandem m 6 (8*j) ++
  [.core (.add 0 0 (8*m.stride))]

def strip (m : Mode) : Nat → List Insn
  | 0 => []
  | g+1 => strip m g ++ run m g

def advance (g : Nat) : Insn := .core (.add 2 2 (128*g))
def subtract (m : Mode) (g : Nat) : Insn := .core (.subs 1 1 (amount m g))
def back (g : Nat) : Insn := .core (.again (13*g+2))

def frame (m : Mode) (g : Nat) := strip m g ++ [advance g]
def lap (m : Mode) (g : Nat) := frame m g ++ [subtract m g,back g]
def image (m : Mode) (g : Nat) := setup m g ++ lap m g ++ [ret]
def trace (m : Mode) (g t : Nat) := setup m g ++ (List.replicate t (lap m g)).flatten ++ [ret]

def program (m : Mode) (g : Nat) := bytes (image m g)

theorem setup_size (m : Mode) (g : Nat) : (setup m g).length = 9 := by simp [setup]

theorem strip_size (m : Mode) (g : Nat) : (strip m g).length = 13*g := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [strip,List.length_append,ih,show (run m g).length = 13 from rfl]
    omega

theorem frame_size (m : Mode) (g : Nat) : (frame m g).length = 13*g+1 := by
  simp [frame,strip_size]

theorem lap_size (m : Mode) (g : Nat) : (lap m g).length = 13*g+3 := by
  simp [lap,frame_size]

theorem size (m : Mode) (g : Nat) : (image m g).length = 13*g+13 := by
  simp [image,setup_size,lap_size]; omega

theorem executed (m : Mode) (g t : Nat) :
    (trace m g t).length = 10+(13*g+3)*t := by
  have parts : (List.replicate t (lap m g)).flatten.length = (13*g+3)*t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.replicate_succ,List.flatten_cons,List.length_append,lap_size,ih,Nat.mul_succ,Nat.add_comm]
  simp only [trace,List.length_append,setup_size,parts,List.length_cons,List.length_nil]
  omega

/-- The function is generated for an integral number of iterations
    of the chosen unrolling. The contract does not require an unroll. -/
structure Fit (x : Slice) (g t : Nat) : Prop extends Packed x (t*g) where
  stepped : 0 < g
  range : g ≤ 8

theorem Fit.trips {x : Slice} {g t : Nat} (h : Fit x g t) : 0 < t := by
  have := h.large
  by_cases e : t = 0
  · simp [e] at this
  omega

theorem Fit.total {x : Slice} {g t : Nat} (h : Fit x g t) : x.n = t * amount x.mode g := by
  rw [h.extent,Nat.mul_comm 8,Nat.mul_assoc,Nat.mul_assoc,amount,span]

/-- Every body uses in-range offsets and only volatile scratch. -/
def Sound (m : Mode) (g : Nat) :=
  (image m g).all Insn.valid ∧ (image m g).all Insn.scratch ∧
    (setup m g).all straight ∧ (frame m g).all straight

instance (m : Mode) (g : Nat) : Decidable (Sound m g) := by unfold Sound; infer_instance

set_option maxHeartbeats 3200000 in
theorem sound (m : Mode) (g : Nat) (h : g ≤ 8) : Sound m g := by
  obtain ⟨sz,sign⟩ := m
  suffices ∀ (s : Size) (b : Bool) (i : Fin 9), Sound ⟨s,b⟩ i.val from this sz sign ⟨g,by omega⟩
  intro s b
  cases s <;> cases b <;> decide +kernel

end Accelerando.Crucible
