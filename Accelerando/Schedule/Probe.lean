import Accelerando.Schedule.Warp
import Accelerando.Schedule.Grant
import Accelerando.Schedule.Concurrency

namespace Accelerando.Joint

/-- An explicit request is not an observation. -/
inductive Probe (K : Type) where
  | quiet
  | request (key : K)
  | demand (keys : List K)
  deriving DecidableEq, Repr

/-- Attach an I/O action to the execution side of a renamed operation. -/
structure Station (K G R : Type) where
  op : Instruction G R
  probe : Probe K := .quiet
  deriving DecidableEq, Repr

namespace Station
open Scoreboard
variable {K G R : Type}

abbrev Tape (K G R : Type) := List (Station K G R)

def core (xs : Tape K G R) := xs.map op

def tasks [DecidableEq G] (xs : Tape K G R) := jobs (core xs)

def marks (xs : Tape K G R) := xs.flatMap fun x => [.quiet,x.probe]

end Station

variable {K : Type}

def Probe.active : Probe K → Bool
  | .quiet => false
  | _ => true

def Probe.rekey (read request : K → K) : Probe K → Probe K
  | .quiet => .quiet
  | .request k => .request (request k)
  | .demand keys => .demand (keys.map read)

namespace Station
open Scoreboard
variable {G R : Type}

abbrev Record (K : Type) := List (Probe K × Nat)

def log (xs : Tape K G R) (p : Plan R) :=
  ((marks xs).zip (p.map Slot.start)).filter (fun a => a.1.active)

def tile (xs : Tape K G R) (ts : List (Nat × Nat)) : Tile G R :=
  (core xs).zipWith (fun op t => ⟨op,t.1,t.2⟩) ts

def relabel (d r : K → K) (x : Station K G R) : Station K G R :=
  {x with probe := x.probe.rekey d r}

def shift (n : Nat) (z : Record K) := z.map (Prod.map id (n+·))

/-- Neither a plausible address list nor an unrelated placement
    suffices: recover both from the same schedule. -/
def Receipt (xs : Tape K G R) (z : Tile G R) (io : Record K) :=
  path z = core xs ∧ log xs (plan z) = io

instance [DecidableEq K] [DecidableEq R] [DecidableEq G]
    (xs : Tape K G R) (z : Tile G R) (io : Record K) : Decidable (Receipt xs z io) := by
  unfold Receipt; infer_instance

variable {xs ys : Tape K G R} {x y : Tile G R} {s t : Record K}

theorem Receipt.append (a : Receipt xs x s) (b : Receipt ys y t) :
    Receipt (xs++ys) (x++y) (s++t) := by
  have length : x.length = xs.length := by simpa [path,core] using congrArg List.length a.1
  have eq : (marks xs).length = ((plan x).map Slot.start).length := by
    simp [marks,plan,List.length_flatMap,List.map_const',List.sum_replicate_nat,
      length]
  constructor
  · rw [show path (x++y) = path x ++ path y from List.map_append,a.1,b.1]; exact List.map_append.symm
  rw [← a.2,← b.2,plan_append]
  unfold log
  rw [show marks (xs++ys) = marks xs ++ marks ys from List.flatMap_append,
    List.map_append,List.zip_append eq,List.filter_append]

theorem log_map (xs : Tape K G R) (p : Plan R) (f : Slot R → Slot R) (g : Nat → Nat)
    (stamp : ∀ s, (f s).start = g s.start) :
    log xs (p.map f) = (log xs p).map (Prod.map id g) := by
  have h : (p.map f).map Slot.start = (p.map Slot.start).map g := by
    simp [Function.comp_def,stamp]
  unfold log
  rw [h,List.zip_map_right,List.filter_map]
  rfl

theorem Receipt.delay (h : Receipt xs x s) (a : Nat) :
    Receipt xs (stretch a a x) (shift a s) := by
  refine ⟨(path_stretch a a x).trans h.1,?_⟩
  rw [translatedPlan,log_map _ _ _ (a+·) (by intro; rfl),h.2]; rfl

theorem log_rekey (xs : Tape K G R) (plan : Plan R) (d r : K → K) :
    log (xs.map (relabel d r)) plan =
      (log xs plan).map (Prod.map (Probe.rekey d r) id) := by
  have map : marks (xs.map (relabel d r)) = (marks xs).map (Probe.rekey d r) := by
    simp [marks,List.flatMap_map,List.map_flatMap,relabel,Probe.rekey]
  have active : (fun p : Probe K × Nat => p.1.active) ∘ Prod.map (Probe.rekey d r) id =
      fun p => p.1.active := by
    funext x; rcases x with ⟨(_|_|_),_⟩ <;> rfl
  unfold log
  rw [map,List.zip_map_left,List.filter_map,active]

theorem Receipt.rekey (h : Receipt xs x s) (d r : K → K) :
    Receipt (xs.map (relabel d r)) x (s.map (Prod.map (Probe.rekey d r) id)) := by
  refine ⟨?_,?_⟩
  · rw [h.1]; simp [core,relabel,Function.comp_def]
  rw [log_rekey,h.2]

theorem Receipt.retime (h : Receipt xs x s) (c : Cadence) :
    log xs ((plan x).map c.warp) = s.map (Prod.map id c.atTick) := by
  rw [log_map _ _ _ c.atTick (by intro; rfl),h.2]

end Station
end Accelerando.Joint
