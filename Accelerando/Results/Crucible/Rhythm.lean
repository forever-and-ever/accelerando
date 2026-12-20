import Accelerando.Results.Crucible.Shadow

namespace Accelerando.Crucible.Rhythm
open Widen (canonical Slice)
open AArch64.Extend (Insn ret)
open AArch64.Stencil (Reg)
open V3.Conveyor

/-- One bit per eight-sector run: pay the loop controls here? -/
def switches (g t : Nat) :=
  (List.replicate t (List.replicate (g-1) false ++ [true])).flatten

theorem length (g t : Nat) (pos : 0 < g) : (switches g t).length = t*g := by
  induction t with
  | zero => simp [switches]
  | succ t ih =>
    simp only [switches,List.replicate_succ,List.flatten_cons,List.length_append,
      List.length_cons,List.length_nil,List.length_replicate] at ih ⊢
    rw [ih,Nat.succ_mul]
    omega

abbrev Path := List (Stamped Reg)
def introCode := enrich (setup canonical 1)
def controls := enrich [advance 1,subtract canonical 1,back 1]
def leaveCode := enrich [ret]

def spine (test : Bool) := enrich (run canonical 0) ++ if test then controls else []

def song (first : Bool) (xs : List Bool) : Path :=
  (if first then introCode else []) ++ xs.flatMap spine ++ leaveCode

def bar (first test last : Bool) : Path :=
  (if first then introCode else []) ++ spine test ++ if last then leaveCode else []

private theorem repeats (i : Nat) :
    enrich (strip canonical i) = (List.replicate i false).flatMap spine := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have eq : enrich (run canonical i) = spine false := by
      simp [enrich,run,spine,tag,Slice.tandem,AArch64.Extend.Insn.ops]
    unfold enrich at *
    rw [strip,List.flatMap_append,ih,eq,List.replicate_succ',List.flatMap_append]
    simp [spine]

theorem normalize {g : Nat} (pos : 0 < g) (t : Nat) :
    through g t = song true (switches g t) := by
  have add (x y : List Insn) : enrich (x++y) = enrich x ++ enrich y := List.flatMap_append
  have tile : enrich (lap canonical g) = (List.replicate (g-1) false ++ [true]).flatMap spine := by
    rw [lap,frame,add,add,List.append_assoc,repeats]
    have rep : List.replicate g false = List.replicate (g-1) false ++ [false] := by
      cases g with
      | zero => contradiction
      | succ g => exact List.replicate_succ' ..
    rw [rep,List.flatMap_append,List.flatMap_append,List.append_assoc]
    change _ ++ (spine false ++ [] ++ _) = _ ++ (spine true ++ [])
    rw [List.append_nil,List.append_nil]
    change _ ++ ((enrich _ ++ []) ++ _) = _
    rw [List.append_nil]
    rfl
  have all : enrich (List.replicate t (lap canonical g)).flatten = (switches g t).flatMap spine := by
    induction t with
    | zero => rfl
    | succ t ih =>
      unfold switches at *
      rw [List.replicate_succ,List.flatten_cons,add,tile,ih,
        List.replicate_succ,List.flatten_cons]
      simp only [List.flatMap_append]
  rw [through,trace,add,add,all]
  rfl

end Accelerando.Crucible.Rhythm
