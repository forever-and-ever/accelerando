import Accelerando.Models.Ribbon
import Accelerando.Results.Falx.Machine
import Accelerando.Results.Crucible.Calendar

namespace Accelerando.Falx
open Joint Joint.Scoreboard V3.Conveyor
open AArch64.Scalable
open AArch64.Stencil (Reg)
open Widen (Mode canonical)
open Widen.Calendar (Board Script)
open Crucible.Rhythm (rail funded seam start)

def expand (xs : List Insn) := (xs.map Insn.op).map Op.expand

def begin (scale : Bool) :=
  expand [.ptrue 0,.count 0] ++ if scale then expand [.scale 1] else []

def spine (test : Bool) :=
  expand (row canonical) ++ if test then expand [.sub,back 1] else []

def endCode := expand [.ret]

def measure (scale first test last : Bool) :=
  (if first then begin scale else []) ++ spine test ++ if last then endCode else []

def fixed (scale first test last : Bool) : Script :=
  let head := if first then (if scale then [0,0,1] else [0,0]) else []
  let front := [4+head.length,4,4,10].zipIdx.flatMap fun (n,i) => List.replicate n i
  let pair := fun i => [i,i]
  let issues := head ++ [2,3,4,5,8,9,10,11].flatMap pair ++ [3,3] ++
    (if test then [3,4] else []) ++ (if last then [3] else [])
  (measure scale first test last).zipWith (fun u x => ⟨u,x.1,x.2⟩) (front.zip issues)

def script (scale : Bool) : Refrain Bool Reg Port := ⟨4,begin scale,spine,endCode,fixed scale⟩

def Stamp (s : Board) (z : Script) (code : List (Instruction Reg Port)) :=
  path z = code ∧ check (List.finRange 67) s (Scoreboard.advance 4 4 seam) z ∧
    Voucher rail 0 4 [] [] (plan z) ∧ Dwell 11 z ∧ Done (plan z) 13

instance {s : Board} {z : Script} {code : List (Instruction Reg Port)} :
    Decidable (Stamp s z code) := by unfold Stamp;infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem stamps (a b c d : Bool) : Stamp (start b) (fixed a b c d) (measure a b c d) := by
  revert b c d
  cases a <;> decide +kernel

theorem lift (scale : Bool) (a : Nat) (b c d : Bool) :
    Grant rail 11 9 a (script scale).width (if b then empty 0 else seam) seam
      (stretch a a ((script scale).tile b c d)) ((script scale).bar b c d) := by
  obtain ⟨path,check,bill,age,last⟩ := stamps scale b c d
  exact Grant.buy a funded.cycle path
    ((Scoreboard.checked (names:=List.finRange 67) (by simp)).mp check) bill age last

theorem append (a b : List Insn) : expand (a++b) = expand a ++ expand b := by
  simp only [expand,List.map_append]

theorem normalize (m : Mode) (k t : Nat) :
    expand (trace m k t) = (script (k != 0)).song true (switches (2^k) t) := by
  have term : expand (setup m k) = begin (k != 0) := by
    by_cases h : k = 0
    · subst k;rfl
    rw [setup,if_neg h,show (k != 0) = true by simpa using h];rfl
  have block (i : Nat) : expand (sweep m i) = (List.replicate i false).flatMap spine := by
    induction i with
    | zero => rfl
    | succ i ih =>
      unfold sweep at *
      rw [List.replicate_succ,List.flatten_cons,append,ih,List.replicate_succ,List.flatMap_cons]
      rfl
  have tile : expand (lap m k) = (List.replicate (2^k-1) false ++ [true]).flatMap spine := by
    have rep : List.replicate (2^k) false = List.replicate (2^k-1) false ++ [false] := by
      have pos : 0 < 2^k := Nat.pow_pos (by decide)
      generalize 2^k = n at *
      cases n with
      | zero => contradiction
      | succ n => exact List.replicate_succ' ..
    rw [lap,append,block,rep,List.flatMap_append,List.flatMap_append,List.append_assoc]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  have all : expand (List.replicate t (lap m k)).flatten = (switches (2^k) t).flatMap spine := by
    induction t with
    | zero => rfl
    | succ t ih =>
      unfold switches at *
      rw [List.replicate_succ,List.flatten_cons,append,tile,ih,List.replicate_succ,
        List.flatten_cons]
      simp only [List.flatMap_append]
  rw [trace,append,append,term,all]
  rfl

def beats (a k t : Nat) := (script (k != 0)).play a true (switches (2^k) t)

theorem checked (m : Mode) (a k t : Nat) (trips : 0 < t) :
    Grant rail 11 9 a (4*(t*2^k)) (empty 0) seam (beats a k t) (expand (trace m k t)) := by
  rw [normalize,← switches_length _ _ (Nat.pow_pos (by decide))]
  apply (script _).sequence (lift _)
  rw [switches_length _ _ (Nat.pow_pos (by decide))]
  exact Nat.mul_pos trips (Nat.pow_pos (by decide))

end Accelerando.Falx
