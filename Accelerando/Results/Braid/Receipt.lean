import Accelerando.Results.Braid.Stream
import Accelerando.Results.Braid.Spectrum
import Accelerando.Results.Braid.Seal
import Accelerando.Validation.Chord
import Lean.Data.Json

namespace Accelerando.Braid
open Lean (Json toJson)
open Afterglow

def decode (s : String) := s.toList.map (· == 'p')

/-- The linked form is made of three fixed little-endian fragments. -/
theorem fragments (w : List Bool) : bytesOf w =
    w.flatMap (fun b => if b then [0,4,0,173,0,128,0,145]
      else [0,0,128,61,1,4,128,61,0,128,0,145]) ++ [192,3,95,214] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have eq : bytesOf (b::w) = AArch64.Extend.bytes (cell b) ++ bytesOf w := by
      simp only [bytesOf,image,List.flatMap_cons,List.append_assoc,AArch64.Extend.bytes,
        List.map_append,List.flatMap_append]
    rw [eq,ih,List.flatMap_cons,List.append_assoc]
    cases b <;> rfl

def card (depths : List Nat) (s : String) : Json :=
  let w := decode s
  Json.mkObj [
    ("words", toJson (panel w)),
    ("instructions",toJson (image w).length),
    ("cycles", toJson (depths.map fun h => price h w)),
    ("packed",toJson (depths.map fun h => price h (pack w)))]


/-- Exact word reconstructed from one common prefix and movable
    bricks. The table compared with linked code is produced from
    this representation on both sides of a pair. -/
def mask (r : Nat) (s : String) :=
  List.replicate r false ++ pulse r ++ (decode s).flatMap (brick r)

theorem twins (r : Nat) (u v : String)
    (a : (decode u).count true = (decode v).count true)
    (b : (decode u).count false = (decode v).count false) :
    localAt (3*r+2) (mask r u) (mask r v) :=
  prepend _ _ (List.perm_iff_count.mpr (by intro x;cases x;exact b;exact a))

def twin (r : Nat) (s : String) : Json :=
  toJson (String.ofList ((mask r s).map (fun b => if b then 'p' else 's')))

end Accelerando.Braid
