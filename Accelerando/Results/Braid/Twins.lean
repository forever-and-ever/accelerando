import Accelerando.Results.Braid.Gauges

namespace Accelerando.Braid
open Afterglow Grams

def brick (K : Nat) (b : Bool) := if b then pulse K else [false]
def edge (K : Nat) := ((List.replicate K false).flatMap ops).reverse ++ [inc.word]

theorem size (K : Nat) : (edge K).length = 3*K+1 := by
  induction K with
  | zero => rfl
  | succ k ih =>
    rw [edge,List.replicate_succ',List.flatMap_append,List.reverse_append,
      List.append_assoc,List.length_append]
    change 3+(edge k).length = _
    rw [ih];omega

theorem boundary (K : Nat) : ((pulse K).flatMap ops).reverse = edge K ++ [pair] := by
  rw [pulse,List.flatMap_cons,List.reverse_append,edge,List.append_assoc];rfl

theorem repeatsEdge (K : Nat) : (ops false).reverse ++ edge K = edge (K+1) := by
  conv => rhs;unfold edge
  rw [List.replicate_succ',List.flatMap_append,List.reverse_append,
    List.append_assoc];rfl

theorem prefixEdge (K : Nat) : (edge (K+1)).take (3*K+1) = edge K := by
  rw [edge,List.replicate_succ,List.flatMap_cons,List.reverse_append,List.append_assoc]
  rw [List.take_append,List.length_reverse]
  have len : ((List.replicate K false).flatMap ops).length = 3*K := by
    simpa only [edge,List.length_append,List.length_reverse,List.length_cons,List.length_nil,Nat.add_right_cancel_iff] using size K
  rw [len,show 3*K+1-3*K = 1 by omega,List.take_of_length_le (by simp [len])]
  rfl

/-- The ADD at the end of *either* cell buys another instruction of
    context. A one-letter brick S can loop at the same edge as P S^K. -/
theorem prepend (head : List Bool) (K : Nat) {u v : List Bool} (order : u.Perm v) :
    Grams.Same (3*K+2) (panel (head ++ pulse K ++ u.flatMap (brick K)))
      (panel (head ++ pulse K ++ v.flatMap (brick K))) := by
  have loop (b : Bool) :
      (((brick K b).flatMap ops).reverse ++ edge K).take (3*K+1) =
        (edge K).take (3*K+1) := by
    cases b
    · change ((ops false).reverse ++ edge K).take _ = _
      rw [repeatsEdge,prefixEdge,List.take_of_length_le (by rw [size];exact Nat.le_refl _)]
    change (((pulse K).flatMap ops).reverse ++ edge K).take _ = _
    rw [boundary,List.append_assoc,List.take_append_of_le_length (by rw [size];exact Nat.le_refl _)]
  simp only [suffix,List.flatMap_append (xs:=head ++ pulse K),List.flatMap_assoc]
  apply switch ((head ++ pulse K).flatMap ops) [done] (fun b => (brick K b).flatMap ops)
    (edge K) _ loop order
  rw [List.flatMap_append,List.reverse_append,boundary,List.append_assoc,
    List.take_append_of_le_length (by rw [size];exact Nat.le_refl _)]

theorem swaps (K : Nat) {u v : List Bool} (order : u.Perm v) :
    Grams.Same (3*K+2) (panel (pulse K ++ u.flatMap (brick K)))
      (panel (pulse K ++ v.flatMap (brick K))) :=
  prepend [] K order

end Accelerando.Braid
