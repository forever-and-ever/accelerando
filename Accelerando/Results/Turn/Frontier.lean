import Accelerando.Results.Turn.Upper

namespace Accelerando.Turn
open AArch64 Words V3.Rotor Joint.Rotor

def peak : Deadline := fun _ => 10
def miss (i : Phase) : Deadline := fun a => if i = a then 11 else 10

def feasible (law : Law) (op : Op) (d : Deadline) (r : Nat) :=
  ∃ (S : Type) (p : Code S) (initial : Anvil.File S) (y : S → Word),
    Anvil.Sealed p ∧ solves op p initial y ∧ ∀ x, meets law (Anvil.run x p initial).path d r

/-- Without a traffic budget the return port may compute on the
    address operands as well. -/
def possible (law : Law) (op : Op) (d : Deadline) :=
  ∃ (S : Type) (p : Code S) (initial : Anvil.File S) (y : S → Word),
    solves op p initial y ∧ ∀ x a, V3.Rotor.Fits law a (Anvil.run x p initial).path (d a)

structure Sweep (op : Op) (first : List Nat) (rest : Phase → List Nat) : Prop where
  prime : Proof wheel op first peak 15
  save : ∀ a, Proof wheel op (rest a) (miss a) 14

variable {law : Law} {op : Op} {bytes : List Nat} {d b : Deadline} {r t : Nat}
    {first : List Nat} {rest : Phase → List Nat}

theorem Proof.offer (proof : Proof law op bytes d r) (lo : ∀ a, d a ≤ b a) (cap : r ≤ t) :
    feasible law op b t := by
  obtain ⟨xs,_,ok,fast⟩ := proof.same
  exact ⟨_,_,_,_,pure xs,ok,fun x => ⟨Nat.le_trans (fast x).1 cap,
    fun a => ((fast x).2 a).later (lo a)⟩⟩

theorem Proof.fastest (proof : Proof law op bytes peak r) (b : Deadline) :
    possible law op b ↔ ∀ a, 10 ≤ b a := by
  constructor
  · rintro ⟨_,p,f,y,ok,fits⟩ a
    obtain ⟨x,slow⟩ := (sprint ok).escape (((Census.Code.bits 8).array 14).array 8)
      (by decide +kernel) (by decide)
    exact Nat.le_of_not_gt (fun h => slow (V3.Anvil.later (fits x a).relax (by omega)))
  intro room
  obtain ⟨S,p,f,y,_,ok,h⟩ := proof.offer room (Nat.le_refl _)
  exact ⟨S,p,f,y,ok,fun x => (h x).2⟩

theorem Proof.direct (proof : Proof law op bytes peak 14) (b : Deadline) (t : Nat) :
    feasible law op b t ↔ (∀ a, 10 ≤ b a) ∧ 14 ≤ t := by
  constructor
  · rintro ⟨S,p,f,y,_,ok,h⟩
    have one := compulsory ok (fun _ _ => 0)
    exact ⟨(proof.fastest b).mp ⟨S,p,f,y,ok,fun x => (h x).2⟩,
      Nat.le_trans one (h _).1⟩
  exact fun h => proof.offer h.1 h.2

theorem Proof.waste (proof : Proof wheel op bytes peak 15)
    {S : Type} {p : Code S} {f : Anvil.File S} {y : S → Word}
    (closed : Anvil.Sealed p) (ok : solves op p f y)
    (equal : ∀ x a, V3.Rotor.Fits wheel a (Anvil.run x p f).path (peak a)) :
    feasible wheel op peak 15 ∧
    Census.Density (fun x => Anvil.traffic (Anvil.run x p f).path ≤ 14) size (2^54) (2^64) :=
  ⟨proof.offer (fun _ => Nat.le_refl _) (Nat.le_refl _),
    (economy excess closed ok).narrow (fun x h => ⟨h,equal x⟩)⟩

theorem Sweep.exact (s : Sweep op first rest) (d : Deadline) (r : Nat) :
    feasible wheel op d r ↔ frontier d r := by
  constructor
  · rintro ⟨_,_,_,_,closed,ok,h⟩
    exact lower excess closed ok h
  rintro ⟨lo,cap,extra|⟨a,late⟩⟩
  · exact s.prime.offer lo extra
  refine (s.save a).offer (fun i => ?_) cap
  by_cases h : a = i
  · subst i
    simpa only [miss,if_true] using late
  simpa only [miss,h,if_false] using lo i

def trims (x y z : List Nat) (i : Phase) : List Nat :=
  match i.val with
  | 0 => x
  | 1 => y
  | _ => z

theorem sweep {x y z : List Nat} (a : check wheel op first peak 15)
    (b : check wheel op x (miss 0) 14) (c : check wheel op y (miss 1) 14)
    (e : check wheel op z (miss 2) 14) : Sweep op first (trims x y z) := by
  refine ⟨checked a,fun i => ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Phase, j = 0 ∨ j = 1 ∨ j = 2) i
  rcases this with rfl|rfl|rfl
  · exact checked b
  · exact checked c
  exact checked e

end Accelerando.Turn
