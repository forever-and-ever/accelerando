import Accelerando.Bounds.Order
import Accelerando.Models.Contention

namespace Accelerando

/-- An executable price with its pre-aggregation work coordinates.
    A cheaper price need not imply less work. -/
structure Tariff (Trace : Type) where
  width : Nat
  read : Trace → Vector Nat width
  price : Trace → Nat
  monotone : Respects (NoMore (fun t => (read t).get)) price

namespace Tariff

variable {T U : Type}

def count (f : T → Nat) : Tariff T where
  width := 1
  read t := #v[f t]
  price := f
  monotone _ _ le := le 0

/-- Project once, even when many rows need the same measurement. -/
def on (s : Tariff T) (f : U → T) : Tariff U where
  width := s.width
  read t := s.read (f t)
  price t := s.price (f t)
  monotone _ _ le := s.monotone le

def convert (s : Tariff T) (f : Nat → Nat) (mono : ∀ {x y}, x ≤ y → f x ≤ f y) :
    Tariff T where
  width := s.width
  read := s.read
  price t := f (s.price t)
  monotone _ _ le := mono (s.monotone le)

def combine (s t : Tariff T) (f : Nat → Nat → Nat)
    (mono : ∀ {a b c d}, a ≤ c → b ≤ d → f a b ≤ f c d) : Tariff T where
  width := s.width + t.width
  read x := s.read x ++ t.read x
  price x := f (s.price x) (t.price x)
  monotone := by
    intro a b le
    apply mono
    · apply s.monotone
      intro i
      have h := le (i.castAdd t.width)
      change (s.read a ++ t.read a)[i.val] ≤ (s.read b ++ t.read b)[i.val] at h
      rwa [Vector.getElem_append_left i.isLt, Vector.getElem_append_left i.isLt] at h
    · apply t.monotone
      intro i
      have h := le (i.natAdd s.width)
      change (s.read a ++ t.read a)[s.width + i.val] ≤
        (s.read b ++ t.read b)[s.width + i.val] at h
      rw [Vector.getElem_append_right _ (Nat.le_add_right ..),
        Vector.getElem_append_right _ (Nat.le_add_right ..)] at h
      change (t.read a)[i.val] ≤ (t.read b)[i.val]
      simpa using h

def peak (a b : Tariff T) := a.combine b max (by intros; omega)

def add (a b : Tariff T) := a.combine b (· + ·) Nat.add_le_add

def scale (s : Tariff T) (k : Nat) := s.convert (k * ·) (Nat.mul_le_mul_left k)

private theorem pressure_mono {a b r : Nat} (le : a ≤ b) : pressure a r ≤ pressure b r :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right le r) _)

def atRate (s : Tariff T) (rate : Nat) := s.convert (pressure · rate) pressure_mono

def joint (a b : Tariff T) (weight rate : Nat) :=
  a.combine b (overlap weight rate) (by
    intro x y u v xu yv
    have := pressure_mono (r := rate) (Nat.mul_le_mul_left weight (Nat.add_le_add xu yv))
    unfold overlap
    omega)

def resources {Event : Type} (ops : T → List Event) (rows : List (Resource Event))
    (base : Tariff T) :=
  rows.foldr (fun r rest =>
    ((count fun t => demand r.units (ops t)).atRate r.rate).peak rest) base

theorem resources_price {Event : Type} (ops : T → List Event) (rows : List (Resource Event))
    (base : Tariff T) (t : T) :
    (resources ops rows base).price t = Resource.bottleneck rows (ops t) (base.price t) := by
  induction rows with
  | nil => rfl
  | cons r rows ih => exact congrArg (max (r.cycles (ops t))) ih

def pipeline (p : Flow.Profile) : Tariff (List Op) :=
  let base := resources Prod.fst p.resources
    (count fun t : List Op × Flow.State => t.2.packet.groups)
  let core := base.peak (count fun t => t.2.span)
  (core.add (count fun t => p.penalty t.1)).on (fun ops => (ops, p.measure ops))

theorem pipeline_price (p : Flow.Profile) (ops : List Op) :
    (pipeline p).price ops = p.price ops := by
  change max ((resources _ _ _).price _) _ + _ = _
  rw [resources_price]
  rfl

def blend (p : Flow.Profile) (weight rate : Nat) (ops : T → List Op)
    (rows : List (Resource Op)) (extra : Tariff T) :=
  let timeline := (count Flow.State.span).peak (count fun s => s.packet.groups)
  let service := resources ops rows extra
  let depth := count fun t => p.timing.depth (ops t)
  (timeline.on fun t => p.measure (ops t)).peak (service.joint depth weight rate)

theorem blend_price (p : Flow.Profile) (weight rate : Nat) (ops : T → List Op)
    (rows : List (Resource Op)) (extra : Tariff T) (t : T) :
    (blend p weight rate ops rows extra).price t =
      p.blend weight rate rows (ops t) (extra.price t) := by
  change max _ (overlap _ _ ((resources _ _ _).price _) _) = _
  rw [resources_price]
  rfl

end Tariff
end Accelerando
