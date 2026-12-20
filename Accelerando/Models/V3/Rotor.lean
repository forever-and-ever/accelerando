import Accelerando.Schedule.Rotor
import Accelerando.Models.V3.Passage
import Accelerando.Bounds.FaceValue

namespace Accelerando.V3.Rotor
open AArch64.Anvil Joint.Rotor

abbrev Entry := Nat × Load
abbrev Items := List Entry

def pair : Load → Bool
  | .pair => true
  | _ => false

abbrev Law := Phase → List Load → List Nat

def wheel (p : Phase) (xs : List Load) := releases p (xs.map pair)

def silent (p : Phase) (xs : List Load) := direct p 0 (xs.map pair)

def Timely (due : Ports → Nat) : Items → List Nat → Prop
  | [],[] => True
  | (i,l)::xs,t::ts => (∀ b, t + Scalar.delay l.form ≤ due (i,b)) ∧ Timely due xs ts
  | _,_ => False

def Open (law : Law) (p : Phase) (xs : Items) (due : Ports → Nat) :=
  Timely due xs (law p (xs.map Prod.snd))

def Fits (law : Law) {n : Nat} (p : Phase) (es : List (Anvil.Op n)) (d : Nat) :=
  ∃ plan, let t : Anvil.Table n := ⟨es,plan⟩
    (backend .ports).Run t.path plan d ∧
    t.allows d 0 (fun _ => 0) es ∧ Relay.Delivered plan ∧ Open law p (AArch64.Anvil.loads 0 es) t.reply

variable {law : Law} {n d t : Nat} {p : Phase} {es : List (Anvil.Op n)}

theorem Fits.later (hit : Fits law p es d) (le : d ≤ t) : Fits law p es t := by
  obtain ⟨plan,h,live,front,extra⟩ := hit
  exact ⟨plan,⟨h.legal,fun s m => Nat.le_trans (h.done s m) le⟩, Anvil.Table.later live le,
    front,extra⟩

theorem Fits.relax (hit : Fits law p es d) : Anvil.meets .ports es d := by
  obtain ⟨plan,h,live,_⟩ := hit
  exact ⟨plan,h,live⟩

def join (a b c : Ports → Nat) := fun z => max (a z) (max (b z) (c z))

def sticker : Load → Nat → Nat
  | .single,t | .pair,t => 2^(t+4)
  | .wide,t => 2^(t+7)

def rates : List Load → List Nat → List Nat → List Nat → List Nat
  | l::ls,a::as',b::bs,c::cs => sticker l (max a (max b c)) :: rates ls as' bs cs
  | _,_,_,_ => []

def tariff (law : Law) (xs : List Load) := rates xs (law 0 xs) (law 1 xs) (law 2 xs)

def invoice (law : Law) (xs : List Load) := (price xs (tariff law xs)).sum

def Excess (law : Law) := ∀ {xs}, places xs = 14 → 1024 < invoice law xs

private theorem budget (l : Load) (t : Nat) (b : Bool) :
    l.width b * sticker l t ≤ 2^(t+Scalar.delay l.form) := by
  cases l <;> cases b <;> simp [sticker,Load.width,Load.form,Scalar.delay,Nat.pow_add]
  omega

theorem quotes {xs : Items} {u v w : List Nat} {a b c : Ports → Nat}
    (x : Timely a xs u) (y : Timely b xs v) (z : Timely c xs w) :
    Quotes (join a b c) xs (rates (xs.map Prod.snd) u v w) := by
  induction xs generalizing u v w with
  | nil => trivial
  | cons h xs ih =>
    obtain ⟨i,l⟩ := h
    cases u <;> cases v <;> cases w <;> try contradiction
    rw [Timely] at x y z
    refine ⟨fun k => ?_,ih x.2 y.2 z.2⟩
    apply Nat.le_trans (budget _ _ _)
    apply Nat.pow_le_pow_right (by decide)
    have lo := x.1 k
    have mid := y.1 k
    have hi := z.1 k
    unfold join
    omega

theorem openBook {xs : Items} {a b c : Ports → Nat}
    (x : Open law 0 xs a) (y : Open law 1 xs b) (z : Open law 2 xs c) :
    Quotes (join a b c) xs (tariff law (xs.map Prod.snd)) :=
  quotes x y z

end Accelerando.V3.Rotor
