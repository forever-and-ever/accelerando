import Accelerando.Models.V3.Packets
import Accelerando.Schedule.Window
import Accelerando.Bounds.Volley

namespace Accelerando.V3.Response
open Palette Joint

/-- A wide probe at tick h can still drive a predicate store.
    Bill it eight bytes, even if it is the only such probe. -/
def blade (h : Nat) (strict : Bool) : Cut Form Unit where
  deadline := h + 9
  first := 0
  transit f := if f = .wide then (if strict then 2 else 1) else 0
  tail f := if strict && f == .vector then 1 else 0
  exception f := strict && f == .predicate
  probes := []
  emissions := []

abbrev machine := Packets.core .ports

theorem transmits (h : Nat) (strict : Bool) :
    (blade h strict).Transmits alphabet machine := by
  constructor
  · intro f; cases f <;> simp [alphabet,role,blade]
  · intro f; cases strict <;> cases f <;> simp [blade]
  · intro f g
    change ∀ r ∈ routes g, (blade h strict).exception g = false → ∀ w,
      role g = .emit w → 1 + (blade h strict).tail f ≤ lag f g + r.duration
    cases strict <;> cases f <;> cases g <;> simp [role,blade,routes,route,lag]
  intro f g
  change ∀ r ∈ routes g, (∀ w, role g ≠ .emit w) → 1 + (blade h strict).transit f ≤
    lag f g + r.duration + (blade h strict).tail g
  cases strict <;> cases f <;> cases g <;> simp [role,blade,routes,route,lag]

def tariff (h : Nat) : Window Unit := ⟨⟨.load,16⟩,⟨.result,8⟩,h,4⟩

theorem priced (h : Nat) : (tariff h).Priced machine.supply 32 16 :=
  ⟨fun _ => Nat.le_refl _,fun _ => Nat.le_refl _⟩

theorem dominates (h : Nat) (f : Form) (s : Slot Unit) (r : s.route ∈ routes f) :
    (tariff h).low.fee s ≤ (tariff h).high.fee s := by
  obtain ⟨_,_⟩ := s
  cases f <;> simp [routes] at r <;> rcases r with _ | _ | _ | _ <;>
    subst_vars <;> simp [tariff,Quote.fee,demand,route]

def tag (h : Nat) (f : Form) (s : Slot Unit) := f = .wide ∧ s.start = h

instance {h : Nat} {f : Form} {s : Slot Unit} : Decidable (tag h f s) := by
  unfold tag; infer_instance

theorem localPrice {h : Nat} {strict : Bool} {f : Form} {s : Slot Unit}
    (method : s.route ∈ machine.routes f) (late : tag h f s → strict = true) :
    (if (blade h strict).early f s then (role f).bytesIn else 0) +
      (if tag h f s then 8 else 0) ≤ (tariff h).fee s := by
  obtain ⟨t,r⟩ := s
  change r ∈ routes f at method
  cases f <;> simp [routes] at method <;>
    rcases method with _ | _ | _ | _ <;> subst_vars <;>
    simp [tag,Cut.early,blade,Slot.finish,role,Role.bytesIn,tariff,Window.fee,
      Quote.fee,demand,route] at *
  all_goals cases strict <;> simp_all <;> (repeat' split) <;> try omega

variable {J : Type} {path : Trace} {plan : Plan Unit}
    {l : Ledger (Bool × J) J (BitVec 8)} {x : Bool × J → BitVec 8}
    {h : Nat} {strict : Bool} (run : machine.Run path plan (h+9))
    (law : Local alphabet path x l)

include run law in
theorem tags (strict : Bool)
    (present : (∃ (i : Nat) (n : Node Form) (s : Slot Unit), path[i]? = some n ∧ plan[i]? = some s ∧ tag h n.form s) ↔ strict = true) :
    (collect plan ((blade h strict).observed alphabet path l)).length +
      (if strict then 8 else 0) ≤ demand (tariff h).fee plan := by
  let surplus := fun (i : Nat) (s : Slot Unit) => match path[i]? with
    | some n => if tag h n.form s then 8 else 0
    | none => 0
  let pay (u : Slot Unit × Nat) := surplus u.2 u.1
  have credit : (if strict then 8 else 0) ≤ demand pay plan.zipIdx := by
    split
    · rename_i yes
      obtain ⟨i,n,s,get,slot,t⟩ := present.mpr yes
      have included : (s,i) ∈ plan.zipIdx := List.mem_zipIdx_iff_getElem?.mpr slot
      obtain ⟨a,b,eq⟩ := List.mem_iff_append.mp included
      rw [eq,demand_append]
      change 8 ≤ _ + (pay (s,i) + _)
      have : pay (s,i) = 8 := by simp [pay,surplus,get,t]
      omega
    exact Nat.zero_le _
  let keys (u : Slot Unit × Nat) := ((blade h strict).observed alphabet path l u.2 u.1).length
  have split : demand (fun u => keys u + pay u) plan.zipIdx =
      (collect plan ((blade h strict).observed alphabet path l)).length + demand pay plan.zipIdx := by
    rw [collect,List.length_flatMap]
    change _ = demand keys plan.zipIdx + _
    generalize plan.zipIdx = pairs
    induction pairs with
    | nil => rfl
    | cons a b ih => simp [demand] at *; omega
  refine Nat.le_trans (Nat.add_le_add_left credit _) ?_
  rw [← split]
  apply demand_le (by simp)
  intro i u s p slot
  simp only [List.getElem?_zipIdx,slot,Option.map_some,Option.some.injEq,Nat.zero_add] at p
  subst u
  obtain ⟨n,get⟩ := run.named slot
  have price := localPrice (strict := strict) (h := h) (run.valid get slot).1 fun t =>
    present.mp ⟨_,_,_,get,slot,t⟩
  refine Nat.le_trans ?_ price
  simp only [keys,pay,surplus,Cut.observed,get]
  apply Nat.add_le_add_right
  cases kind : alphabet.role n.form
  · change (AArch64.Block.role n.form) = _ at kind
    rw [kind]
    by_cases yes : (blade h strict).early n.form s
    · simpa only [if_pos yes,Role.bytesIn] using (law.read get kind).1
    simp [yes]
  all_goals exact Nat.zero_le _

include run in
theorem paint (l : Ledger (Bool × J) J (BitVec 8)) (x : Bool × J → BitVec 8) :
    (collect plan (Cut.stock alphabet path l x (h+6))).length ≤ 96 := by
  let prices : List (Price Unit) := [⟨.store,h+6,16⟩,⟨.store,h+7,16⟩,⟨.store,h+8,16⟩]
  change _ ≤ cost prices machine.supply
  apply run.legal.collect_le
  intro i s slot
  obtain ⟨n,get⟩ := run.named slot
  obtain ⟨method,positive,finish,_⟩ := run.valid get slot
  by_cases early : s.start < h+6
  · simp [Cut.stock,early]
  have time : s.start = h+6 ∨ s.start = h+7 ∨ s.start = h+8 := by omega
  let store : Quote Unit := ⟨.store,16⟩
  have enough : (alphabet.role n.form).bytesOut ≤ store.fee s := by
    have price : ∀ f, ∀ r ∈ routes f, (alphabet.role f).bytesOut ≤ store.fee ⟨0,r⟩ := by
      intro f; cases f <;> decide +kernel
    exact price _ _ method
  have stamp : store.stamp (Workload.single.phase (0+s.start)) ∈ prices := by
    rcases time with t|t|t <;> simp [prices,store,Quote.stamp,Workload.phase,t]
  simpa [Cut.stock,early,get,Slot.delay] using Nat.le_trans enough (store.covered .single s 0 stamp)

include run law in
theorem leaks (y : Bool × J → BitVec 8) :
    (collect plan ((blade h strict).leak alphabet path l y (h+8))).length ≤
      if strict then 4 else 0 := by
  let probe : Quote Unit := ⟨.store,if strict then 2 else 0⟩
  let prices := [probe.stamp (h+8)]
  have cap : cost prices machine.supply = if strict then 4 else 0 := by
    cases strict <;> rfl
  rw [← cap]
  apply run.legal.collect_le
  intro i s slot
  obtain ⟨n,get⟩ := run.named slot
  obtain ⟨method,positive,finish,_⟩ := run.valid get slot
  by_cases early : s.start < h+8
  · simp [Cut.leak,early]
  have time : s.start = h+8 := by omega
  have stamp : probe.stamp (Workload.single.phase (0+s.start)) ∈ prices := by
    simp [Workload.phase,prices,time]
  have price : exceptional alphabet (blade h strict) n.form ≤ probe.fee s := by
    have any : ∀ f, ∀ r ∈ routes f, exceptional alphabet (blade h strict) f ≤ probe.fee ⟨0,r⟩ := by
      intro f
      cases strict <;> cases f <;> simp [exceptional,blade,probe,routes,route,Quote.fee,
        demand,alphabet,role,Role.bytesOut]
    exact any _ _ method
  refine Nat.le_trans ?_ (Nat.le_trans price (by simpa [Slot.delay] using probe.covered .single s 0 stamp))
  simp only [Cut.leak,if_neg early,Cut.escapes,get,exceptional]
  cases kind : alphabet.role n.form <;> try exact Nat.zero_le _
  by_cases k : (blade h strict).exception n.form = true
  · simpa [k,Role.bytesOut] using (law.width get kind y).1
  simp [k]

include run law in
theorem value {answer : (Bool × J → BitVec 8) → J → BitVec 8}
    (correct : ∀ y, SameChoices alphabet path l x y → answer y = result alphabet path l y)
    (attack : Volley alphabet answer x 97) (cells : List J) (unique : cells.Nodup) :
    2 * cells.length ≤ demand (tariff h).fee plan := by
  classical
  let danger := ∃ (i : Nat) (n : Node Form) (s : Slot Unit), path[i]? = some n ∧ plan[i]? = some s ∧ tag h n.form s
  let strict := decide danger
  have freeze : ∀ f, h+6 + (blade h strict).transit f + 1 ≤ (blade h strict).deadline := by
    intro f; simp only [blade]; (repeat' split) <;> omega
  have grace : ∀ f, h+8 + (blade h strict).tail f ≤ (blade h strict).deadline := by
    intro f; simp only [blade]; (repeat' split) <;> omega
  have cover := Cut.residue (transmits h strict) run law freeze grace (paint run l x)
    (fun y => leaks (strict := strict) run law y) correct
  have all := cover.force attack [false,true] (by decide) cells unique
  have fees := tags run law strict (by simp [strict,danger])
  change 2 * cells.length ≤ _ + 2 * _ at all
  have eq : 2 * (if strict then 4 else 0) = if strict then 8 else 0 := by split <;> rfl
  rw [eq] at all
  exact Nat.le_trans all fees

end Accelerando.V3.Response
