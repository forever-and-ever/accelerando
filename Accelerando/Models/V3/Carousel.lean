import Accelerando.Schedule.Pulse
import Accelerando.Models.V3.Rotor

namespace Accelerando.V3.Carousel
open Joint Arbiter Joint.Rotor AArch64.Anvil

def pick : Nat → List Form → Rotor.Items
  | _,[] => []
  | i,f::fs =>
    let more := pick (i+1) fs
    match ofForm f with
    | some l => (i,l)::more
    | none => more

theorem selected {n : Nat} (es : List (Anvil.Op n)) (i : Nat) :
    pick i (es.map (·.form)) = AArch64.Anvil.loads i es := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,pick,AArch64.Anvil.loads,ih]
    cases ofForm e.form <;> rfl

def forms (xs : V3.Trace) := xs.map (·.form)

variable (law : Rotor.Law)

def times (a : Phase) (xs : V3.Trace) :=
  let items := pick 0 (forms xs)
  (items.map Prod.fst).zip (law a (items.map Prod.snd))

def through (a : Phase) (xs : V3.Trace) :=
  (times law a xs).foldl (fun t u => max t (u.2+1)) 0

def present (xs : V3.Trace) (i : Nat) :=
  let f := Scalar.formAt xs i
  if (ofForm f).isSome then [Queue.dispatchAt f i] else Relay.offer xs i

def offers (a : Phase) (xs : V3.Trace) (k : Nat) : Offers V3.Unit :=
  (List.range' (4*k) (xs.length - 4*k)).flatMap (present xs) ++
    (times law a xs).filterMap fun (i,t) =>
      if k = t then some {needs := Queue.parents xs i,choices := Queue.combinations xs [i]}
      else none

def access (u : Palette.Node Form) := (ofForm u.form).isSome

def source (a : Phase) : Intake Scalar.Trace V3.Unit where
  accepts t := Relay.source.accepts t && !(t.path.dropWhile access).any access
  arrivals t := pulse 3 (offers law a) (through law a) t.path
  keys := Relay.source.keys

theorem visible (a : Phase) {x y : Scalar.Trace} {k : Nat}
    (same : x.path.take (4*(k+1)) = y.path.take (4*(k+1))) :
    feed ((source law a).arrivals x) k = feed ((source law a).arrivals y) k :=
  pulse_prefix (extra := 3) (offers law a) (through law a) same

theorem causal (a : Phase) {x y : Scalar.Trace} {t : Nat}
    (same : x.path.take (4*(t+1)) = y.path.take (4*(t+1))) :
    (controller Scalar.physical.supply).issue (feed ((source law a).arrivals x)) t =
      (controller Scalar.physical.supply).issue (feed ((source law a).arrivals y)) t := by
  apply Controller.causal
  intro k hk
  apply visible law
  have cut := congrArg (List.take (4*(k+1))) same
  simpa only [List.take_take,Nat.min_eq_left (by omega : 4*(k+1) ≤ 4*(t+1))] using cut

def early (due : Ports → Nat) : Rotor.Items → List Nat → Bool
  | [],[] => true
  | (i,l)::xs,t::ts =>
    [false,true].all (fun b => decide (t + Scalar.delay l.form ≤ due (i,b))) &&
      early due xs ts
  | _,_ => false

theorem timely {due : Ports → Nat} {xs : Rotor.Items} {ts : List Nat}
    (ok : early due xs ts) : Rotor.Timely due xs ts := by
  induction xs generalizing ts with
  | nil => cases ts <;> first | trivial | contradiction
  | cons e xs ih =>
    obtain ⟨i,l⟩ := e
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rw [early,Bool.and_eq_true,List.all_eq_true] at ok
      exact ⟨fun b => of_decide_eq_true (ok.1 b (by cases b <;> simp)),ih ok.2⟩

def audit (a : Phase) (tr : Scalar.Trace) (p : Scalar.Plan) :=
  let slots := Scalar.backend tr p
  let items := pick 0 (forms tr.path)
  Scalar.permits tr p &&
    slots.zipIdx.all (fun z => decide (z.2 < 4*(z.1.start+1))) &&
    early (Scalar.due tr.path slots) items (law a (items.map Prod.snd))

def clock (a : Phase) := audited Scalar.physical (source law a) (audit law a)
def accepts (a : Phase) := reaches Scalar.physical (source law a) (audit law a)

theorem grants {a : Phase} {tr : Scalar.Trace} {t : Nat} (ok : (clock law a).meets tr t) :
    ∃ slots, (backend .ports).Run tr.path slots t ∧ Relay.Delivered slots ∧
      Rotor.Open law a (pick 0 (forms tr.path)) (Scalar.due tr.path slots) := by
  obtain ⟨p,_,legal,paid,done⟩ := ok
  simp only [audit,Bool.and_eq_true] at paid
  refine ⟨_,Scalar.underlying legal done,?_,timely paid.2⟩
  intro i s hit
  exact of_decide_eq_true (List.all_eq_true.mp paid.1.2 (s,i)
    (List.mem_zipIdx_iff_getElem?.mpr hit))

end Accelerando.V3.Carousel
