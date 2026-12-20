import Accelerando.Bounds.Palette

namespace Accelerando.Tape
open Palette

inductive Term (K F : Type) where
  | read (key : K)
  | binary (op : F) (left right : Term K F)
  deriving DecidableEq, Repr

structure Wire (K F : Type) where
  source : Nat
  lane : Nat
  term : Term K F
  deriving DecidableEq, Repr

inductive Step (K J F : Type) where
  | read (keys : List K)
  | mix (op : F) (args : List (Wire K F × Wire K F))
  | write (cells : List J) (values : List (Wire K F))
  | leave
  deriving DecidableEq, Repr

structure Row (C K J F : Type) where
  form : C
  step : Step K J F
  deriving DecidableEq, Repr

abbrev Script (C K J F : Type) := List (Row C K J F)

variable {C K J F V : Type}

def Term.eval (op : F → V → V → V) (x : K → V) : Term K F → V
  | .read k => x k
  | .binary f a b => op f (a.eval op x) (b.eval op x)

def Step.output : Step K J F → List (Term K F)
  | .read ks => ks.map .read
  | .mix f args => args.map fun (a,b) => .binary f a.term b.term
  | _ => []

def Step.keys : Step K J F → List K
  | .read ks => ks
  | _ => []

def Step.dest : Step K J F → List J
  | .write ds _ => ds
  | _ => []

def Step.wires : Step K J F → List (Wire K F)
  | .mix _ args => args.flatMap fun (a,b) => [a,b]
  | .write _ vs => vs
  | _ => []

def Row.node (r : Row C K J F) : Node C :=
  ⟨r.form,(r.step.wires.map Wire.source).eraseDups⟩

def path (t : Script C K J F) := t.map Row.node

def step (t : Script C K J F) (i : Nat) : Step K J F :=
  (t[i]?.map Row.step).getD .leave

def Step.matches [DecidableEq J] : Step K J F → Role → Bool
  | .read ks, .probe w => decide (ks.length ≤ w)
  | .mix .., .compute | .leave, .leave => true
  | .write ds vs, .emit w => decide (ds.Nodup ∧ ds.length = vs.length ∧ ds.length ≤ w)
  | _, _ => false

def Wired (t : Script C K J F) (i : Nat) (w : Wire K F) :=
  w.source < i ∧ (step t w.source).output[w.lane]? = some w.term

instance [DecidableEq K] [DecidableEq F] {t : Script C K J F} {i : Nat} {w : Wire K F} :
    Decidable (Wired t i w) := by unfold Wired; infer_instance

variable [DecidableEq J]

def check [DecidableEq K] [DecidableEq F] (roles : C → Role) (t : Script C K J F) :=
  t.zipIdx.all fun (r,i) =>
    r.step.matches (roles r.form) && r.step.wires.all fun w => decide (Wired t i w)

def ledger (t : Script C K J F) (init : J → V)
    (code : (K → V) → Option (Term K F) → V) : Ledger K J V where
  initial := init
  keys i := (step t i).keys
  signal i x b := code x (step t i).output[b]?
  targets i _ := (step t i).dest
  select i _ d :=
    let ds := (step t i).dest
    if d ∈ ds then some (ds.idxOf d) else none
  data i x b := code x ((step t i).wires[b]?.map Wire.term)

def value (zero : V) (op : F → V → V → V) (x : K → V) (term : Option (Term K F)) :=
  (term.map (Term.eval op x)).getD zero

variable [DecidableEq K] [DecidableEq F]
    {t : Script C K J F} {a : Alphabet C V} {x : K → V}
    (checked : check a.role t) (init : J → V) (zero : V) (op : F → V → V → V)

include checked in
private theorem row {i : Nat} {n : Node C} (atNode : (path t)[i]? = some n) :
    (step t i).matches (a.role n.form) ∧
    (∀ w ∈ (step t i).wires, Wired t i w) ∧
    n.refs = ((step t i).wires.map Wire.source).eraseDups := by
  unfold path at atNode
  rw [List.getElem?_map] at atNode
  obtain ⟨r,get,rfl⟩ := Option.map_eq_some_iff.mp atNode
  have v := List.all_eq_true.mp checked (r,i) (List.mem_zipIdx_iff_getElem?.mpr get)
  simp only [step,get,Option.map_some,Option.getD_some,Row.node]
  exact ⟨(Bool.and_eq_true_iff.mp v).1,
    fun w h => of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp v).2 _ h),trivial⟩

omit [DecidableEq K] [DecidableEq F] in
private theorem ready {w : Wire K F} {i : Nat} (h : Wired t i w) (y : K → V) :
    (ledger t init (value zero op)).signal w.source y w.lane = w.term.eval op y := by
  simp [ledger,h.2,value]

include checked in
theorem accounts (x : K → V) : Local a (path t) x (ledger t init (value zero op)) := by
  constructor
  · intro i n w here kind
    have h := (row checked here).1
    rw [kind] at h
    cases r : step t i <;> simp [r,Step.matches] at h
    rename_i ks
    refine ⟨by simpa [ledger,r,Step.keys] using h,?_⟩
    intro y _
    constructor
    · intro same
      funext b
      simp only [ledger,r,Step.output,List.getElem?_map]
      cases loc : ks[b]? with
      | none => rfl
      | some k =>
        have mem : k ∈ (ledger t init (value zero op)).keys i := by
          simpa [ledger,r,Step.keys] using (List.mem_iff_getElem?.mpr ⟨b,loc⟩)
        exact same _ mem
    intro b
    simp only [ledger,r,Step.output,List.getElem?_map]
    cases ks[b]? with
    | none => exact .inl rfl
    | some k => exact .inr (.inr ⟨k,rfl⟩)
  · intro i n here notRead y same
    obtain ⟨h,valid,refs⟩ := row checked here
    have eq : ∀ w ∈ (step t i).wires, w.term.eval op x = w.term.eval op y := by
      intro w mem
      have parent : w.source ∈ n.refs := by
        rw [refs,List.mem_eraseDups]
        exact List.mem_map_of_mem mem
      rw [← ready init zero op (valid _ mem) x,← ready init zero op (valid _ mem) y,same _ parent]
    funext b
    simp only [ledger]
    cases r : step t i with
    | read ks =>
      cases role : a.role n.form <;> simp [r,role,Step.matches] at h
      exact False.elim (notRead _ role)
    | leave | write => rfl
    | mix f args =>
      simp only [Step.output,List.getElem?_map]
      cases loc : args[b]? with
      | none => rfl
      | some pair =>
        have use := List.mem_iff_getElem?.mpr ⟨b,loc⟩
        have wires : ∀ z ∈ [pair.1,pair.2], z ∈ (step t i).wires := by
          intro z mem
          rw [r,Step.wires]
          exact List.mem_flatMap.mpr ⟨pair,use,mem⟩
        change op f (pair.1.term.eval op x) (pair.2.term.eval op x) = _
        rw [eq _ (wires pair.1 (by simp)),eq _ (wires pair.2 (by simp))]
        rfl
  · intro i n w here kind y
    have h := (row checked here).1
    rw [kind] at h
    funext b
    simp only [ledger]
    cases r : step t i <;> first | rfl | simp [r,Step.matches] at h
  · intro i n here kind
    have h := (row checked here).1
    rw [kind] at h
    cases r : step t i <;> simp [r,Step.matches] at h
  · intros; rfl
  · intro i n w here kind y
    have h := (row checked here).1
    rw [kind] at h
    cases r : step t i <;> simp [r,Step.matches] at h
    simp only [ledger,r,Step.dest]
    refine ⟨h.2.2,?_⟩
    intro d b hit
    split at hit
    · assumption
    contradiction
  intro i n w here _ b _
  obtain ⟨_,valid,refs⟩ := row checked here
  cases get : (step t i).wires[b]? with
  | none => left; intro y; simp [ledger,get,value]
  | some z =>
    have mem := List.mem_iff_getElem?.mpr ⟨b,get⟩
    have parent : z.source ∈ n.refs := by
      rw [refs,List.mem_eraseDups]
      exact List.mem_map_of_mem mem
    right
    refine ⟨z.source,parent,z.lane,?_⟩
    intro y
    rw [ready init zero op (valid _ mem) y]
    simp [ledger,value,get]

/-- None is an old destination lane, not an expression in the inputs. -/
def symbolic (roles : C → Role) (t : Script C K J F) : J → Option (Term K F) :=
  result ⟨roles,[]⟩ (path t) (ledger t (fun _ => none) (fun _ v => v)) (fun _ => none)

def execute (a : Alphabet C V) (t : Script C K J F) (zero : V) (op : F → V → V → V)
    (x : K → V) (init : J → V) :=
  result a (path t) (ledger t init (value zero op)) x

omit [DecidableEq K] [DecidableEq F] in
theorem sound {j : J} {v : Term K F} (h : symbolic a.role t j = some v) :
    execute a t zero op x init j = v.eval op x := by
  let ghost := ledger t (fun _ => none) (fun _ z => z)
  let tokens := offer (⟨a.role,[]⟩ : Alphabet C (Option (Term K F)))
    ghost (fun _ => none) j
  have commute : offer a (ledger t init (value zero op)) x j =
      fun e => (tokens e).map (value zero op x) := by
    funext e
    simp only [tokens,ghost,offer,ledger]
    cases a.role e.1.form <;> try rfl
    rename_i w
    by_cases present : j ∈ (step t e.2).dest
    · by_cases ok : (step t e.2).dest.idxOf j < w <;> simp [present,guard,ok] <;> rfl
    simp [present]
  change ((path t).zipIdx.reverse.filterMap tokens).headD none = some v at h
  unfold execute result
  rw [commute,← List.map_filterMap]
  cases get : (path t).zipIdx.reverse.filterMap tokens with
  | nil => rw [get] at h; contradiction
  | cons z zs =>
    rw [get] at h
    change z = some v at h
    subst z
    rfl

end Accelerando.Tape
