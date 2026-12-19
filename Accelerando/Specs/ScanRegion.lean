import Accelerando.Bounds.Port
import Accelerando.Bounds.ReadWindow
import Accelerando.Specs.Prefix

namespace Accelerando.Scan

/-- Vary memory independently of the entry registers. The caller sees
    the answer, its memory, and exactly the live register projection. -/
structure Region (R V : Type) where
  accepts : R → Prop
  base : R → Nat
  size : R → Nat
  hit : Byte → Bool
  offset : R → Nat
  live : R → V

namespace Region
variable {R V : Type} (r : Region R V) {w : Nat}

def answer (c : R) := first r.hit (r.base c) (r.size c)
def index (s : R × Memory) := (r.size s.1,r.answer s.1 s.2)
def view (s : R × Memory) := (r.live s.1,s.2,r.offset s.1)
def expected (s : R × Memory) := (r.live s.1,s.2,r.answer s.1 s.2)

def contract := Contract.observing (fun s => r.accepts s.1) r.expected r.view

def trial (c : R) (valid : r.accepts c) : Experiment r.contract (r.answer c) where
  start x := (c,x)
  legal _ := valid
  extract t := r.offset t.1
  result _ _ post := (Prod.mk.inj (Prod.mk.inj post).2).2

def allowed (w : Nat) (p : Behavior (R × Memory) (List Nat)) :=
  ∀ c, ∀ valid : r.accepts c, ∀ m, (r.trial c valid).Replay (readWindow w) m List.length p

/-- Sufficient local rule, including programs with mutable intermediate
    storage. Read events need only pay for windows covering their cells. -/
theorem localReads {S E : Type} {read write : E → Nat}
    (machine : Store.Machine S Nat Byte E)
    (enter : R → S) (leave : S → R) (trace : List E → List Nat)
    (paid : machine.Funds (fun a k => a ≤ k ∧ k < a+w) read write)
    (budget : ∀ es, demand read es ≤ (trace es).length) :
    r.allowed w (Store.Port.behavior {
      machine
      enter := fun s => enter s.1
      load := Prod.snd
      leave := fun u cells => (leave u,cells)
      trace }) := by
  intro c valid m
  apply Store.Port.covered _ _ _ _ _ paid budget _ id
  · intro z a same k inside
    have eq := congrFun same ⟨k-a,by omega⟩
    change m k = z k
    simpa only [readWindow,id,Nat.add_sub_of_le inside.1] using eq
  · intros; rfl
  · intro; rfl

def cost (w : Nat) (k : Nat × Nat) := pressure (extent k.1 k.2) w

def tight (w : Nat) (s : R × Memory) (tr : List Nat) :=
  ReadWindow.Tight w (r.base s.1) (extent (r.size s.1) (r.index s).2) tr

/-- No return-slot overhead. The lower bound holds for each entry,
    even when a rival chooses its windows adaptively. -/
theorem required (pos : 0 < w) (on : ∃ b, r.hit b = true) (off : ∃ b, r.hit b = false)
    {p : Behavior (R × Memory) (List Nat)} (paid : r.allowed w p)
    (ok : Implements p r.contract) {s t tr} (pre : r.contract.pre s)
    (ran : p.returns s t tr) :
    cost w (r.index s) ≤ tr.length := by
  obtain ⟨_,det,le⟩ := (paid s.1 pre s.2).determines ok ran
  have bound := ReadWindow.bound ((least r.hit (r.base s.1) (r.size s.1) s.2).basis on off) pos det
  simp only [FirstAt.basis,List.length_range'] at bound
  exact Nat.le_trans bound le

theorem certify (pos : 0 < w) (on : ∃ b, r.hit b = true) (off : ∃ b, r.hit b = false)
    {p : Behavior (R × Memory) (List Nat)}
    (proof : Implements p r.contract ∧
      ∀ {s t tr}, r.contract.pre s → p.returns s t tr → r.tight w s tr) :
    ProfileOptimal r.contract (r.allowed w) List.length p r.index (cost w) := by
  obtain ⟨ok,paths⟩ := proof
  refine ⟨ok,?_,fun pre ran => Nat.le_of_eq (paths pre ran).length,?_⟩
  · intro c h m t tr ran
    let e := r.trial c h
    have reads := (paths (e.legal m) ran).covers
    refine ⟨tr,Nat.le_refl _,?_⟩
    intro y same
    obtain ⟨u,v,other⟩ := (ok.total _ (e.legal y)).2
    refine ⟨u,v,other,?_⟩
    change e.extract t = e.extract u
    rw [e.result m t (ok.result (e.legal m) ran),e.result y u (ok.result (e.legal y) other)]
    exact ((least r.hit (r.base c) (r.size c) m).congr (reads.same same)).eq.symm
  intro q paid correct s pre
  obtain ⟨t,tr,ran⟩ := (correct.total _ pre).2
  exact ⟨s,t,tr,pre,rfl,ran,r.required pos on off paid correct pre ran⟩

end Region
end Accelerando.Scan
