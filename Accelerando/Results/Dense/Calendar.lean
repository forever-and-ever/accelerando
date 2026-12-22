import Accelerando.Results.Dense.Stream

namespace Accelerando.Dense
open AArch64.Panel Joint V3 V3.Weave

/-- The nominal beginning of panel p. Successive spacings are 21,21,22. -/
def beginAt (p : Nat) := 64*p/3

/-- Both beats of a pair dispatch together. Columns are indexed in
    memory order; the code walks the array in a different order. -/
def door : Part → Nat
  | .enter => 0
  | .beat k i =>
    let table := match k with
      | .left => [0,2,4,7,0,2,5,8,0,3,6,9,1,4,6,10]
      | .right => [1,3,6,9,1,4,7,10,2,5,7,10,3,5,8,11]
      | .mix => [1,3,6,9,1,4,7,10,2,5,8,11,3,5,8,11]
      | .write => [6,9,12,12,7,10,12,13,8,11,12,13,9,11,12,13]
    table[i/2]?.getD 0
  | .add _ | .sub => 14
  | .branch => 15
  | .leave => 16

def launch (v : Part) := dispatch (operation (fun _ => 0) (0,v)).form

def control (v : Part) := match v with
  | .branch | .leave => route 1 [.branch]
  | _ => route 1 [.simple]

theorem launch_form (φ : Phase) (p : Nat) (v : Part) :
    dispatch (operation φ (p,v)).form = launch v := by
  cases v with
  | beat k _ => cases k <;> rfl
  | _ => rfl

/-- z is an absolute virtual sector, including the panel number. -/
def time (k : Kind) (z : Nat) :=
  let i := z%6/2
  let base := 13 + 4*(z/6)
  match k with
  | .left => base + i
  | .right => base + (if z%2 = 0 then (i+2)%3 else 3)
  | .mix => base + 13 + (i+1)%3
  | .write => base + 16 + (i+1)%3

def service (k : Kind) (z : Nat) := match k with
  | .left | .right => route 6 [.load,.address,.result,.setup,.bank (z%8)]
  | .mix => route 2 [if z%2 = 0 then .v2 else .v3]
  | .write => if z%2 = 0 then route 2 [.store,.address,.v0,.setup,.bank (z%8)]
              else route 2 [.store,.address,.v1,.bank (z%8)]

def serviceSlot (k : Kind) (z : Nat) : Slot V3.Unit := ⟨time k z,service k z⟩

def seat (φ : Phase) (p : Nat) : Part → Slot V3.Unit
  | .beat k i => serviceSlot k (32*p + column φ k i)
  | v => ⟨beginAt p + door v,control v⟩

def marks (φ : Phase) (origin : Nat) : Id → Mark V3.Unit
  | (p,v) => ⟨beginAt (origin+p) + door v, seat φ (origin+p) v⟩

def command : V3.Unit → Bool
  | .dispatch | .loadsIn | .branchesIn | .branch | .simple => true
  | _ => false

def portion (isCommand : Bool) (r : V3.Unit) (t : Nat) :=
  if command r = isCommand then supply r t else 0

theorem room (r : V3.Unit) (t : Nat) : portion true r t + portion false r t ≤ supply r t := by
  cases h : command r <;> simp [portion,h]

/-- One 21-tick control window. Reserve MOVZ and RET even for
    interior panels. The execution of data work is in another loom. -/
def controllers : Loom (Bool × Part) V3.Unit :=
  ⟨(parts sweep true true).map (false,·) ++
      (parts [] true true).map (true,·),
    fun (exec,v) => ⟨door v,if exec then control v else launch v⟩⟩

/-- Four three-tile groups suffice to repeat the eight bank numbers.
    The service times deliberately overhang this 16-cycle motif. -/
def fabric : Loom AArch64.Panel.Name V3.Unit :=
  ⟨[Kind.left,.right,.mix,.write].flatMap fun k => (List.range 24).map (k,·),
    fun (k,i) => serviceSlot k i⟩

theorem fabric_mem (k : Kind) {i : Nat} (lt : i < 24) : (k,i) ∈ fabric.keys := by
  cases k <;> simp [fabric,lt]

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem control_ok : Fits (portion true) (footprint .single controllers.plan) ∧
    ∀ d ∈ footprint .single controllers.plan, d.tick < 21 := by decide +kernel

theorem fabric_ok : Fits (portion false) (footprint (.periodic 16) fabric.plan) := by
  decide +kernel

def calendar (n : Nat) :=
  (controllers.copies (3*n) beginAt).stack (fabric.copies (4*n) (· * 16))

theorem paid (n : Nat) :
    Fits supply (footprint (.periodic (64*n)) (calendar n).plan) := by
  apply Loom.stack_fits _ _ _ _ _ _ room
  · exact Loom.space (fun _ _ => rfl) control_ok.1 control_ok.2
      (by unfold beginAt; intros; omega) (by unfold beginAt; intros; omega)
  have whole := Loom.fill (by decide : 0 < 16) (4*n) (fun _ _ => rfl) fabric_ok
  rw [show 4*n*16 = 64*n by omega] at whole
  exact whole

end Accelerando.Dense
