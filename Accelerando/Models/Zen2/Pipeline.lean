import Accelerando.Models.Exits
import Accelerando.Models.Flow
import Accelerando.Models.Zen2.HotV4

namespace Accelerando.Zen2.Pipeline
open Flow

def address : Resource Op where
  units op := 2 * (op.reads + if op.indexed then op.writes else 0) +
    if !op.indexed && !op.isVector then op.writes else 0
  rate := 4

def stores : Resource Op where
  units := Op.writes
  rate := 1

def integer : Resource Op where
  units op := 10 * (if op.pipe = .integer then 1 else 0)
  rate := 33

def packing : Packing :=
  ⟨5, 4, Op.isVector, Op.compare, fun op => op.pipe == .branch⟩

def timing (lag : Nat) : Timing where
  load _ := 5
  forward op := if op.isVector then 8 else 6
  execute op :=
    let merge := op.reads > 0 && !op.isVector && op.data.any op.destinations.contains
    if op.pipe == .move && op.writes == 0 && !merge then 0 else 1
  lag op := if HotV3.rmw op then lag else 0

def releaseGates (extra : Nat) (rob ld st : Window) (pending : Pending) : List Gate :=
  [.ordered (fun _ => true) (fun _ => 0) rob,
   .ordered (fun op => op.reads > 0) (fun op => if HotV3.rmw op then extra else 0) ld,
   .ordered (fun op => op.writes > 0) (fun _ => 0) st,
   .pooled HotV2.executes pending]

def startGates (scheduler : Pending) : List Gate := [.pooled HotV2.executes scheduler]

def exits (allowance : Option Nat) : ExitPolicy := ⟨64, 21, allowance⟩

def profile (extra lag : Nat) (allowance : Option Nat := none) : Profile where
  packing
  timing := timing lag
  releaseGates := releaseGates extra {free := 224} {free := 44} {free := 48} {free := 100}
  startGates := startGates {free := 20}
  resources := [address, stores, integer]
  penalty := (exits allowance).cost

theorem readLaw (extra lag : Nat) (budget : Option Nat) :
    Capacity Op.reads (profile extra lag budget).price 2 := by
  apply Resource.unscale (r := address) (scale := 2) (Profile.covers (List.mem_cons_self ..))
    (by decide) _ (by decide)
  intro op
  simp only [address]
  omega

theorem writeLaw (extra lag : Nat) (budget : Option Nat) :
    Capacity Op.writes (profile extra lag budget).price 1 := by
  apply Resource.unscale (r := stores) (scale := 1)
    (Profile.covers (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by decide) _ (by decide)
  intro op
  simp [stores]

/- Match the frozen clocks on arbitrary traces, including unmeasured ones. -/

private def packet (c : HotV2.Rename) : Packet :=
  ⟨c.groups, c.room, c.vectors, c.compare⟩

private def view (extra : Nat) (c : HotV2.Clock) : State where
  packet := packet c.rename
  release := c.release
  span := c.span
  ready := c.ready
  releaseGates := releaseGates extra c.retirement c.loadQueue c.storeQueue c.waiting
  startGates := startGates c.scheduler

private theorem issues (c : HotV2.Rename) (op : Op) :
    packing.issue (packet c) op = packet (c.issue op) := by
  unfold packing Packing.issue HotV2.Rename.issue packet
  simp only
  split <;> rfl

private theorem admits (extra : Nat) (c : HotV2.Clock) (op : Op) (g : Nat) :
    (view extra c).admit op g = HotV2.releaseAt c op g := by
  simp only [State.admit, view, releaseGates, List.foldl_cons, List.foldl_nil,
    Gate.wait, ↓reduceIte, decide_eq_true_eq, HotV2.releaseAt, Nat.max_assoc]

private theorem completes (extra lag : Nat) (c : HotV2.Clock) (op : Op) (r : Nat) :
    (timing lag).completion (view extra c) op r = HotV2.completion c op r := by
  simp only [Timing.completion, view, timing, startGates, List.foldl_cons, List.foldl_nil,
    Gate.wait, HotV2.completion]
  generalize (op.pipe == .move && op.writes == 0 &&
    !(op.reads > 0 && !op.isVector && op.data.any op.destinations.contains)) = move
  cases move <;> rfl

private def configured (extra lag : Nat) (c : HotV2.Clock) (op : Op) :=
  let d := HotV3.step extra c op
  if HotV3.rmw op then
    {d with ready := stamp c.ready op (HotV2.completion c op d.release + lag)}
  else d

private theorem advances (extra lag : Nat) (budget : Option Nat)
    (c : HotV2.Clock) (op : Op) :
    (profile extra lag budget).step (view extra c) op = view extra (configured extra lag c op) := by
  unfold Profile.step
  simp only [profile, show (view extra c).packet = packet c.rename from rfl, issues, admits, completes]
  by_cases h : HotV3.rmw op = true
  · have nonzero : op.reads > 0 := by simpa [HotV3.rmw] using (Bool.and_eq_true _ _).mp h |>.1
    simp only [configured, HotV3.step, h, ↓reduceIte, view, timing, releaseGates, startGates,
      List.map_cons, List.map_nil, Gate.record, decide_eq_true_eq, nonzero, HotV2.step]
    <;> rfl
  · simp only [configured, HotV3.step, h, ↓reduceIte, view, timing, releaseGates, startGates,
      List.map_cons, List.map_nil, Gate.record, decide_eq_true_eq, HotV2.step]
    <;> rfl

private theorem project {A B : Type} (x : A) (old : A → Op → A) (new : B → Op → B)
    (f : A → B) (agrees : ∀ c e, new (f c) e = f (old c e)) (tr : List Op) :
    tr.foldl new (f x) = f (tr.foldl old x) := by
  induction tr generalizing x with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons, agrees, ih, List.foldl_cons]

private def visits (c : HotV2.Clock) : Visits := ⟨c.branches, c.exits⟩

private theorem control (extra lag : Nat) (budget : Option Nat) (c : HotV2.Clock) (op : Op) :
    (exits budget).visit (visits c) op = visits (configured extra lag c op) := by
  cases site : op.branchSite <;> by_cases h : HotV3.rmw op = true <;>
    simp only [visits, ExitPolicy.visit, site, configured, HotV3.step, h, ↓reduceIte, HotV2.step]
    <;> rfl

private def transfers (c : HotV2.Clock) := 2 * (c.loads + c.indexed) + c.scalar

private theorem charges (extra lag : Nat) (c : HotV2.Clock) (op : Op) :
    transfers (configured extra lag c op) = transfers c + address.units op := by
  by_cases h : HotV3.rmw op = true <;>
    simp only [transfers, configured, HotV3.step, h, Bool.false_eq_true, ↓reduceIte, HotV2.step, address]
    <;> omega

private theorem scalar (extra lag : Nat) (c : HotV2.Clock) (op : Op) :
    10 * (configured extra lag c op).alu = 10 * c.alu + integer.units op := by
  by_cases h : HotV3.rmw op = true <;>
    simp only [configured, HotV3.step, h, Bool.false_eq_true, ↓reduceIte, HotV2.step, integer] <;> rw [Nat.mul_add]

private theorem store (extra lag : Nat) (c : HotV2.Clock) (op : Op) :
    (configured extra lag c op).stores = c.stores + stores.units op := by
  by_cases h : HotV3.rmw op = true <;> simp only [configured, HotV3.step, h, ↓reduceIte] <;> rfl

private theorem agrees (extra lag : Nat) (budget : Option Nat) (tr : List Op) :
    (profile extra lag budget).price tr =
    let c := tr.foldl (configured extra lag) {}
    max c.pressure c.span + (exits budget).delay (visits c) := by
  let step := configured extra lag
  have state : (profile extra lag budget).measure tr = view extra (tr.foldl step {}) :=
    project ({} : HotV2.Clock) step _ _ (advances extra lag budget) tr
  have branch : (exits budget).cost tr = (exits budget).delay (visits (tr.foldl step {})) :=
    congrArg (exits budget).delay (project ({} : HotV2.Clock) step _ _ (control extra lag budget) tr)
  have count (r : Resource Op) (f : HotV2.Clock → Nat) (init : f {} = 0)
      (inc : ∀ c op, f (step c op) = f c + r.units op) :
      demand r.units tr = f (tr.foldl step {}) := by
    rw [demand_fold step f _ inc, init, Nat.zero_add]
  have mem : address.cycles tr = pressure (transfers (tr.foldl step {})) 4 :=
    congrArg (fun n => pressure n 4) (count address transfers rfl (charges extra lag))
  have wr : stores.cycles tr = (tr.foldl step {}).stores := by
    rw [Resource.cycles, count stores HotV2.Clock.stores rfl (store extra lag)]
    simp [stores, pressure]
  have alu : integer.cycles tr = pressure (10 * (tr.foldl step {}).alu) 33 :=
    congrArg (fun n => pressure n 33) (count integer (fun c => 10 * c.alu) rfl (scalar extra lag))
  unfold Profile.price Profile.forecast
  rw [state]
  simp only [profile, Resource.bottleneck, List.foldr_cons, List.foldr_nil, mem, wr, alu, branch]
  <;> rfl

theorem weighted (extra : Nat) (tr : List Op) :
    (profile extra 0).price tr = (HotV3.weighted extra tr).cycles := by
  have h : configured extra 0 = HotV3.step extra := by
    funext c op
    by_cases hr : HotV3.rmw op = true <;>
      simp only [configured, HotV3.step, hr, ↓reduceIte] <;> rfl
  rw [agrees, h]
  rfl

theorem delayed (lag : Nat) (tr : List Op) :
    (profile 2 lag (some 1)).price tr = HotV4.cycles (HotV4.measure tr lag) :=
  agrees 2 lag (some 1) tr

theorem hotV2 (tr : List Op) : (profile 0 0).price tr = HotV2.price tr := by
  have h : HotV3.step 0 = HotV2.step := by
    funext c op
    unfold HotV3.step
    split <;> rfl
  rw [weighted, HotV3.weighted, h]
  rfl

def third (tr : List Op) := max ((profile 0 0).price tr) ((profile 2 0).price tr)
def fourth (tr : List Op) := max (third tr) ((profile 2 1 (some 1)).price tr)

theorem hotV3 (tr : List Op) : third tr = HotV3.price tr := by
  rw [third, hotV2, weighted]; rfl

theorem hotV4 (tr : List Op) : fourth tr = HotV4.price tr := by
  rw [fourth, hotV3, delayed]; rfl

end Accelerando.Zen2.Pipeline
