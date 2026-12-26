import Accelerando.Results.Bitset.Tracked
import Accelerando.Results.Bitset.Service
import Accelerando.Schedule.Export

namespace Accelerando.Bitset.Spatial
open Joint V3.Packets

/-- Supply issue and dispatch times. Each ticket must coincide with
    every user; choosing the first does not bypass the other checks. -/
def mark (tr : Track) (dispatch : Nat → Nat) (issue : Assignment) : Assignment :=
  let schedule := tr.groups.map fun g =>
    let time := g.beats.head?.bind fun n => issue[n]?
    ((time.getD (0,0)).1,0)
  schedule ++ ((List.range issue.length).map fun i => (dispatch i,0)) ++ issue

def single (k : Kernel) (p : Phase) (marks : Assignment) :=
  assign ((machine .ports p).lower (track k)) marks

def scalar (lo hi : Nat) := mark (track .scalar) (· / 10)
  [(0,0),(1,0),(0,0),(1,0),(5,0),(5,0),(5,0),(5,0),(lo,0),(hi,0),(1,0)]

def face (a : Fin 8) (d : Nat) := a.val == d || (a.val+1)%8 == d

def settle (p : Phase) (d : Nat) :=
  if tier p = .triple then 8 else if face p.1 d then 7 else 6

def scalarTrain (p : Phase) := [scalar (settle p 0) (settle p 1)]

def stock (start l h r s t e : Nat) := mark (track .stock) (fun _ => start)
  [(l,0),(h,0),(r,0),(s,0),(t,2),(t,3),(e,0),(e,1),(start,0)]

def stockTrain (p : Phase) : List Assignment :=
  match tier p with
  | .clear => (List.range 3).map fun i =>
    let time := fun j => if i = j then 3 else i
    stock i (time 0) (time 1) (time 2) i (9+i) (11+i)
  | .double =>
    let touch := fun a => face a 0 || face a 1
    if touch p.1 && touch p.2 then
      let place := fun (v : Nat) => if v % 8 < 2 then 1 else 0
      [stock 0 (place p.1) (place (p.1.val+1)) (place p.2) (place (p.2.val+1)) 7 10]
    else if touch p.1 then [stock 0 1 1 0 0 7 10]
    else [stock 0 0 0 1 1 7 10]
  | .triple => [stock 0 0 0 1 1 7 11]

def cycle (p : Phase) := if tier p = .triple then 3 else 2

def witness (p : Phase) (k : Kernel) (solo : Assignment) (lat per calls : Nat)
    (train : List Assignment) :=
  let m := machine .ports p
  let jobs := m.lower (track k)
  let plan := assign jobs solo
  Legal m.supply .single jobs plan ∧ Done plan lat ∧
    train.length = calls ∧ Repeats m.supply jobs per (batch jobs train)

instance {p : Phase} {k : Kernel} {s : Assignment} {lat per n : Nat} {a : List Assignment} :
    Decidable (witness p k s lat per n a) := by unfold witness; infer_instance

def First (p : Phase) := witness p .scalar (scalar 6 6) 7 (cycle p) 1 (scalarTrain p)
def Fast (p : Phase) :=
  witness p .stock (stock 0 0 0 1 1 7 9) 11 (tier p).period (tier p).calls (stockTrain p)

instance {p : Phase} : Decidable (First p) := by unfold First; infer_instance
instance {p : Phase} : Decidable (Fast p) := by unfold Fast; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem certified : ∀ a b : Fin 8, First (a,b) ∧ Fast (a,b) := by
  -- One kernel reduction per row bounds the live decision cache.
  repeat refine Fin.forall_fin_succ.mpr ⟨by decide +kernel, ?_⟩
  exact fun i => Fin.elim0 i

theorem relax (p : Phase) (i : V3.Issue) : (machine .ports p).Refines (machine i p) := by
  apply Model.relax
  · rfl
  intro u _
  change supply .ports u ≤ supply i u
  cases i <;> cases u <;> first | exact Nat.le_refl _ | decide

theorem witness.attains {p : Phase} {k : Kernel} {solo : Assignment} {lat per calls : Nat}
    {train : List Assignment} (h : witness p k solo lat per calls train) (i : V3.Issue) :
    Reaches (machine i p) (slice p) (admits p) (routine k.bytes) ⟨lat,per,calls⟩ := by
  refine ⟨(correct k p).toImplements,admitted k p,?_⟩
  rintro tr ⟨_,_,pre,ran⟩
  rw [(correct k p).only pre ran]
  apply (relax p i).attains
  refine ⟨⟨_,h.1,trivial,h.2.1⟩,_,?_,h.2.2.2⟩
  exact (List.length_map _).trans h.2.2.1

theorem hard (p : Phase) (i : V3.Issue) :
    ∀ q, admits p q → Implements q (slice p) → (machine i p).clock.Total (slice p) q →
    ∃ t, q.Run (slice p) t ∧ (∀ d, (machine i p).clock.meets t d → 7 ≤ d) ∧
      ∀ per tr, Repeats (machine i p).supply ((machine i p).lower t) per tr →
        (tier p).period * tr.length ≤ per * (tier p).calls := by
  intro q allowed ok total
  obtain ⟨u,tr,ran⟩ := (ok.total _ ((trial p).legal full)).2
  have path : q.Run (slice p) tr := ⟨_,_,(trial p).legal full,ran⟩
  obtain ⟨_,hit⟩ := total _ path
  exact ⟨_,path,fun _ => latency allowed ok ran,
    fun _ _ rep => (interval allowed ok ran hit rep).1⟩

theorem fastest (p : Phase) (i : V3.Issue) :
    Fastest (machine i p) (slice p) (admits p) (routine Kernel.stock.bytes)
      (tier p).period (tier p).calls := by
  have hit := witness.attains (certified p.1 p.2).2 i
  apply hit.fastest
  · intro q allowed ok total
    obtain ⟨t,ran,_,rate⟩ := hard p i q allowed ok total
    exact ⟨t,ran,rate⟩
  change 0 < (tier p).calls
  cases tier p <;> decide

theorem earliest (p : Phase) (i : V3.Issue) :
    (machine i p).clock.Optimal (slice p) (admits p) (routine Kernel.scalar.bytes) 7 := by
  have hit := witness.attains (certified p.1 p.2).1 i
  refine ⟨hit.correct,hit.admitted,fun _ ran => (hit.fits _ ran).1,?_⟩
  intro q allowed ok total
  obtain ⟨t,ran,delay,_⟩ := hard p i q allowed ok total
  exact ⟨t,ran,delay⟩

/-- In any layout with a collision, the same body reaches both minima. -/
theorem together (p : Phase) (i : V3.Issue) (collision : tier p ≠ .clear) :
    Linked (machine i p) (slice p) (admits p) routine
      [(Kernel.scalar.bytes,⟨7,(tier p).period,(tier p).calls⟩)] := by
  have time : cycle p = (tier p).period := by
    unfold cycle
    cases e : tier p <;> simp [e,Class.period] at collision ⊢
  have n : 1 = (tier p).calls := by cases e : tier p <;> simp [e,Class.calls] at collision ⊢
  have hit := witness.attains (certified p.1 p.2).1 i
  rw [time,n] at hit
  have rate : Fastest (machine i p) (slice p) (admits p) (routine Kernel.scalar.bytes)
       (tier p).period (tier p).calls := by
    apply hit.fastest _ (fastest p i).positive
    exact (fastest p i).floor
  exact ⟨by simp,Joint.singleton (earliest p i) rate (hard p i)⟩

end Accelerando.Bitset.Spatial
