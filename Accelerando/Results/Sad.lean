import Accelerando.Bounds.Program
import Accelerando.ISA.AArch64.Calling
import Accelerando.Specs.Sad

namespace Accelerando.Sad
open AArch64.AAPCS64

abbrev Entry := Call Registers Memory

def plane (r : Registers) (i : Nat) : Plane := ⟨(r.x i).toNat, (r.x (i+1)).toInt⟩
def value (s : Entry) := score (plane s.regs 0) (plane s.regs 2) s.data
def result (s : Entry) := (s.regs.x 0).toNat % 2^32

def contract := abi.protect Call.regs (.observing
  (fun s : Entry => (plane s.regs 0).valid ∧ (plane s.regs 2).valid)
  (fun s => (s.data, value s)) (fun s => (s.data, result s)))

/-- Every requested span is exactly a row. A split row costs two
    sectors, even though neither neighboring pixel may be fetched. -/
def starts (r : Registers) := (List.finRange 16).flatMap fun y =>
  [((plane r 0).start y).toNat, ((plane r 2).start y).toNat]

def charge (addresses : List Nat) := transfers 16 16 addresses
def log (r : Registers) := charge (starts r)

theorem log_le (r : Registers) : (log r).length ≤ 64 := by
  have n : (starts r).length = 32 := by
    unfold starts
    simp [List.length_flatMap]
    decide +kernel
  exact Nat.le_trans (transfers_le (by decide : 0 < 16) (Nat.le_refl _) (starts r))
    (by rw [n]; exact Nat.le_refl _)

theorem covers (r : Registers) (i : Nat) (which : i = 0 ∨ i = 2) (y x : Lane) :
    (plane r i).addr y x / 16 ∈ log r := by
  refine List.mem_flatMap.mpr ⟨((plane r i).start y).toNat,?_,
    (mem_sectors (by decide) _).mpr ⟨x,rfl⟩⟩
  exact List.mem_flatMap.mpr ⟨y,List.mem_finRange _,by rcases which with rfl | rfl <;> simp⟩

/-- The probe machine charges reads, not arithmetic. No out-of-slice
    bytes, including on edge sectors, occur in the score. -/
theorem determines (r : Registers) (m : Memory) :
    DeterminesAt (sector 16) (score (plane r 0) (plane r 2)) m (log r) := by
  intro n eq
  have atByte (k : Nat) (h : k/16 ∈ log r) : m k = n k := by
    have a := congrFun (eq _ h) (⟨k%16,by omega⟩ : Lane)
    simpa only [sector, Nat.mul_comm (k/16), Nat.div_add_mod] using a
  unfold score
  apply congrArg total
  funext y
  apply congrArg total
  funext x
  rw [atByte _ (covers r 0 (.inl rfl) y x),
      atByte _ (covers r 2 (.inr rfl) y x)]

def finish (s : Entry) : Entry :=
  let regs := {s.regs with x := fun i => if i = 0 then BitVec.ofNat 64 (value s) else s.regs.x i}
  ⟨resume regs,s.data⟩

def rows : Behavior Entry (List Nat) :=
  .graph fun s t tr => t = finish s ∧ tr = log s.regs

theorem correct : Implements rows contract := by
  apply Behavior.graph_implements
  intro s _
  refine ⟨_,_,⟨rfl,rfl⟩,⟨?_,Prod.ext rfl ?_⟩,fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  · simp [abi, view, finish, resume]
  have small : value s ≤ 65280 := fits _ _ _
  change result (finish s) = value s
  simp [result, finish, resume]
  omega

private def args : Registers where
  x := fun i => if i = 0 then 4097 else if i = 2 then 4609 else if i = 30 then 0x40000 else 32
  v := fun _ _ => 0
  sp := 0x80000
  pc := 0x10000
  control := 0
  nep := false

def trial : Experiment contract (score left right) where
  start m := ⟨args,m⟩
  legal _ := by
    change abi.ready args ∧ (plane args 0).valid ∧ (plane args 2).valid
    simp only [abi, Plane.valid]
    decide +kernel
  extract := result
  result _ _ post := (Prod.mk.inj post.2).2

def Admitted := trial.Replay (sector 16) (fun _ => 0) (List.length (α := Nat))

/-- Relax each access to a complete sector. A machine may have arbitrary
    private state and a separate spill area. An event lists charged reads
    and a write budget; only the reads contribute to this objective. -/
abbrev Event := List Nat × Nat
abbrev Block := Lane → BitVec 8

def interpreter {S : Type} (m : Store.Machine S (Nat ⊕ Nat) Block Event)
    (init : Registers → S) (finish : S → Registers) (scratch : Nat → Block) :
    Store.Port Entry (List Nat) S (Nat ⊕ Nat) Block Event where
  machine := m
  enter s := init s.regs
  load s := Sum.elim (sector 16 s.data) scratch
  leave u mem := ⟨finish u,fun k => mem (.inl (k/16)) ⟨k%16,by omega⟩⟩
  trace es := es.flatMap Prod.fst

theorem transfer {S : Type} (m : Store.Machine S (Nat ⊕ Nat) Block Event)
    (init : Registers → S) (finish : S → Registers) (scratch : Nat → Block)
    (paid : m.Pays (fun e => e.1.length) Prod.snd) :
    Admitted (interpreter m init finish scratch).behavior := by
  apply Store.Port.replay _ trial _ _ paid _ (fun _ => rfl) (Sum.elim id (fun _ => 0))
  · intro y k same
    cases k with
    | inl => exact same
    | inr => rfl
  · intros; rfl
  intro es
  change demand (fun e : Event => e.1.length) es ≤ (es.flatMap Prod.fst).length
  induction es with
  | nil => exact Nat.le_refl _
  | cons _ _ ih =>
    rw [List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (Nat.le_refl _) ih

/-- The relaxed implementation asks for the sectors in one batch and
    reconstructs only the requested values. Duplicates are charged. -/
private def recover (keys : List Nat) (values : List Block) : Memory :=
  fun k => values[keys.idxOf (k/16)]?.getD (fun _ => 0) ⟨k%16,by omega⟩

private theorem recover_score (s : Entry) :
    value ⟨s.regs,recover (log s.regs) ((log s.regs).map (sector 16 s.data))⟩ = value s := by
  symm
  apply determines
  intro k hit
  funext i
  have index := List.idxOf_lt_length_of_mem hit
  have base : (k*16+i.val)/16 = k := by omega
  have off : (k*16+i.val)%16 = i.val := by omega
  have pos : (⟨(k*16+i.val)%16, by omega⟩ : Lane) = i := Fin.ext off
  unfold sector recover
  simp only [base,pos,List.getElem?_map,List.getElem?_eq_getElem index,
    List.getElem_idxOf,Option.map_some,Option.getD_some]

private def request : Store.Machine (Registers × Bool) (Nat ⊕ Nat) Block Event where
  choose s a := (if s.2 then .stop else
    .issue (log s.1,0) ((log s.1).map .inl) fun xs =>
      ([],(finish ⟨s.1,recover (log s.1) xs⟩).regs,true)) = a
  permit _ e ks edits := ks.length ≤ e.1.length ∧ edits.length ≤ e.2

theorem admitted : Admitted rows := by
  let p := interpreter request (fun r => (r,false)) Prod.fst (fun _ _ => 0)
  suffices p.behavior = rows by
    rw [← this]
    exact transfer request _ _ _ (fun _ _ _ _ h => h)
  apply Store.Port.graph
  intro s
  refine Store.Machine.Ensures.issue (fun _ => Iff.rfl) ?_ ?_
  · exact ⟨Nat.le_of_eq (List.length_map _),Nat.le_refl _⟩
  refine Store.Machine.Ensures.stop (fun _ => Iff.rfl) ⟨?_,?_⟩
  · have restored : (fun k => sector 16 s.data (k/16) ⟨k%16,by omega⟩) = s.data := by
      funext k; simp [sector,Nat.mul_comm (k/16),Nat.div_add_mod]
    simp only [p,interpreter,Store.overlay,List.foldl_nil,List.map_map,Function.comp_def,
      Sum.elim_inl,finish,recover_score,restored]
  · simp [p,interpreter]

theorem optimal : WorstOptimal contract Admitted List.length rows 64 := by
  refine ⟨correct,admitted,?_,?_⟩
  · rintro _ ⟨s,_,_,_,rfl⟩
    exact log_le _
  intro q allowed ok
  apply trial.force (fun _ => 0) ok
  intro t tr ran
  have h := (trial.replay_iff basis ok).mp allowed t tr ran
  simpa only [basis, List.length_range'] using h

end Accelerando.Sad
