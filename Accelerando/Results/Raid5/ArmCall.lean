import Accelerando.ISA.AArch64.Calling
import Accelerando.ISA.Symbol
import Accelerando.Models.Return
import Accelerando.Results.Raid5.Call
import Accelerando.Results.Raid5.Rendezvous

namespace Accelerando.Raid5.Arm.Function
open AArch64 AAPCS64 Neoverse

abbrev Entry := Call Registers Pages

def placed (s : Entry) := Placed fun i => s.regs.x i.val

def contract := (abi.function task).restrict placed

private def initial (s : Entry) : State :=
  ⟨fun _ => 0, (s.regs.x 5).toNat, s.regs.v, s.data.out⟩

private def merge (s : Entry) (t : State) : Entry :=
  let x := fun i =>
    if i ≤ 4 then s.regs.x i + BitVec.ofNat 64 (t.offset i)
    else if i = 5 then BitVec.ofNat 64 t.left else s.regs.x i
  ⟨{s.regs with x, v := t.v}, {s.data with out := t.out}⟩

def region (code : List Nat) :=
  ISA.decode (fun s : Entry => Executes code s.data.input (initial s)) merge schedule

def run (code : ISA.Symbol) :=
  (region code.region).seq (ABI.tail code.suffix ret resume) withReturn

def symbol : ISA.Symbol := ⟨Wide.image,ret⟩
def trace := withReturn Wide.Join.trace ()

private theorem saved (s : Entry) {t : State} {code : List Nat} {path : List Insn}
    (ran : Executes code s.data.input (initial s) t path) :
    abi.expect (merge s t).regs = abi.expect s.regs := by
  have x (i : Fin 11) : ¬19 + i.val ≤ 4 := by omega
  have y (i : Fin 11) : 19 + i.val ≠ 5 := by omega
  have kept : (fun i : Fin 8 => fun j : Fin 8 => t.v (8+i.val) j.val) =
      (fun i : Fin 8 => fun j : Fin 8 => s.regs.v (8+i.val) j.val) := by
    funext i j
    rw [ran.preserved (by omega) (by omega)]; rfl
  simp [abi, view, merge, x, y, kept]

set_option maxRecDepth 100000

private theorem body : Uniform (region Wide.image) (abi.body task) Wide.Join.trace := by
  apply ISA.lift (path := Wide.body.path)
  · simp only [schedule, footprint, lower, Wide.checked]
    rfl
  · intro s ok
    obtain ⟨t,ran,out⟩ := Wide.correct s.data.input (initial s) (fun _ _ => rfl)
    refine ⟨t,ran,ok.1,saved s ran,?_⟩
    exact Prod.ext rfl (Prod.ext rfl (funext fun i => out i.val i.isLt))
  · exact fun h g => Executes.unique h g

theorem correct : Uniform (run symbol) contract trace :=
  (ABI.lift body epilogue withReturn).restrict placed

theorem replacement {T : Type} {p : Behavior Entry T} (ok : Implements p contract) :
    Agree contract.pre (fun s => (abi.observe s.regs, observe s.data)) (run symbol) p :=
  correct.toImplements.agree ok (abi.observes task visible)

/-- All register, stack and old-output contents are fixed here. The
    execution proof above, in contrast, quantifies over every entry. -/
def trial : Experiment contract answer where
  start x := ⟨⟨fun i => BitVec.ofNat 64 ((i+1) * 4096), fun _ _ => 0,
    0x40000, 0x80000, 0, false⟩, filled x⟩
  legal x := by
    refine ⟨⟨⟨by simp only; decide +kernel,rfl⟩,trivial⟩,?_⟩
    simp only [placed, Placed]
    decide +kernel
  extract t := written t.data
  result _ _ post := (Prod.mk.inj (Prod.mk.inj post.2).2).2

def reads (t : Schedule) := 16 * demand Op.reads t.ops

def Admitted (p : Behavior Entry Schedule) :=
  trial.Replay (fun x : Raid5.Memory => x) hard reads p ∧
  ∀ t tr, p.returns (trial.start hard) t tr →
    Written (written (filled hard)) (written t.data) 16 Op.writes tr.ops

theorem admitted : Admitted (run symbol) := by
  constructor
  · apply (trial.replay_iff (inputBasis hard) correct.toImplements).mpr
    intro t tr ran
    rw [correct.only (trial.legal hard) ran]
    simp only [inputBasis, List.length_range]
    decide +kernel
  intro t tr ran
  rw [correct.only (trial.legal hard) ran]
  refine ⟨List.finRange 4096, ?_, ?_⟩
  · exact fun i miss => absurd (List.mem_finRange i) miss
  rw [List.length_finRange]
  decide +kernel

theorem floor {p : Behavior Entry Schedule} (allowed : Admitted p) (ok : Implements p contract)
    {t tr} (ran : p.returns (trial.start hard) t tr) :
    1024 ≤ demand Op.reads tr.ops ∧ 256 ≤ demand Op.writes tr.ops := by
  have r := (trial.replay_iff (inputBasis hard) ok).mp allowed.1 _ _ ran
  simp only [inputBasis, List.length_range, reads] at r
  have w := allowed.2 t tr ran
  have out := trial.result hard t (ok.result (trial.legal hard) ran)
  change written t.data = answer hard at out
  rw [out] at w
  have paid := w.work (List.nodup_finRange _) (fun i _ => changed i)
  rw [List.length_finRange] at paid
  omega

theorem certify (c : Core)
    (paid : Rendezvous.price c trace = (Locality.service c).floor 1024 256) :
    WorstOptimal contract Admitted (Rendezvous.price c) (run symbol)
      ((Locality.service c).floor 1024 256) := by
  refine ⟨correct.toImplements,admitted,correct.ceiling (Nat.le_of_eq paid),?_⟩
  intro q allowed ok
  apply trial.force hard ok
  intro t tr ran
  obtain ⟨r,w⟩ := floor allowed ok ran
  exact (Locality.service c).bound (trace := tr.ops)
    (Locality.covers c tr.toFootprint (Rendezvous.issue c tr)) r w

set_option maxHeartbeats 22000000

theorem optimalV3 : WorstOptimal contract Admitted (Rendezvous.price v3) (run symbol) 436 :=
  certify v3 (by decide +kernel)

theorem optimalV2 : WorstOptimal contract Admitted (Rendezvous.price v2) (run symbol) 544 :=
  certify v2 (by decide +kernel)

end Accelerando.Raid5.Arm.Function
