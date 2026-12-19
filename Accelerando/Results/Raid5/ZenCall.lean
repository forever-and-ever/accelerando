import Accelerando.ISA.X86.Calling
import Accelerando.ISA.Symbol
import Accelerando.Models.Return
import Accelerando.Results.Raid5.Call
import Accelerando.Results.Raid5.Zen2

namespace Accelerando.Raid5.Zen.Function
open X86 SysV Zen2

abbrev Entry := Call Registers Pages

def bases (r : Registers) : Bases := fun i => r.gpr (#[7,6,2,1,8][i.val])

def placed (s : Entry) :=
  Placed (bases s.regs) ∧ ∀ i,
    let b := (bases s.regs i).toNat
    b + 4096 + 128 ≤ (sp s.regs).toNat ∨ (sp s.regs).toNat + 8 ≤ b

def contract := (abi.function task).restrict placed

private def initial (s : Entry) : State :=
  ⟨(s.regs.gpr 0).toNat,0,s.data.out,s.regs.ymm,s.regs.zero⟩

private def merge (s : Entry) (t : State) : Entry :=
  let gpr := fun i => if i = 0 then BitVec.ofNat 64 t.ax
    else if i = 7 then s.regs.gpr i + BitVec.ofNat 64 t.di else s.regs.gpr i
  ⟨{s.regs with gpr, ymm := t.ymm, zero := t.zero}, {s.data with out := t.out}⟩

def region (code : List Nat) :=
  ISA.decode (fun s : Entry => Executes code s.data.input (initial s)) merge
    (fun path => some (path.map service))

def run (code : ISA.Symbol) :=
  (region code.region).seq (ABI.tail code.suffix cleanup resume) withReturn

def symbol : ISA.Symbol := ⟨image,cleanup⟩
def trace := withReturn Raid5.trace ()

private theorem body : Uniform (region image) (abi.body task) Raid5.trace := by
  apply ISA.lift (path := execution)
  · rfl
  · intro s ok
    obtain ⟨t,ran,out⟩ := Raid5.correct s.data.input (initial s) rfl
    refine ⟨t,ran,?_,?_,Prod.ext rfl (Prod.ext rfl (funext fun i => out i.val i.isLt))⟩
    · exact ok.1
    have ne (i : Fin 4) : 12 + i.val ≠ 7 := by omega
    simp [abi, view, merge, sp, ne]
  · exact fun h g => Executes.unique h g

theorem correct : Uniform (run symbol) contract trace :=
  (ABI.lift body epilogue withReturn).restrict placed

theorem replacement {T : Type} {p : Behavior Entry T} (ok : Implements p contract) :
    Agree contract.pre (fun s => (abi.observe s.regs, observe s.data)) (run symbol) p :=
  correct.toImplements.agree ok (abi.observes task visible)

def continuation (branch : Bool) : Word := if branch then 0x400080 else 0x400000

def returnBasis : Basis (fun b : Bool => fun _ : Unit => b) continuation false where
  keys := [()]
  distinct := by simp
  essential := by
    intro k _
    exact ⟨true,fun i ne => absurd (Subsingleton.elim i k) ne,by decide +kernel⟩
  sufficient := by
    intro y eq
    exact congrArg continuation (eq () (by simp))

/-- Two ordinary call sites. No register or other stack data changes
    when we switch continuation. No requirement to use a RET instruction. -/
def trial : Experiment contract (Prod.map answer continuation) where
  start input :=
    let regs : Registers := {
      gpr := fun i => if i = 4 then 0x40008 else BitVec.ofNat 64 ((i+1)*4096)
      ymm := fun _ _ => 0
      slot := continuation input.2
      pc := 0x80000
      zero := false
      df := false
      x87 := true
      cw := 0x037f
      mxcsrControl := 0x7e }
    ⟨regs, filled input.1⟩
  legal _ := by
    refine ⟨⟨?_,trivial⟩,?_⟩
    · simp only [abi, sp]
      decide +kernel
    · simp only [placed, Placed, bases, sp]
      decide +kernel
  extract t := (written t.data, t.regs.pc)
  result input t post := by
    refine Prod.ext (Prod.mk.inj (Prod.mk.inj post.2).2).2 ?_
    have pc := congrArg View.pc post.1
    exact pc

def demandBasis := (inputBasis hard).pair returnBasis
def reads (tr : List Op) := 32 * demand Op.reads tr

def Admitted := trial.Replay (Basis.joint (fun x : Raid5.Memory => x)
  (fun b : Bool => fun _ : Unit => b)) (hard,false) reads

theorem observations : demandBasis.keys.length = 16385 := by
  rw [demandBasis,Basis.pair_length]
  simp [inputBasis, returnBasis]

theorem enough {p : Behavior Entry (List Op)} (ok : Implements p contract) :
    Admitted p ↔ ∀ t tr, p.returns (trial.start (hard,false)) t tr →
      16385 ≤ 32 * demand Op.reads tr := by
  have law := trial.replay_iff demandBasis (b := reads) ok
  rw [observations] at law
  exact law

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

theorem admitted : Admitted (run symbol) := by
  apply (enough correct.toImplements).mpr
  intro t tr ran
  rw [correct.only (trial.legal _) ran]
  decide +kernel

theorem certify {price : List Op → Nat} (law : Capacity Op.reads price 2)
    (hit : price trace = 257) : WorstOptimal contract Admitted price (run symbol) 257 := by
  refine ⟨correct.toImplements,admitted,correct.ceiling (Nat.le_of_eq hit),?_⟩
  intro q allowed ok
  apply trial.force (hard,false) ok
  intro t tr ran
  exact law.floor (by decide : 0 < 32 * 2) ((enough ok).mp allowed t tr ran)

theorem optimalV4 : WorstOptimal contract Admitted HotV4.price (run symbol) 257 :=
  certify HotV4.readLaw (by decide +kernel)

end Accelerando.Raid5.Zen.Function
