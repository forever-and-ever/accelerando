import Accelerando.Bounds.Program
import Accelerando.Results.Raid5.Transfer

namespace Accelerando.Raid5.Spill
open Store

/- A rival in the operational relaxation. Events batch accesses; they do
   not purport to be ISA instructions. Destroy the private copy of the
   answer, reload it from scratch, omit stores when output already matches. -/

inductive Phase where
  | compute | reload | compare (result : Page) | write (result : Page) | link | done

def scratch (i : Fin 4096) := Cell.scratch i.val
def gather (loc : Fin 4096 → Cell) := (List.finRange 4096).map loc
def recall (xs : List Octet) : Memory := fun i => xs[i]?.getD 0
def page (xs : List Octet) : Page := fun i => recall xs i.val

theorem gather_page (loc : Fin 4096 → Cell) (x : Cell → Octet) :
    page ((gather loc).map x) = fun i => x (loc i) := by
  funext i
  simp [gather,page,recall,i.isLt]

def input := (List.range 16384).map Cell.input

theorem compute (x : Cell → Octet) :
    answer (recall (input.map x)) = answer (fun i => x (.input i)) := by
  have get (k : Nat) (h : k < 16384) : recall (input.map x) k = x (.input k) := by
    simp [input,recall,h]
  funext i
  unfold answer rebuild
  rw [get _ (by omega), get _ (by omega), get _ (by omega), get _ (by omega)]

variable {R T V : Type}

structure Target (R T : Type) where
  width : Nat
  supported : width = 16 ∨ width = 32
  trace : List Op → T
  ops : T → List Op
  projects : ∀ es, ops (trace es) = es
  slots : List (Fin 8)
  small : slots.length ≤ width
  jump : R → List Octet → R

def batch (rd wr : Nat) : Op := {bytes := 4,pipe := .move,reads := rd,writes := wr}

theorem keep (x : Cell → Octet) : overlay x [] = x := rfl

namespace Target
variable (t : Target R T)

def next : R × Phase → Action (R × Phase) Cell Octet Op
  | (r,.compute) => .issue (batch (16384/t.width) (4096/t.width)) input fun xs =>
    (scatter scratch (answer (recall xs)),r,.reload)
  | (r,.reload) => .issue (batch (4096/t.width) 0) (gather scratch) fun xs =>
    ([],r,.compare (page xs))
  | (r,.compare v) => .issue (batch (4096/t.width) 0) (gather .output) fun xs =>
    ([],r,if ∀ i, page xs i = v i then .link else .write v)
  | (r,.write v) => .issue (batch 0 (4096/t.width)) [] fun _ =>
    (scatter .output v,r,.link)
  | (r,.link) => .issue (batch (if t.slots.isEmpty then 0 else 1) 0)
    (t.slots.map .slot) fun xs => ([],t.jump r xs,.done)
  | (_,.done) => .stop

def impl : Interpreter R (R × Phase) Op T where
  machine := {
    choose := fun s a => t.next s = a
    permit := fun _ e ks writes =>
      ks.length ≤ t.width * e.reads ∧ writes.length ≤ t.width * e.writes }
  init r := (r,.compute)
  finish := Prod.fst
  auxiliary _ := 0
  event := id
  project := t.trace

theorem pays : t.impl.Charges t.width t.ops :=
  ⟨fun _ _ _ _ h => h,by intro es; simp [impl,t.projects]⟩

private theorem link (s : Call R Pages) (mask : R → R) (slot : R → BitVec 64)
    (abi : ABI R V) (resume : ∀ r, abi.observe
      (t.jump (mask r) (t.slots.map fun i => (slot r).extractLsb' (8*i.val) 8)) = abi.expect r)
    (x : Cell → Octet)
    (inputs : ∀ i, x (.input i) = s.data.input i)
    (frame : ∀ i, x (.frame i) = s.data.frame i)
    (slots : ∀ i, x (.slot i) = (slot s.regs).extractLsb' (8*i.val) 8)
    (out : ∀ i, x (.output i) = answer s.data.input i) :
    t.impl.machine.Ensures (mask s.regs,.link) x
      (fun u y _ => (abi.function task).post s (t.impl.leave u y)) := by
  refine Machine.Ensures.issue (fun _ => Iff.rfl) ?_ ?_
  · change (t.slots.map Cell.slot).length ≤ t.width * (if t.slots.isEmpty then 0 else 1) ∧ 0 ≤ _
    rw [List.length_map]
    refine ⟨?_,Nat.zero_le _⟩
    split
    · simp_all
    · simpa using t.small
  refine Machine.Ensures.stop (fun _ => Iff.rfl) ⟨?_,Prod.ext (funext inputs)
    (Prod.ext (funext frame) ?_)⟩
  · change abi.observe (t.jump (mask s.regs) ((t.slots.map Cell.slot).map x)) = _
    simpa only [List.map_map,Function.comp_def,slots] using resume s.regs
  · funext i
    simp only [observe,written,Interpreter.leave,overlay,List.foldl_nil,dif_pos i.isLt,out]

theorem correct (mask : R → R) (slot : R → BitVec 64) (abi : ABI R V)
    (resume : ∀ r, abi.observe
      (t.jump (mask r) (t.slots.map fun i => (slot r).extractLsb' (8*i.val) 8)) = abi.expect r) :
    Implements (t.impl.port mask slot).behavior (abi.function task) := by
  have full : 4096 ≤ t.width * (4096/t.width) ∧ 16384 ≤ t.width * (16384/t.width) := by
    rcases t.supported with h|h <;> rw [h] <;> decide
  apply Port.implements
  intro s _
  let r := mask s.regs
  let x := t.impl.load slot s
  let v := answer s.data.input
  let y := overlay x (scatter scratch v)
  change t.impl.machine.Ensures (r,.compute) x
    (fun u z _ => (abi.function task).post s (t.impl.leave u z))
  refine Machine.Ensures.issue (fun _ => Iff.rfl) ?_ ?_
  · simp only [impl,batch,input,scatter,List.length_map,List.length_range,List.length_finRange]
    exact ⟨full.2,full.1⟩
  simp only [compute]
  change t.impl.machine.Ensures (r,.reload) y _
  refine Machine.Ensures.issue (fun _ => Iff.rfl) ?_ ?_
  · simp only [impl,batch,gather,List.length_map,List.length_finRange]
    exact ⟨full.1,Nat.zero_le _⟩
  have reload : page ((gather scratch).map y) = v := by
    rw [gather_page]
    exact funext (scatter_hit (fun i j h => Fin.ext (Cell.scratch.inj h)) x v)
  simp only [reload,keep]
  refine Machine.Ensures.issue (fun _ => Iff.rfl) ?_ ?_
  · simp only [impl,batch,gather,List.length_map,List.length_finRange]
    exact ⟨full.1,Nat.zero_le _⟩
  simp only [gather_page,keep]
  have fresh (k : Cell) (h : ∀ i, scratch i ≠ k) : y k = x k := scatter_miss x v h
  by_cases same : ∀ i, y (.output i) = v i
  · rw [if_pos same]
    exact t.link s mask slot abi resume y
      (fun _ => fresh _ (by simp [scratch]))
      (fun _ => fresh _ (by simp [scratch]))
      (fun _ => fresh _ (by simp [scratch])) same
  rw [if_neg same]
  refine Machine.Ensures.issue (fun _ => Iff.rfl) ?_ ?_
  · simp only [impl,batch,scatter,List.length_map,List.length_finRange]
    exact ⟨Nat.zero_le _,full.1⟩
  simp only
  refine t.link s mask slot abi resume (overlay y (scatter Cell.output v)) ?_ ?_ ?_ ?_
  all_goals first
    | intro i; rw [scatter_miss y v (by simp),fresh _ (by simp [scratch])]; rfl
    | skip
  · exact scatter_hit (loc := Cell.output) (fun _ _ => Cell.output.inj) y v

end Target

namespace Arm
open AArch64 AAPCS64 Raid5.Arm.Function Neoverse

def plan : Target Registers Schedule where
  width := 16
  supported := .inl rfl
  trace es := {ops := es,loads := [],stores := [],narrow := 0}
  ops := fun t => t.ops
  projects _ := rfl
  slots := []
  small := by decide
  jump r _ := resume r

def rival := (interpret plan.impl).behavior

theorem valid : Implements rival contract :=
  (plan.correct id (fun _ => 0) abi (fun _ => rfl)).weaken
    (fun _ ok => ok.1) (fun _ _ _ out => out)

theorem charged : ∃ tr, rival.Run contract tr ∧ 436 ≤ Rendezvous.price v3 tr :=
  Raid5.Arm.Function.optimalV3.floor _ (transfer plan.impl plan.pays) valid

end Arm

namespace Zen
open X86.SysV Raid5.Zen.Function Zen2

def assemble (xs : List Octet) : Word :=
  let b := recall xs
  b 7 ++ (b 6 ++ (b 5 ++ (b 4 ++ (b 3 ++ (b 2 ++ (b 1 ++ b 0))))))

def plan : Target Registers (List Op) where
  width := 32
  supported := .inr rfl
  trace := id
  ops := id
  projects _ := rfl
  slots := List.finRange 8
  small := by decide
  jump r xs := resume {r with slot := assemble xs}

private theorem address (w : Word) :
    assemble (plan.slots.map fun i => w.extractLsb' (8*i.val) 8) = w := by
  change w.extractLsb' 56 8 ++ (w.extractLsb' 48 8 ++ (w.extractLsb' 40 8 ++
    (w.extractLsb' 32 8 ++ (w.extractLsb' 24 8 ++ (w.extractLsb' 16 8 ++
      (w.extractLsb' 8 8 ++ w.extractLsb' 0 8)))))) = w
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

def rival := (interpret plan.impl).behavior

theorem valid : Implements rival contract := by
  refine (plan.correct (fun r => {r with slot := 0}) Registers.slot abi ?_).weaken
    (fun _ ok => ok.1) (fun _ _ _ out => out)
  intro r
  have high (i : Fin 4) : 12 + i.val ≠ 4 := by omega
  have read := address r.slot
  simp only [plan] at read
  simp [plan,read,abi,view,resume,sp,high]

theorem charged : ∃ tr, rival.Run contract tr ∧ 257 ≤ HotV4.price tr :=
  Raid5.Zen.Function.optimalV4.floor _ (transfer plan.impl plan.pays) valid

end Zen
end Accelerando.Raid5.Spill
