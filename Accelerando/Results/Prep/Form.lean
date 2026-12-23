import Accelerando.Results.Prep.Function
import Accelerando.Results.Prep.Heat

namespace Accelerando.Prep.Form
open Joint AArch64.Shove V3.Conveyor V3.Kiln
open AArch64.Stencil (Reg)
open Pipeline (bare fuel)

/-- Executed code as the kiln bills it. Only a lone vector store is unpaired. -/
def stamp (code : List Insn) : List (Stamped Reg) :=
  code.flatMap fun i => i.ops.map (⟨·,!i matches .str ..,0⟩)

theorem erase (code : List Insn) : (stamp code).map Stamped.op = price code := by
  simp [stamp,price,List.map_flatMap,Function.comp_def]

deriving instance DecidableEq for Stamped

theorem intact : stamp (kernel 2 0).trace = bare := by decide +kernel

/-- The linked bytes run the paired stream on every legal call. -/
theorem witness (t : Tract) :
    Uniform ((decoder t.rights).routine stamp (kernel 2 0).image prep64) (contract t) bare :=
  linked ▸ intact ▸ correct (by decide : 0 < 256) t stamp

/-- Pair stores the mask splits. -/
def severed (mask : Nat) := (List.range 8).countP mask.testBit

/-- A count over the executed instructions gains δ on every lap for each
    severed pair. -/
theorem sever {g : Insn → Nat} {δ : Nat}
    (cut : ∀ off, g (.str 2 0 off) + g (.str 3 0 (off+1)) = g (.stp 2 3 0 off) + δ)
    (jump : ∀ a b, g (.bne a) = g (.bne b)) (mask : Nat) :
    demand g (kernel 2 mask).trace = demand g (kernel 2 0).trace + 32*(severed mask*δ) := by
  have store (b : Bool) (off : Nat) :
      demand g (pair b off) = g (.stp 2 3 0 off) + (if b then 1 else 0)*δ := by
    cases b
    · simp [pair,demand]
    · simpa [pair,demand] using cut off
  have body : demand g (kernel 2 mask).body = demand g (kernel 2 0).body + severed mask*δ := by
    simp only [kernel,severed,List.range_succ,List.range_zero,List.nil_append,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,row,quad,demand_append,store,
      List.countP_append,List.countP_cons,List.countP_nil,Nat.zero_testBit,Nat.add_mul,
      Nat.reduceMul,Nat.reduceAdd,Bool.false_eq_true,if_false,Nat.zero_mul,Nat.add_zero,
      Nat.zero_add]
    omega
  have laps (k : Kernel) : demand g k.trace = demand g k.front +
      k.trips*(demand g k.body + demand g [Kernel.test,k.jump]) + demand g [.ret] := by
    rw [Kernel.trace,demand_append,demand_append,demand_repeat,Kernel.lap,demand_append]
  have tail : demand g [Kernel.test,(kernel 2 mask).jump] =
      demand g [Kernel.test,(kernel 2 0).jump] :=
    congrArg (fun j => g Kernel.test + (j + 0)) (jump _ _)
  rw [laps,laps,body,tail]
  show demand g [.movz 7 (64/2)] + 64/2*(_ + _ + _) + _ =
    demand g [.movz 7 (64/2)] + 64/2*(_ + _) + _ + _
  omega

theorem bloat (mask : Nat) : (kernel 2 mask).trace.length = 1058 + 32*severed mask := by
  have whole : (kernel 2 0).trace.length = 1058 := by decide +kernel
  have count (code : List Insn) : demand (fun _ => 1) code = code.length := by
    simp [demand,List.map_const']
  have h := sever (g := fun _ => 1) (δ := 1) (fun _ => rfl) (fun _ _ => rfl) mask
  rw [count,count,whole] at h
  omega

/-- The same law for a count over stamped operations. -/
private theorem levy (f : Stamped Reg → Nat) {δ : Nat}
    (cut : demand f (stamp [.str 2 0 0,.str 3 0 1]) = demand f (stamp [.stp 2 3 0 0]) + δ)
    (mask : Nat) :
    demand f (stamp (kernel 2 mask).trace) = demand f bare + 32*(severed mask*δ) := by
  rw [← intact,stamp,stamp,demand_bind,demand_bind]
  exact sever (fun _ => by simpa [demand,stamp,Insn.ops] using cut) (fun _ _ => rfl) mask

/-- Severing a pair adds 64 lone stores and no read, payload or write. -/
theorem census (mask : Nat) :
    demand V3.Kiln.read (stamp (kernel 2 mask).trace) = 256 ∧
    demand made (stamp (kernel 2 mask).trace) = 512 ∧
    demand Stamped.writes (stamp (kernel 2 mask).trace) = 512 ∧
    demand Stamped.single (stamp (kernel 2 mask).trace) = 64*severed mask := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [levy _ (δ := 0) rfl,Pipeline.loadCount]; rfl
  · rw [levy _ (δ := 0) rfl,Pipeline.minted]; rfl
  · rw [levy _ (δ := 0) rfl,Pipeline.writtenCount]; rfl
  · rw [levy _ (δ := 2) rfl,Pipeline.bundled]; omega

theorem receipt (p : Price) (mask : Nat) :
    (bill p (stamp (kernel 2 mask).trace)).sum = 256*p.burn + 64*severed mask*p.single := by
  obtain ⟨reads,mints,writes,lone⟩ := census mask
  rw [V3.Kiln.balance,reads,mints,writes,lone]
  unfold Price.burn Tariff.peak Tariff.unit
  omega

theorem nominalReceipt (mask : Nat) :
    (bill nominal (stamp (kernel 2 mask).trace)).sum = 2304 + 64*severed mask := by
  rw [receipt]
  show 256*9 + 64*severed mask*1 = _
  omega

/-- At the nominal refill every severed pair holds each call back eight ticks. -/
theorem drag {X : Type} {mask d : Nat} {xs : List X} {jobs : X → List (Job Port)}
    {plan : X → Plan Port} (run : Batch supply jobs plan xs d)
    (paid : Metered fuel (fun _ => bill nominal (stamp (kernel 2 mask).trace)) plan xs) :
    xs.length*(288 + 8*severed mask) ≤ d+1 := by
  have h := Offer.bound
    ⟨X,xs,jobs,plan,_,rfl,run,paid,fun _ _ => Nat.le_of_eq (nominalReceipt mask).symm⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 8 by decide)
  rw [Nat.mul_assoc,Nat.succ_mul d,show (288 + 8*severed mask)*8 = 2304 + 64*severed mask by omega]
  exact h

/-- Two severed pairs in a batch already finish after the paired stream. -/
theorem outrun {mask n : Nat} (cut : 2 ≤ n*severed mask) :
    ∃ d, Pipeline.die.FiredRun supply (bill nominal bare) fuel n d ∧
      ∀ {X : Type} {xs : List X} {jobs : X → List (Job Port)} {plan : X → Plan Port} {e : Nat},
        xs.length = n → Batch supply jobs plan xs e →
        Metered fuel (fun _ => bill nominal (stamp (kernel 2 mask).trace)) plan xs → d < e := by
  obtain ⟨d,ran,fast⟩ := Pipeline.nominalRate.attain n
  refine ⟨d,ran,fun count run paid => ?_⟩
  have slow := drag run paid
  rw [count,Nat.mul_add,Nat.mul_left_comm] at slow
  omega

end Accelerando.Prep.Form
