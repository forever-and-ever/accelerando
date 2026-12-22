import Accelerando.Results.Utf8.Mosaic.Release
import Accelerando.Results.Utf8.Mosaic.Island
import Accelerando.Results.Utf8.Brake.Contrast

namespace Accelerando.Utf8.Mosaic.Transit
open Joint X86.SysV
open Fresh (uniform ready)
open Brake.Squash
open Brake.Fence (Once Timed)

def place (bytes : Nat) (data : Fresh.Data) : Slice.Entry :=
  ⟨⟨fun r => if r = 7 then 65536 else if r = 6 then BitVec.ofNat 64 bytes
     else if r = 4 then 32776 else 0,fun _ _ => 0,4096,8192,false,false,true,0,0⟩,data⟩

def warm : Hot.Caller := fun _ => place 16384 (fun _ => 0)

theorem ascii : Slope (Hot.Witness auto warm) (Hot.Rival warm) 513 2 38 0 := by
  apply optimum (m:=31)
  intro i
  refine ⟨?_,⟨?_,fun _ _ => ?_⟩,?_⟩
  · change abi.ready (warm i).regs ∧ Slice.legal (warm i)
    unfold abi Slice.legal Slice.separate
    dsimp only [warm]
    decide +kernel
  · change Slice.size (place 16384 (fun _ => 0)) = 16384
    decide +kernel
  · exact (by decide : (0 : Byte).toNat < 128)
  change Slice.base (place 16384 (fun _ => 0))%32 = 0
  decide +kernel

def file := place 33554432 (fun j => Example.page (j-65536))
def data : Fresh.Stream := fun _ => file.data
abbrev width := 524288
abbrev addr := uniform 1024
abbrev lengths := uniform width

theorem host : Fresh.Layout 1024 width file := by
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  change abi.ready file.regs ∧ Slice.legal file
  unfold abi Slice.legal Slice.separate
  dsimp only
  decide +kernel

private theorem pages (k : Nat) : answer 65536 (2*k) file.data = 1 := by
  apply if_pos
  have eq : (fun j => file.data (65536+j)) = Example.page := by
    funext j
    simp only [file,place,Nat.add_sub_cancel_left]
  rw [eq]
  exact Example.pageValid k

theorem valid : answer (1024*64) (width*64) file.data = 1 :=
  pages 16777216

def bank : Pool := ⟨10,100,by decide,by decide⟩
def close : Sluice := ⟨100,by decide,[bank,Candidate.lane],by
  intro b h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> decide⟩

theorem same : close.Rate Candidate.price ∧ Candidate.service.Rate Candidate.price := by
  refine ⟨⟨?_,bank,List.mem_cons_self,by decide⟩,Candidate.rate⟩
  intro b h
  change b ∈ [bank,Candidate.lane] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> decide

def ours := Served .h12 (Pacer.eager Pitch.h12.gear close) addr lengths
def challenge := Dual.Challenge close ready addr lengths data

theorem saturates : Slope ours challenge 5242880 1 230 0 :=
  Brake.Squash.saturation .h12 mismatch.unsat same.1 (by decide) (by decide)
    (q:=width) (b:=addr) (by decide) (fun _ => ⟨file,host⟩) data (fun _ => valid)

theorem finite (n : Nat) (pos : 0 < n) :
    ∃ t, ours n t ∧ ∀ d, challenge n d → 10000*t ≤ 10001*d := by
  obtain ⟨t,ran,paid⟩ := saturates.attain n
  refine ⟨t,ran,fun d r => ?_⟩
  have := saturates.lower r
  omega

/-- At the same price but longer transit, the short lead loses to
    an actual schedule even after giving it every legal issue time. -/
theorem loses :
    ∃ t u tr, stream.returns file u tr ∧ Once .h28 1024 width file.data t ∧
      Nonempty (Timed (predicted .h28 1024 width) 1024 width 150 320 t) ∧
      (∃ d, Nonempty (Timed tr 1024 width 150 320 d)) ∧
      (∀ d, Timed tr 1024 width 150 320 d → 11*t < 10*d) ∧
      (∀ d, Timed tr 1024 width 224 320 d → 21*t < 20*d) := by
  obtain ⟨t,d,run,_,paid,⟨slow⟩,beats⟩ :=
    Brake.Fence.reversal mismatch.unsat host (by decide) valid
  obtain ⟨u,tr,actual⟩ := ((Brake.correct .h12).total file host.1).2
  have shape := Brake.Fence.actual .h12 mismatch.unsat host (by decide) valid actual
  have atEntry : stream.returns file u tr := by
    obtain ⟨v,path,h,out,replayed⟩ := actual
    exact ⟨v,path,(brakeSame (laneOfUnsat mismatch.unsat) host.1).mpr h,out,replayed⟩
  exact ⟨t,u,tr,atEntry,run,paid,⟨d,by rw [shape];exact ⟨slow⟩⟩,beats u tr actual⟩

end Accelerando.Utf8.Mosaic.Transit
