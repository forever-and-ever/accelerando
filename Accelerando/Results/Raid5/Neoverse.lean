import Accelerando.Bounds.Adaptive
import Accelerando.Models.Neoverse
import Accelerando.Results.Raid5.Arm
import Accelerando.Results.Raid5.Traffic

namespace Accelerando.Raid5.Arm.Wide
open AArch64 Neoverse

private def le (n : Nat) :=
  [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216]

/-- Eight 32-byte groups with increasing immediates. -/
def image : List Nat := ([
  0xd2800205] ++ (List.range 8).flatMap (fun k =>
    let off := k * 65536
    [0xad400420 + off, 0xad400c42 + off, 0xad401464 + off, 0xad401c86 + off,
     0x6e221c00, 0x6e231c21, 0x6e241c00, 0x6e251c21, 0x6e261c00, 0x6e271c21,
     0xad000400 + off]) ++
  [0x91040000, 0x91040021, 0x91040042, 0x91040063, 0x91040084, 0xf10004a5,
   0x54fff441]).flatMap le

def body := unroll 8 16

set_option maxRecDepth 100000
set_option maxHeartbeats 9000000

theorem decoded : program image = some body := by decide +kernel

theorem correct (x : Raid5.Memory) (s : State) (start : entry s) :
    ∃ t, Executes image x s t body.path ∧ ∀ i < 4096, t.out i = rebuild x i :=
  correctUnroll (u := 8) (count := 16) decoded rfl (by decide) x s start

def Realizes (code : List Nat) (tr : Trace) : Prop :=
  ∃ path, lower path = some tr ∧
    ∀ x s, entry s → ∃ t, Executes code x s t path ∧
      (∀ i < 4096, t.out i = rebuild x i) ∧
      ∀ u path', Executes code x s u path' → path = path' ∧ t = u

def trace : Trace := ⟨body.path.map service16, List.range 256⟩

theorem checked : scan zero body.path = some (List.range 256) := by decide +kernel

theorem realizes : Realizes image trace := by
  refine ⟨body.path, ?_, ?_⟩
  · simp [lower, checked, trace]
  intro x s start
  obtain ⟨t, ran, output⟩ := correct x s start
  exact ⟨t, ran, output, fun _ _ other => ran.unique other⟩

def Eligible (tr : Trace) := Traffic 16 Op.reads Op.writes tr.ops

theorem admitted : Eligible trace := traffic_iff.mpr (by decide +kernel)

theorem floor (c : Core) {t : Trace} (h : Eligible t) :
    (traffic c).floor 1024 256 ≤ price c t := by
  obtain ⟨a, b⟩ := traffic_iff.mp h
  exact Neoverse.trafficFloor c (by omega) (by omega)

/-- For any correct adaptive program, both traffic obligations hold on
    one run. The write-accounting premise concerns only the zero stripe. -/
theorem hardTraffic {S : Type} (step : S → Adaptive.Action S Nat Octet Page Op 16)
    {s : S} (solves : Adaptive.Solves (fun m : Raid5.Memory => m) answer Op.reads step s)
    (framed : ∀ ids ops, Adaptive.Exec (fun m : Raid5.Memory => m) Op.reads step
      (fun _ => 0) s ids ops (answer (fun _ => 0)) →
      Written (fun _ => 255) (answer (fun _ => 0)) 16 Op.writes ops) :
    ∃ ids ops, Adaptive.Exec (fun m : Raid5.Memory => m) Op.reads step (fun _ => 0)
        s ids ops (answer (fun _ => 0)) ∧
      Traffic 16 Op.reads Op.writes ops := by
  obtain ⟨ids, ops, ran⟩ := solves (fun _ => 0)
  exact ⟨ids, ops, ran, ran.accounted solves, framed _ _ ran⟩

theorem hardRun {S : Type} (step : S → Adaptive.Action S Nat Octet Page Op 16)
    {s : S} (solves : Adaptive.Solves (fun m : Raid5.Memory => m) answer Op.reads step s)
    (framed : ∀ ids ops, Adaptive.Exec (fun m : Raid5.Memory => m) Op.reads step
      (fun _ => 0) s ids ops (answer (fun _ => 0)) →
      Written (fun _ => 255) (answer (fun _ => 0)) 16 Op.writes ops) :
    ∃ ids ops, Adaptive.Exec (fun m : Raid5.Memory => m) Op.reads step (fun _ => 0)
        s ids ops (answer (fun _ => 0)) ∧
      ∀ stores c, (traffic c).floor 1024 256 ≤ price c ⟨ops, stores⟩ := by
  obtain ⟨ids, ops, ran, paid⟩ := hardTraffic step solves framed
  exact ⟨ids, ops, ran, fun stores c => floor c (t := ⟨ops, stores⟩) paid⟩

theorem certify (c : Core) (attained : price c trace = (traffic c).floor 1024 256) :
    Optimal Realizes Eligible (price c) image ((traffic c).floor 1024 256) :=
  ⟨⟨trace, realizes, admitted, attained⟩, fun _ h => floor c h⟩

theorem costV3 : price v3 trace = 427 := by decide +kernel
theorem costV2 : price v2 trace = 534 := by decide +kernel

theorem optimalV3 : Optimal Realizes Eligible (price v3) image 427 := certify v3 costV3
theorem optimalV2 : Optimal Realizes Eligible (price v2) image 534 := certify v2 costV2

end Accelerando.Raid5.Arm.Wide
