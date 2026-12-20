import Accelerando.Results.Dense.Strip

namespace Accelerando.Dense.Strip
open AArch64.Panel V3.Weave Joint

variable {seq : Order} {φ : Phase} {n : Nat}

def placement (seq : Order) (φ : Phase) (a : Nat) :=
  retime 5 (gate seq a) (marks φ a)

private theorem early (h : seq.Perm sweep) (φ : Phase) (a p : Nat) {v : Part}
    (mem : v ∈ full seq) :
    beginAt (a+p) + ticket seq v ≤ 5 + (seat φ (a+p) v).start := by
  obtain ⟨limit,load⟩ := bounds h mem
  cases v with
  | enter =>
    have first : ticket seq .enter = 0 := by
      simp [ticket,full,parts,Ribbon.tick,Ribbon.rank]
    simp [first,seat,door]
  | beat k i =>
    simp only [seat,serviceSlot]
    unfold beginAt
    cases k with
    | left | right =>
      specialize load (Nat.le_refl _)
      simp only [time]; (try split) <;> omega
    | _ => simp only [time]; omega
  | _ => simp only [seat,door]; omega

theorem safe (h : seq.Perm sweep) (φ : Phase) (n a : Nat) :
    (stream φ n seq).frame.Sound (placement seq φ a) := by
  apply Frame.Sound.reorder (sound φ n a) (perm h φ n) (sorted h φ n a)
  rintro ⟨p,v⟩ mem
  have yes := (perm h φ n).mem_iff.mp mem
  rw [occurrence] at yes
  have here := (subset seq _ _).subset ((local_perm h _ _).mem_iff.mpr
    ((parts_mem ..).mpr yes.2))
  exact early h φ a p here

/-- No newly permuted instruction has to wait an unbounded number
    of periods. This holds even for an adversarial order. -/
theorem lifetime (h : seq.Perm sweep) (φ : Phase) (n a : Nat) :
    (stream φ n seq).frame.Resides (placement seq φ a) 58 := by
  rintro ⟨p,v⟩ mem
  have yes := (perm h φ n).mem_iff.mp mem
  rw [occurrence] at yes
  simp only [placement,retime,Slot.delay,Slot.finish,gate,marks]
  cases v with
  | beat k i =>
    have small : i < 32 := yes.2
    have line := same_line φ k i
    simp only [seat,beginAt,serviceSlot,service_duration]
    cases k <;> simp only [time,duration] <;> (try split) <;> omega
  | _ => simp [seat,door,control,V3.route] <;> omega

private theorem owned (a : Nat) (φ : Phase) (i : Id) :
    ∀ d ∈ (marks φ a i).issue.route.uses, ¬ V3.Rename.gap d.unit > 0 := by
  obtain ⟨p,v⟩ := i
  cases v with
  | beat k i =>
    have clean (k : Kind) (z : Nat) : ∀ d ∈ (service k z).uses, ¬ V3.Rename.gap d.unit > 0 := by
      cases k <;> by_cases h : z%2 = 0 <;> simp [service,V3.route,V3.Rename.gap,h]
    exact clean _ _
  | _ => simp [marks,seat,control,V3.route,V3.Rename.gap]

theorem periodic (h : seq.Perm sweep) (φ : Phase) {n : Nat} (pos : 0 < n) :
    Repeats supply ((model Id).lower (stream φ n seq)) (64*n)
      (((origins n).map (placement seq φ)).map (stream φ n seq).frame.plan) := by
  apply Frame.train (g := (stream φ n seq).frame) (by omega) (fun _ _ => rfl)
    (by simp [origins])
  · intro m hm
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
    exact safe h φ n a
  rw [List.map_map,← List.flatMap_def]
  apply Frame.transplant (g := (stream φ n).frame) (place := marks φ) (lag := 5)
    (gate := gate seq) (fun r => V3.Rename.gap r > 0) (perm h φ n)
    (fun _ _ => rfl) (by omega)
  · exact fun i _ d hd => (V3.Rename.accounts _ d hd).1
  · exact fun a _ i _ => owned a φ i
  · have prior := pooled φ pos
    rw [train,List.map_map,← List.flatMap_def] at prior
    exact prior
  exact ready h φ n

end Accelerando.Dense.Strip
