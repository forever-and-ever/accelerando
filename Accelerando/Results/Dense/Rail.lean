import Accelerando.Results.Dense.Socket

namespace Accelerando.Dense.Fork
open Joint AArch64.Panel V3.Weave

/-- Spend the full front-end width for nineteen ticks, even on a
    sparsely occupied dispatch strip. -/
def feeder : Plan V3.Unit :=
  (List.range 19).map fun t =>
    ⟨t,⟨1,[⟨.dispatch,0,10⟩,⟨.loadsIn,0,6⟩,⟨.branchesIn,0,4⟩]⟩⟩

def controls (p : Nat) : Plan V3.Unit :=
  (parts [] true true).map fun v => (seat (uniformPhase 0) p v).delay 6

def command : Rail V3.Unit := fun p =>
  (header.frame.plan stage).map (Slot.delay (beginAt p)) ++
  feeder.map (Slot.delay (1+beginAt p)) ++ controls p

def serviceAt (p : Nat) : AArch64.Panel.Name → Slot V3.Unit
  | (k,i) => serviceSlot k (32*p+i)

def loads : Rail V3.Unit := fun p => (sweep.map (serviceAt p)).map (Slot.delay 6)
def row : Rail V3.Unit := fun p => command p ++ loads p

private theorem repeated (p : Nat) (v : AArch64.Panel.Name) :
    serviceAt (p+3) v = (serviceAt p v).delay 64 := by
  obtain ⟨k,i⟩ := v
  have h8 : (32*(p+3)+i)%8 = (32*p+i)%8 := by omega
  have h6 : (32*(p+3)+i)%6 = (32*p+i)%6 := by omega
  have h2 : (32*(p+3)+i)%2 = (32*p+i)%2 := by omega
  cases k <;> simp [serviceAt,serviceSlot,service,time,Slot.delay,h8,h6,h2] <;> omega

theorem cyclic : row.Cyclic 3 64 := by
  intro p
  have step : beginAt (p+3) = 64+beginAt p := by unfold beginAt; omega
  have back : serviceAt (p+3) = Slot.delay 64 ∘ serviceAt p := funext (repeated p)
  have slide (k : Nat) : (Slot.delay k : Slot V3.Unit → _) =
      fun s => {s with start := k+s.start} := rfl
  simp [row,command,loads,controls,parts,seat,step,back,Function.comp_def,slide,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem commands :
    Fits (portion true) (footprint (.periodic 64) (command.segment 0 3)) := by
  decide +kernel

theorem unique : sweep.Nodup := by decide +kernel

private def tiles : Loom (Nat × AArch64.Panel.Name) V3.Unit :=
  ⟨[0,1,2].flatMap fun p => sweep.map (p,·), fun (p,v) => serviceAt p v⟩

private theorem base : Under tiles.plan (fabric.copies 4 (· * 16)).plan := by
  let label : Nat × AArch64.Panel.Name → Nat × AArch64.Panel.Name := fun (p,k,i) => ((32*p+i)/24,k,(32*p+i)%24)
  have mem (p k i) : (p,k,i) ∈ tiles.keys ↔ p < 3 ∧ i < 32 := by
    simp [tiles,sweep_mem]; omega
  apply Under.indexed label
  · have nodup : [0,1,2].Nodup := by decide
    rw [List.Nodup,tiles,List.pairwise_flatMap]
    refine ⟨fun p _ => List.pairwise_map.mpr (unique.imp ?_),nodup.imp ?_⟩
    · intro x y ne eq; exact ne (congrArg Prod.snd eq)
    intro _ _ ne x hx y hy eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst eq)
  · rintro ⟨p,k,i⟩ h
    obtain ⟨hp,hi⟩ := (mem p k i).mp h
    exact Loom.key_repeat.mpr ⟨show (32*p+i)/24 < 4 by omega,
      fabric_mem _ (Nat.mod_lt _ (by decide))⟩
  · rintro ⟨p,k,i⟩ h ⟨q,l,j⟩ g eq
    obtain ⟨_,hi⟩ := (mem p k i).mp h
    obtain ⟨_,hj⟩ := (mem q l j).mp g
    simp only [label,Prod.mk.injEq] at eq ⊢
    exact ⟨by omega,eq.2.1,by omega⟩
  rintro ⟨p,k,i⟩ _
  exact tiled k (32*p+i)

private theorem fabric_paid :
    Fits (portion false) (footprint (.periodic 64) (loads.segment 0 3)) := by
  have whole := Loom.fill (by decide : 0 < 16) 4 (fun _ _ => rfl) fabric_ok
  have capacity := Frame.rotate_plan (fun _ _ => rfl) (by decide) 6 whole
  have same : loads.segment 0 3 = tiles.plan.map (Slot.delay 6) := by
    change loads 0 ++ (loads 1 ++ (loads 2 ++ [])) = _
    simp [loads,tiles,Loom.plan,Function.comp_def]
  rw [same]
  exact fun r t => Nat.le_trans ((base.delay 6).fold _ r t) (capacity r t)

theorem guaranteed : row.Valid supply 3 64 := by
  refine ⟨by decide,cyclic,fun _ _ => rfl,?_⟩
  have both : Under (row.segment 0 3) (command.segment 0 3 ++ loads.segment 0 3) := by
    intro r t
    exact Nat.le_of_eq (Under.distribute (List.range 3) (fun p => command (0+p))
      (fun p => loads (0+p)) r t)
  intro r t
  refine Nat.le_trans (both.fold (.periodic 64) r t) ?_
  rw [footprint,List.flatMap_append,load_append]
  exact Nat.le_trans (Nat.add_le_add (commands r t) (fabric_paid r t)) (room r t)

end Accelerando.Dense.Fork
