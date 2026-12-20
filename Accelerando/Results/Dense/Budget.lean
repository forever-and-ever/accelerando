import Accelerando.Results.Dense.Rail

namespace Accelerando.Dense.Fork
open Joint AArch64.Panel V3.Weave
open Strip (Order)
variable {seq : Order}

private theorem available {r : V3.Unit} {t : Nat} (pos : 0 < V3.Rename.gap r)
    (lt : t < 19) : supply r t ≤ load (footprint .single feeder) r t := by
  let full : Slot V3.Unit := ⟨t,⟨1,[⟨.dispatch,0,10⟩,⟨.loadsIn,0,6⟩,⟨.branchesIn,0,4⟩]⟩⟩
  have mem : full ∈ feeder := List.mem_map.mpr ⟨t,List.mem_range.mpr lt,rfl⟩
  refine Nat.le_trans ?_ (Under.thin (List.singleton_sublist.mpr mem) r t)
  cases r <;> simp [V3.Rename.gap] at pos
  all_goals simp [full,supply,V3.Packets.supply,V3.rate,footprint,load,demand,
    Slot.draws,Workload.phase]

theorem dispatch (h : seq.Perm sweep) :
    Under (Strip.strip.loom (Strip.full seq)).plan feeder := by
  let f := (Strip.strip.loom (Strip.full seq)).plan
  have bill := Strip.strip.pack (V3.Rename.budget Strip.form) (Strip.unique h)
  intro r t
  by_cases present : ∃ d ∈ footprint .single f, d.unit = r ∧ d.tick = t
  · obtain ⟨d,mem,rfl,rfl⟩ := present
    obtain ⟨s,slot,used⟩ := List.mem_flatMap.mp mem
    obtain ⟨v,here,rfl⟩ := List.mem_map.mp slot
    obtain ⟨u,paid,rfl⟩ := List.mem_map.mp used
    have info := V3.Rename.accounts (Strip.form v) u paid
    refine Nat.le_trans (bill _ _) (available info.1 ?_)
    change Strip.ticket seq v + u.tick < 19
    have := (Strip.bounds h here).1
    omega
  change load (footprint .single f) r t ≤ _
  have off : ∀ d ∈ footprint .single f, (if d.unit = r ∧ d.tick = t then d.amount else 0) = 0 :=
    fun d hd => if_neg fun e => present ⟨d,hd,e⟩
  simp only [load,demand,List.map_congr_left off]
  simp [List.map_const']

private def remap (φ : Phase) : AArch64.Panel.Name → AArch64.Panel.Name
  | (k,i) => (k,column φ k i)

/-- No phase-dependent reservation escapes the data budget, even
    when different orders move the same sector at different times. -/
theorem service (h : seq.Perm sweep) (φ : Phase) (p : Nat) :
    Under (seq.map fun (k,i) => (seat φ p (.beat k i)).delay 6) (loads p) := by
  rw [loads,List.map_map]
  let a : Loom AArch64.Panel.Name V3.Unit :=
    ⟨seq,fun (k,i) => (seat φ p (.beat k i)).delay 6⟩
  let b : Loom AArch64.Panel.Name V3.Unit :=
    ⟨sweep,Slot.delay 6 ∘ serviceAt p⟩
  apply Under.indexed (a := a) (b := b) (remap φ) (h.nodup_iff.mpr unique)
  · rintro ⟨k,i⟩ mem
    have lt := (sweep_mem k i).mp (h.mem_iff.mp mem)
    have line := same_line φ k i
    exact (sweep_mem _ _).mpr (show column φ k i < 32 by omega)
  · rintro ⟨k,i⟩ _ ⟨l,j⟩ _ eq
    simp only [remap,Prod.mk.injEq] at eq
    obtain ⟨rfl,eq⟩ := eq
    rw [column_inj φ _ _ _ eq]
  rintro ⟨_,_⟩ _
  rfl

def core : Rail V3.Unit := fun p =>
  feeder.map (Slot.delay (1+beginAt p)) ++ controls p ++ loads p

private theorem issue (h : seq.Perm sweep) (φ : Phase) (p : Nat) :
    Under ((Strip.full seq).map fun v => (seat φ p v).delay 6) (controls p ++ loads p) := by
  have commands (v : Part) (hv : v ∈ parts [] true true) :
      (seat φ p v).delay 6 = (seat (uniformPhase 0) p v).delay 6 := by
    cases v <;> first | rfl | simp [parts] at hv
  have equal := List.map_congr_left commands
  rw [controls,← equal]
  simp only [Strip.full,parts,ite_true,List.map_nil,List.append_nil,List.map_append,
    List.map_map,Function.comp_def]
  intro r t
  have cost := service h φ p r t
  simp only [footprint,List.flatMap_append,load_append] at cost ⊢
  omega

private def front (seq : Order) (p : Nat) (v : Part) : Slot V3.Unit :=
  ⟨1+(beginAt p+Strip.ticket seq v),launch v⟩

private def back (φ : Phase) (p : Nat) (v : Part) :=
  (seat φ p v).delay 6

private theorem panel (h : seq.Perm sweep) (φ : Phase) (p : Nat) (first last : Bool) :
    Under ((parts seq first last).map (front seq p) ++ (parts seq first last).map (back φ p))
      (core p) := by
  have incl := Strip.subset seq first last
  refine (Under.thin ((incl.map _).append (incl.map _))).trans ?_
  rw [core,List.append_assoc]
  apply Under.append _ (issue h φ p)
  have bill := (dispatch h).delay (1+beginAt p)
  rw [Loom.plan,List.map_map] at bill
  simp only [Function.comp_def,Slot.delay,Nat.add_assoc] at bill
  exact bill

private theorem body_only (h : seq.Perm sweep) (φ : Phase) (a n : Nat) :
    Under ((stream φ n seq).frame.plan (body seq φ a)) (core.segment a n) := by
  let atPanel := fun p => parts seq (p == 0) (p+1 == n)
  let f := fun p => (atPanel p).map (front seq (a+p))
  let g := fun p => (atPanel p).map (back φ (a+p))
  have covers : Under ((List.range n).flatMap fun p => f p ++ g p) (core.segment a n) :=
    Under.flat (fun p _ => panel h φ (a+p) _ _)
  have same : (stream φ n seq).frame.plan (body seq φ a) =
      (List.range n).flatMap f ++ (List.range n).flatMap g := by
    simp only [Frame.plan,Frame.dispatch,Stream.frame,stream,body,Strip.placement,
      Mark.shift,retime,Strip.gate,Dense.marks,Slot.delay,List.map_flatMap,List.map_map,
      Function.comp_def,launch_form,← Nat.add_assoc 1 5]
    rfl
  intro r t
  rw [same,← Under.distribute (List.range n) f g r t]
  exact covers r t

theorem honored (h : seq.Perm sweep) (φ : Phase) {n : Nat} (lo : 0 < n) :
    row.Honored (ticket seq φ n) := by
  intro a
  change Under ((combined seq φ n).frame.plan _) (row.segment a n)
  rw [combined,Stream.frame_splice]
  apply (Under.perm (Frame.plan_splice _ _ (arming a) (body seq φ a))).trans
  rw [arming,Frame.shifted]
  refine ((Under.refl _).append (body_only h φ a n)).trans ?_
  let slice := fun p => (header.frame.plan stage).map (Slot.delay (beginAt (a+p)))
  have one : (slice 0).Sublist ((List.range n).flatMap slice) := by
    rw [List.flatMap_def]
    exact List.sublist_flatten_of_mem (List.mem_map_of_mem (List.mem_range.mpr lo))
  refine ((Under.thin one).append (Under.refl (core.segment a n))).trans ?_
  intro r t
  rw [Rail.segment,← Under.distribute (List.range n) slice (fun p => core (a+p))]
  have split : ∀ p, slice p ++ core (a+p) = row (a+p) := by
    intro p
    simp only [slice,core,row,command,List.append_assoc]
  simp only [split,Rail.segment,Nat.le_refl]

end Accelerando.Dense.Fork
