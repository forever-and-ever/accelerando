import Accelerando.Results.Utf8.Brake.Charge
import Accelerando.Results.Utf8.Dual.Interlock

namespace Accelerando.Utf8.Brake
open Joint Zen2.Weir
open Dual (pairs fork slot wall stretch motor)
variable {q k j t : Nat} {ks : List Nat}

private theorem visits {a b c d x y : Nat}
    (touch : (.demand ks,t) ∈ probes a b c d x y) (hit : j ∈ ks) :
    (j = a ∨ j = b) ∨ ((j = c ∨ j = d) ∧ 7 ≤ t) := by
  simp only [probes,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,
    Probe.demand.injEq,reduceCtorEq,false_and,false_or,or_false] at touch
  have visit : (ks = [a,b] ∨ ks = [b]) ∨ ((ks = [c,d] ∨ ks = [d]) ∧ 7 ≤ t) := by grind (splits := 32)
  rcases visit with (rfl|rfl)|⟨rfl|rfl,_⟩ <;> simp_all

theorem delivered (big : 512 ≤ q) (fits : k ≤ pairs q)
    (mem : (.demand ks,t) ∈ docket q k) (hit : j ∈ ks) :
    j < charge q k ∧ 8+(j+40)*8 ≤ wall (charge q k) t := by
  have amount := size big fits
  simp only [docket,List.mem_append] at mem
  rcases mem with ((front|head)|body)|last
  · obtain ⟨_,_,no⟩ := Dual.onlyHints _ front
    contradiction
  · obtain ⟨u,touch,rfl⟩ := Dual.unshift head
    have eq : ks = [0] := by simp [Dual.reads] at touch; grind
    subst ks
    simp at hit; subst j
    exact ⟨by omega,by unfold wall stretch; (repeat' split) <;> omega⟩
  · obtain ⟨i,_,lt,atTime⟩ := Station.event.mp body
    obtain ⟨u,touch,rfl⟩ := Dual.unshift atTime
    have delay := Dual.ranks (i:=i) big (by omega) (visits touch hit)
    have := Dual.split big
    refine ⟨by omega,?_⟩
    unfold wall stretch pairs
    (repeat' split) <;> omega
  unfold suffix at last
  split at last
  · contradiction
  rw [show k = pairs q by omega,full big]
  apply Dual.available big _ hit
  simp only [Dual.docket,Dual.outflow,List.mem_append] at last ⊢
  grind

private theorem sameRow {i : Nat} (hit : (.demand ks,t) ∈ Dual.ports q i) :
    ∃ u, (Probe.demand ks,u) ∈ ports q i := by
  simp only [Dual.ports,Dual.probes,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,
    Probe.demand.injEq,reduceCtorEq,false_and,false_or,or_false] at hit
  simp [ports,probes]
  grind

theorem seen (big : 512 ≤ q) (fits : k ≤ pairs q) (key : j < consumed q k) :
    ∃ ks t, (.demand ks,t) ∈ docket q k ∧ j ∈ ks := by
  unfold consumed at key
  split at key
  · omega
  rw [show k = pairs q by omega]
  obtain ⟨ls,u,mem,inKeys⟩ := Dual.seen big key
  simp only [Dual.docket,List.mem_append] at mem
  rcases mem with ((early|work)|home)|endAt
  · exact ⟨_,_,List.mem_append_left _ (List.mem_append_left _ (List.mem_append.mpr early)),inKeys⟩
  · obtain ⟨i,_,lt,atTime⟩ := Station.event.mp work
    obtain ⟨t,touch,rfl⟩ := Dual.unshift atTime
    obtain ⟨v,ok⟩ := sameRow touch
    exact ⟨_,_,member (by omega) ok,inKeys⟩
  · exact ⟨ls,u,List.mem_append_right _ (by simp [suffix,Dual.outflow,home]),inKeys⟩
  exact ⟨ls,u,List.mem_append_right _ (by simp [suffix,Dual.outflow,endAt]),inKeys⟩

/-- Even hints the core never consumes are in the paid prefix. -/
theorem billed (big : 512 ≤ q) (fits : k ≤ pairs q)
    (mem : (.request j,t) ∈ docket q k) : j < charge q k := by
  have := size big fits
  simp only [docket,List.mem_append] at mem
  rcases mem with ((front|head)|body)|last
  · obtain ⟨l,b,eq⟩ := Dual.onlyHints _ front
    have : j = l := Probe.request.inj eq
    have := List.mem_range.mp b
    omega
  · simp [Station.shift,Dual.reads] at head
  · obtain ⟨i,_,lt,atTime⟩ := Station.event.mp body
    obtain ⟨⟨u,v⟩,touch,eq⟩ := List.mem_map.mp atTime
    obtain ⟨rfl,_⟩ := Prod.mk.inj eq
    have loc : j = slot q (Dual.x q i) ∨ j = slot q (Dual.y q i) := by
      simp [ports,probes] at touch
      grind
    have := step (i:=i) big (by omega)
    have := grows (q:=q) (i:=i+1) (k:=k) (by omega)
    omega
  unfold suffix at last
  split at last
  · contradiction
  rw [show k = pairs q by omega,full big]
  rcases List.mem_append.mp last with home|exit
  · obtain ⟨i,_,lt,atTime⟩ := Station.event.mp home
    obtain ⟨⟨u,v⟩,touch,eq⟩ := List.mem_map.mp atTime
    obtain ⟨rfl,_⟩ := Prod.mk.inj eq
    simp [Motif.row,Motif.next,Motif.target] at touch
    split at touch <;> omega
  simp [Station.shift,Motif.finish] at exit

theorem admit (b : Nat) (big : 512 ≤ q) (fits : k ≤ pairs q) :
    motor.Admitted supply (charge q k) (Dual.tagged q b (route (b*64) (q*64) k))
      (sheet q k) (consumed q k) := by
  refine ⟨show 52 ≤ charge q k by have := size big fits; omega,
    placed q k,actual b big fits,
    ⟨fun _ key => issued big fits key,fun _ _ mem _ hit => delivered big fits mem hit,
      fun _ key => seen big fits key⟩,over big fits,?_,?_⟩
  · change ∀ t, _ → wall (charge q k) t < charge q k*8 ∨
      charge q k*8+24 ≤ wall (charge q k) t
    have := size big fits
    intro t _; unfold wall; (repeat' split) <;> omega
  change ∀ t, _ → wall (charge q k) t < 416 → wall (charge q k) t < 24
  intro t _; unfold wall stretch; (repeat' split) <;> omega

end Accelerando.Utf8.Brake
