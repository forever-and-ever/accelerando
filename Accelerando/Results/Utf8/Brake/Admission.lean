import Accelerando.Results.Utf8.Brake.Charge
import Accelerando.Results.Utf8.Dual.Interlock

namespace Accelerando.Utf8.Brake
open Joint Zen2.Weir
open Dual (pairs fork slot)
variable (z : Pitch) {q k j t : Nat} {ks : List Nat}

private theorem visits {a b c d x y : Nat}
    (touch : (.demand ks,t) ∈ probes a b c d x y) (hit : j ∈ ks) :
    (j = a ∨ j = b) ∨ ((j = c ∨ j = d) ∧ 7 ≤ t) := by
  simp only [probes,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,
    Probe.demand.injEq,reduceCtorEq,false_and,false_or,or_false] at touch
  have visit : (ks = [a,b] ∨ ks = [b]) ∨ ((ks = [c,d] ∨ ks = [d]) ∧ 7 ≤ t) := by grind (splits := 32)
  rcases visit with (rfl|rfl)|⟨rfl|rfl,_⟩ <;> simp_all

set_option maxRecDepth 8192 in
private theorem only : ∀ e ∈ Dual.announced z, ∃ j ∈ List.range (2*z.lead+2), e.1 = Probe.request j := by
  cases z <;> decide +kernel

theorem waiting {n : Nat} (big : 512 ≤ q) (fits : k ≤ pairs q)
    (mem : (.demand ks,t) ∈ pending z q k) (hit : j ∈ ks) :
    j < hinted z q k ∧ 8+(j+z.reach)*8 ≤ gauge z q n t := by
  have amount := amount z big fits
  simp only [pending,List.mem_append] at mem
  rcases mem with (front|head)|body
  · obtain ⟨_,_,no⟩ := only z _ front
    contradiction
  · obtain ⟨u,touch,rfl⟩ := Dual.unshift head
    have eq : ks = [0] := by simp [Dual.reads] at touch; grind
    subst ks
    simp at hit; subst j
    exact ⟨by omega,by unfold gauge stretch; (repeat' split) <;> omega⟩
  · obtain ⟨i,_,lt,atTime⟩ := Station.event.mp body
    obtain ⟨u,touch,rfl⟩ := Dual.unshift atTime
    have delay := Dual.ranks (i:=i) big (by omega) (visits touch hit)
    have := Dual.split big
    exact delayed z big fits (by omega) delay

theorem delivered (big : 512 ≤ q) (fits : k ≤ pairs q)
    (mem : (.demand ks,t) ∈ docket z q k) (hit : j ∈ ks) :
    j < charge z q k ∧ 8+(j+z.reach)*8 ≤ wall z q k t := by
  rcases List.mem_append.mp mem with main|last
  · have h := waiting z (n:=charge z q k) big fits main hit
    exact ⟨Nat.lt_of_lt_of_le h.1 (covered z big fits),h.2⟩
  unfold suffix at last
  split at last
  · contradiction
  rw [show k = pairs q by omega,full z big]
  obtain ⟨below,bound⟩ := Dual.trailing big last hit
  exact ⟨below,late z big bound⟩

private theorem sameRow {i : Nat} (hit : (.demand ks,t) ∈ Dual.ports q i) :
    ∃ u, (Probe.demand ks,u) ∈ ports z q i := by
  simp only [Dual.ports,Dual.probes,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,
    Probe.demand.injEq,reduceCtorEq,false_and,false_or,or_false] at hit
  simp [ports,probes]
  grind

theorem seen (big : 512 ≤ q) (fits : k ≤ pairs q) (key : j < consumed q k) :
    ∃ ks t, (.demand ks,t) ∈ docket z q k ∧ j ∈ ks := by
  unfold consumed at key
  split at key
  · omega
  rw [show k = pairs q by omega]
  obtain ⟨ls,u,mem,inKeys⟩ := Dual.seen big key
  simp only [Dual.docket,List.mem_append] at mem
  rcases mem with ((early|work)|home)|endAt
  · rcases early with first|load
    · obtain ⟨_,_,no⟩ := Dual.onlyHints _ first; contradiction
    exact ⟨_,_,List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ load)),inKeys⟩
  · obtain ⟨i,_,lt,atTime⟩ := Station.event.mp work
    obtain ⟨t,touch,rfl⟩ := Dual.unshift atTime
    obtain ⟨v,ok⟩ := sameRow z touch
    exact ⟨_,_,List.mem_append_left _ (member z (by omega) ok),inKeys⟩
  · exact ⟨ls,u,List.mem_append_right _ (by simp [suffix,Dual.outflow,home]),inKeys⟩
  exact ⟨ls,u,List.mem_append_right _ (by simp [suffix,Dual.outflow,endAt]),inKeys⟩

/-- Even hints the core never consumes are in the paid prefix. -/
theorem counted (big : 512 ≤ q) (fits : k ≤ pairs q)
    (mem : (.request j,t) ∈ pending z q k) : j < hinted z q k := by
  have := amount z big fits
  simp only [pending,List.mem_append] at mem
  rcases mem with (front|head)|body
  · obtain ⟨l,b,eq⟩ := only z _ front
    have : j = l := Probe.request.inj eq
    have := List.mem_range.mp b
    omega
  · simp [Station.shift,Dual.reads] at head
  · obtain ⟨i,_,lt,atTime⟩ := Station.event.mp body
    obtain ⟨⟨u,v⟩,touch,eq⟩ := List.mem_map.mp atTime
    obtain ⟨rfl,_⟩ := Prod.mk.inj eq
    have loc : j = slot q (Dual.x q i z) ∨ j = slot q (Dual.y q i z) := by
      simp [ports,probes] at touch
      grind
    have := step z (i:=i) big (by omega)
    have := hinted_grows z (q:=q) (i:=i+1) (k:=k) (by omega)
    omega

theorem billed (big : 512 ≤ q) (fits : k ≤ pairs q)
    (mem : (.request j,t) ∈ docket z q k) : j < charge z q k := by
  rcases List.mem_append.mp mem with main|last
  · exact Nat.lt_of_lt_of_le (counted z big fits main) (covered z big fits)
  unfold suffix at last
  split at last
  · contradiction
  rw [show k = pairs q by omega,full z big]
  rcases List.mem_append.mp last with home|exit
  · obtain ⟨i,_,lt,atTime⟩ := Station.event.mp home
    obtain ⟨⟨u,v⟩,touch,eq⟩ := List.mem_map.mp atTime
    obtain ⟨rfl,_⟩ := Prod.mk.inj eq
    simp [Motif.row,Motif.next,Motif.target] at touch
    split at touch <;> omega
  simp [Station.shift,Motif.finish] at exit

theorem admit (b : Nat) (big : 512 ≤ q) (fits : k ≤ pairs q) :
    z.motor.Admitted supply (charge z q k) (Dual.tagged q b (route z (b*64) (q*64) k))
      (sheet z q k) (consumed q k) := by
  refine ⟨show z.drain ≤ charge z q k by have := size z big fits; have := z.fit; unfold Pitch.drain; omega,
    placed z q k,actual z b big fits,
    ⟨fun _ key => issued z big fits key,fun _ _ mem _ hit => delivered z big fits mem hit,
      fun _ key => seen z big fits key⟩,over z big fits,?_,?_⟩
  · change ∀ t, _ → wall z q k t < charge z q k*8 ∨
      charge z q k*8+24 ≤ wall z q k t
    have := size z big fits
    have := z.bounds
    intro t _; unfold wall gauge; (repeat' split) <;> omega
  change ∀ t, _ → wall z q k t < z.drain*8 → wall z q k t < 24
  intro t _; unfold wall gauge stretch Pitch.drain; (repeat' split) <;> omega

end Accelerando.Utf8.Brake
