import Accelerando.Results.Utf8.Dual.Request

namespace Accelerando.Utf8.Dual
open Joint

variable {q i j k t : Nat} {ks : List Nat}

theorem seen (big : 512 ≤ q) (valid : j < q) :
    ∃ ks t, (.demand ks,t) ∈ docket q ∧ j ∈ ks := by
  have := Dual.split big
  obtain ⟨lim,hit⟩ := unrank big valid
  let k := key q j
  have eq : slot q k = j := hit
  by_cases endAt : q-56 ≤ k
  · have same := (outside big (k:=k) (by omega)).symm.trans eq
    have mem : (Probe.demand [k],4) ∈ Motif.row q k := by simp [Motif.row,Motif.next]
    refine ⟨[k],secondPhase q k+4,List.mem_append_left _
      (List.mem_append_right _ (Station.event.mpr ⟨k,endAt,?_,?_⟩)),by simp [same]⟩
    · unfold k; omega
    exact List.mem_map.mpr ⟨_,mem,rfl⟩
  by_cases start : k = 0
  · rw [start,zero] at eq
    exact ⟨[0],24+3,List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
        ⟨(.demand [0],3),List.mem_cons_self,rfl⟩)))),by simp [eq]⟩
  by_cases first : k < fork q
  · have idx : k-1 < pairs q := by omega
    have mem : (Probe.demand [slot q (k-1+1)],4) ∈ ports q (k-1) := List.mem_cons_self
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k),eq] at mem
    exact ⟨_,_,atPair idx mem,List.mem_cons_self⟩
  have idx : k-fork q < pairs q := by omega
  have mem : (Probe.demand [slot q (fork q+(k-fork q))],11) ∈ ports q (k-fork q) := by
    simp [ports,probes]
  rw [Nat.add_sub_of_le (by omega : fork q ≤ k),eq] at mem
  exact ⟨_,_,atPair idx mem,List.mem_cons_self⟩

theorem unshift {r : Station.Record Nat}
    (event : (.demand ks,t) ∈ Station.shift i r) :
    ∃ u, (.demand ks,u) ∈ r ∧ t = i+u := by
  obtain ⟨⟨a,b⟩,mem,eq⟩ := List.mem_map.mp event
  obtain ⟨rfl,rfl⟩ : a = Probe.demand ks ∧ i+b = t := Prod.mk.inj eq
  exact ⟨_,mem,rfl⟩

theorem ranks (big : 512 ≤ q) (under : i < pairs q)
    (sides : (k = slot q i ∨ k = slot q (i+1)) ∨
        ((k = slot q (fork q+i-1) ∨ k = slot q (fork q+i)) ∧ 7 ≤ t)) :
    k ≤ 2*i+2 ∨ (k ≤ 2*i+3 ∧ 7 ≤ t) := by
  have := Dual.split big
  rcases sides with (rfl|rfl)|⟨rfl|rfl,_⟩ <;>
    unfold slot <;> dsimp only <;> (repeat' split) <;> omega

private theorem visits {a b c d x y : Nat}
    (touch : (.demand ks,t) ∈ probes a b c d x y) (hit : k ∈ ks) :
    (k = a ∨ k = b) ∨ ((k = c ∨ k = d) ∧ 7 ≤ t) := by
  simp only [probes,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,
    Probe.demand.injEq,reduceCtorEq,false_and,false_or,or_false] at touch
  have visit : (ks = [a,b] ∨ ks = [b]) ∨ ((ks = [c,d] ∨ ks = [d]) ∧ 7 ≤ t) := by grind (splits := 32)
  rcases visit with (rfl|rfl)|⟨rfl|rfl,_⟩ <;> simp_all

private theorem behind (big : 512 ≤ q) (under : i < pairs q)
    (touch : (.demand ks,t) ∈ ports q i) (hit : k ∈ ks) :
    k ≤ 2*i+2 ∨ (k ≤ 2*i+3 ∧ 7 ≤ t) := by
  exact ranks big under (visits touch hit)

theorem onlyHints : ∀ e ∈ permits, ∃ j ∈ List.range 58, e.1 = .request j := by
  decide +kernel

theorem trailing (big : 512 ≤ q) (mem : (.demand ks,t) ∈ outflow q) (hit : k ∈ ks) :
    k < q ∧ 61+15*pairs q+(k-(q-56))*8 ≤ t := by
  rcases List.mem_append.mp mem with home|last
  · obtain ⟨j,lo,hi,atTime⟩ := Station.event.mp home
    obtain ⟨u,touch,rfl⟩ := unshift atTime
    simp only [Motif.row,Motif.next,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,
      Probe.demand.injEq,reduceCtorEq,false_and,false_or,or_false] at touch
    have sides : ks = [j-1,j] ∨ ks = [j] := by grind
    have bound : k ≤ j := by rcases sides with rfl|rfl <;> simp at hit <;> omega
    exact ⟨by omega,by unfold secondPhase; omega⟩
  obtain ⟨u,touch,rfl⟩ := unshift last
  obtain ⟨rfl,rfl⟩ : ks = [q-1] ∧ u = 0 := by simpa [Motif.finish] using touch
  simp at hit
  exact ⟨by omega,by omega⟩

theorem available (big : 512 ≤ q) (mem : (.demand ks,t) ∈ docket q) (hit : k ∈ ks) :
    k < q ∧ 8+(k+40)*8 ≤ wall q t := by
  simp only [docket,List.mem_append] at mem
  rcases mem with (((front|head)|body)|home)|last
  · obtain ⟨_,_,no⟩ := onlyHints _ front
    contradiction
  · obtain ⟨u,touch,rfl⟩ := unshift head
    have eq : ks = [0] := by simp [reads] at touch; grind
    subst ks
    simp at hit; subst k
    exact ⟨by omega,by unfold wall stretch; (repeat' split) <;> omega⟩
  · obtain ⟨j,_,lt,atTime⟩ := Station.event.mp body
    obtain ⟨u,touch,rfl⟩ := unshift atTime
    have under : j < pairs q := by omega
    exact delayed big under (behind big under touch hit)
  · obtain ⟨below,bound⟩ := trailing big (List.mem_append_left _ home) hit
    exact ⟨below,late big bound⟩
  obtain ⟨below,bound⟩ := trailing big (List.mem_append_right _ last) hit
  exact ⟨below,late big bound⟩

end Accelerando.Utf8.Dual
