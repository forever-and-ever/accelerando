import Accelerando.Results.Utf8.Docket
import Accelerando.Schedule.Convoy

namespace Accelerando.Utf8.Fresh
open Joint Motif Zen2.Weir

def route {p : Pool} (s : p.Scale 9) (h : p.channels ≤ 32) : Convoy p :=
  ⟨9,16,400,45,80,s,by decide,by omega⟩

def wall (q t : Nat) :=
  if t < 80 then t else
  t + 320 + min ((t-96)/8) (q-128) + if 96+8*(q-36) ≤ t then 80 else 0

def sheet (q : Nat) : Score Reg Port where
  tile := run q
  io := docket q
  clock := ⟨wall q,by intro t; unfold wall; (repeat' split) <;> omega⟩
  span := 128+q*8
  age := 15

private theorem hintAt {j i m : Nat} (lo : i ≤ j) (hi : j < i+m) :
    (Probe.request j,4+j) ∈ prefixIO i m := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rw [prefixIO,List.mem_append]
    by_cases eq : j = i
    · subst j; exact Or.inl List.mem_cons_self
    exact Or.inr (ih (by omega) (by omega))

private theorem loopAt {v : Probe Nat × Nat} {q i m : Nat} :
    v ∈ loopIO q i m ↔
    ∃ j, i ≤ j ∧ j < i+m ∧ v ∈ Station.shift (96+j*8) (next j (target q j)) := by
  induction m generalizing i with
  | zero => simp [loopIO]; intro j _ _; omega
  | succ m ih =>
    rw [loopIO,List.mem_append,ih]
    constructor
    · rintro (here|⟨j,lo,hi,mem⟩)
      · exact ⟨i,Nat.le_refl _,by omega,here⟩
      exact ⟨j,by omega,by omega,mem⟩
    rintro ⟨j,lo,hi,mem⟩
    by_cases eq : i = j
    · subst j; exact Or.inl mem
    exact Or.inr ⟨j,by omega,by omega,mem⟩

private theorem issued {q j : Nat} (large : 128 ≤ q) (valid : j < q) :
    ∃ t, (.request j,t) ∈ docket q ∧ wall q t < 16+j*9 := by
  by_cases early : j ≤ 64
  · refine ⟨4+j,?_,?_⟩
    · have here := hintAt (m:=65) (i:=0) (j:=j) (by omega) (by omega)
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ here))
    unfold wall; rw [if_pos (by omega)]; omega
  let i := j-64
  have nextKey : target q i = j := by
    unfold i target
    split <;> omega
  refine ⟨96+i*8+2,List.mem_append_left _
      (List.mem_append_right _ (loopAt.mpr ⟨i,by omega,by omega,?_⟩)),?_⟩
  · exact List.mem_map.mpr ⟨(.request (target q i),2),by simp [next],by rw [nextKey]; rfl⟩
  unfold wall i
  (repeat' split) <;> omega

private theorem demanded {q j : Nat} (valid : j < q) :
    ∃ ks t, (.demand ks,t) ∈ docket q ∧ j ∈ ks := by
  by_cases eq : j = 0
  · subst j
    exact ⟨[0],80+3,List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨(.demand [0],3),List.mem_cons_self,rfl⟩))),
      List.mem_cons_self⟩
  exact ⟨[j],96+j*8+4,List.mem_append_left _ (List.mem_append_right _
    (loopAt.mpr ⟨j,by omega,by omega,
      List.mem_map.mpr ⟨(.demand [j],4),by simp [next],rfl⟩⟩)),List.mem_cons_self⟩

private theorem wait {q t j : Nat} {ks : List Nat} (large : 128 ≤ q)
    (mem : (.demand ks,t) ∈ docket q) (hit : j ∈ ks) :
    j < q ∧ 16+(j+32)*9 ≤ wall q t := by
  simp only [docket,List.mem_append] at mem
  rcases mem with ((front|head)|body)|last
  · have none (i n : Nat) : (.demand ks,t) ∉ prefixIO i n := by
      induction n generalizing i with
      | zero => simp [prefixIO]
      | succ n ih => simp [prefixIO,fetch,ih]
    exact (none _ _ front).elim
  · have info : j = 0 ∧ 80 ≤ t := by
      simp [Station.shift,first] at head
      rcases head with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp_all
    unfold wall
    split <;> omega
  · obtain ⟨i,lo,hi,slot⟩ := loopAt.mp body
    have info : j ≤ i ∧ 96+i*8 ≤ t := by
      obtain ⟨⟨z,k⟩,here,stamp⟩ := List.mem_map.mp slot
      obtain ⟨rfl,rfl⟩ : z = Probe.demand ks ∧ 96+i*8+k = t := Prod.mk.inj stamp
      refine ⟨?_,Nat.le_add_right ..⟩
      simp only [next,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,
        Probe.demand.injEq,reduceCtorEq,false_and,false_or,or_false] at here
      have h : ks = [i-1,i] ∨ ks = [i] := by grind
      rcases h with rfl|rfl <;> simp at hit <;> omega
    unfold wall
    (repeat' split) <;> omega
  simp [Station.shift,finish] at last
  obtain ⟨rfl,rfl⟩ := last
  simp at hit
  unfold wall
  (repeat' split) <;> omega

theorem admit {p : Pool} (s : p.Scale 9) (h : p.channels ≤ 32) (b q : Nat)
    (large : 128 ≤ q) :
    (route s h).Admitted supply q (tape b (direct (b*64) (q*64))) (sheet q) := by
  refine ⟨show 45 ≤ q by omega,packed q (by omega),actual b q large,?_,?_,?_,?_⟩
  · refine ⟨fun j valid => issued large valid,?_,fun j valid => demanded valid⟩
    intro ks t mem k hit
    have paid := wait large mem hit
    exact ⟨paid.1,Nat.le_trans (show 16+(k+p.channels)*9 ≤ 16+(k+32)*9 by omega) paid.2⟩
  · change wall q (128+q*8) ≤ q*9+400
    unfold wall; (repeat' split) <;> omega
  · change ∀ t, t < 128+q*8 → wall q t < q*9 ∨ q*9+80 ≤ wall q t
    intro t ht; unfold wall; (repeat' split) <;> omega
  change ∀ t, t < 128+q*8 → wall q t < 400 → wall q t < 80
  intro t ht; unfold wall; split <;> omega

end Accelerando.Utf8.Fresh
