import Accelerando.Bounds.Passage
import Accelerando.Models.V3.Collision
import Accelerando.Models.V3.Dispatch

namespace Accelerando.V3.Anvil
open AArch64.Anvil

variable {n cap d : Nat} {S Y : Type} {m : Issue} {t : Table n}
    {es : List (Op n)} {u : Scalar.Plan}

def Arrival (m : Issue) (cap : Nat) (events : List (Op n)) (d : Nat) :=
  ∃ p, let t : Table n := ⟨events,p⟩
    (backend m).Run t.path p d ∧ Quota p cap ∧
    t.allows d 0 (fun _ => 0) events ∧ Relay.Delivered p

theorem Arrival.completion (h : Arrival m cap es d) : meets m es d := by
  obtain ⟨p,jobs,_,live,_⟩ := h
  exact ⟨p,jobs,live⟩

theorem Arrival.three (h : Arrival .ports 3 es d) : triad es d := by
  obtain ⟨p,jobs,slots,live,_⟩ := h
  exact ⟨p,jobs,slots,live⟩

/-- Four instructions per cycle through return. All operands that
    matter to the result must be ready, but other jobs need not finish. -/
def Passage (m : Issue) (cap : Nat) (events : List (Op n)) (d : Nat) :=
  events.length ≤ 4*(d+1) ∧ ∃ plan finish, let t : Table n := ⟨events,plan⟩
    (backend m).Run t.path plan finish ∧ Quota plan cap ∧
    t.allows d 0 (fun _ => 0) events ∧ Relay.Delivered plan

theorem Passage.later {k : Nat} (h : Passage m cap es d) (le : d ≤ k) :
    Passage m cap es k := by
  obtain ⟨len,a,e,fast,slots,ok,posted⟩ := h
  exact ⟨by omega,a,e,fast,slots,Table.later ok le,posted⟩

theorem Passage.lands
    (placed : (backend m).Run t.path t.slots d) (rate : Quota t.slots cap)
    (valid : t.allows d 0 (fun _ => 0) t.events)
    (delivered : Relay.Delivered t.slots) : Passage m cap t.events d := by
  refine ⟨?_,t.slots,d,placed,rate,valid,delivered⟩
  apply Nat.le_of_not_gt
  intro late
  have past : 4*(d+1) < t.path.length := by simpa [Table.path] using late
  obtain ⟨slot,existsAt⟩ := placed.scheduled (List.getElem?_eq_getElem past)
  have first := delivered _ _ existsAt
  have last := placed.done _ (List.mem_of_getElem? existsAt)
  unfold Joint.Slot.finish at last
  omega

theorem Arrival.passage (h : Arrival m cap es d) : Passage m cap es d := by
  obtain ⟨p,jobs,slots,live,served⟩ := h
  exact Passage.lands jobs slots live served

abbrev Contender (n : Nat) (S : Type) := Machine n S (Fin 8) (Fin 2)

theorem spare (p : Contender n S) (initial : File S) (answer : S → Y)
    (useful : Puncture.Recovers (fun x => answer (run x p initial).value))
    (small : n ≤ 16) (x : Scalar.Input n) (short : (run x p initial).path.length ≤ 44) :
    toll n 2 8 (report x p initial) ≤ 2^63 := by
  have different (v : BitVec 8) : ∃ z, v ≠ z := by
    by_cases blank : v = 0
    · exact ⟨1,blank ▸ (by decide : (0 : BitVec 8) ≠ 1)⟩
    exact ⟨0,blank⟩
  have mass := compulsory p initial 0 different answer useful x
  unfold toll
  conv => lhs; rhs; lhs; rw [show (8 : Nat) = 2^3 by decide]
  rw [← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  dsimp only at mass
  omega

/-- A hard input must consume a 45th front-end slot to exploit
    any deficit, irrespective of which calendar exposed it. -/
theorem reserve (p : Contender n S) (initial : File S) (answer : S → Y)
    (useful : Puncture.Recovers (fun x => answer (run x p initial).value)) (small : n ≤ 16) :
    ∃ x, ∀ d k u, (compile p initial).Deficit x d k u → 44 < (run x p initial).path.length := by
  obtain ⟨x,force⟩ := isolate (Census.Code.index _) (Census.Code.index _) p initial
    (Census.Code.bits 8) (by decide) answer useful
  refine ⟨x,fun d k u h => Nat.lt_of_not_ge fun short => ?_⟩
  exact Nat.not_le_of_gt (by decide +kernel : 2^63 < (2^8)^8)
    (Nat.le_trans (force d k u h) (spare p initial answer useful small x short))

theorem excludes_passage {target : Scalar.Input n → Y} (useful : Puncture.Recovers target)
    (p : Contender n S) (initial : File S) (answer : S → Y)
    (ok : ∀ x, answer (run x p initial).value = target x)
    (small : n ≤ 16) (limit : d ≤ 10) (mass : 2^d < Scalar.demand m n) :
    ∃ x, ∀ t, Passage m (rate m .result) (run x p initial).path t → d+1 ≤ t := by
  obtain ⟨x,toll⟩ := reserve p initial answer (by simpa only [ok] using useful) small
  refine ⟨x,fun t plan => Nat.le_of_not_gt fun early => ?_⟩
  obtain ⟨short,slots,finish,jobs,_,live,_⟩ := plan
  let table : Table n := ⟨(run x p initial).path,slots⟩
  have endAt := execute jobs live
  have large := toll d _ _ (Scalar.deficit small mass jobs table.fits endAt.reads
    (Nat.le_refl _) (Nat.le_trans endAt.deadline (by omega)))
  omega

theorem crossing {target : Scalar.Input 16 → Y} (useful : Puncture.Recovers target)
    (p : Contender 16 S) (initial : File S) (answer : S → Y)
    (ok : ∀ x, answer (run x p initial).value = target x) :
    ∃ x, ∀ four three, Passage .ports 4 (run x p initial).path four →
      Passage .ports 3 (run x p initial).path three → pair four three := by
  obtain ⟨x,toll⟩ := reserve p initial answer (by simpa only [ok] using useful) (by decide)
  refine ⟨x,fun four three base slow => ?_⟩
  obtain ⟨len,a,d,fast,limit,go,_⟩ := base
  obtain ⟨other,b,e,price,quota,ok,_⟩ := slow
  by_cases long : 44 < (run x p initial).path.length
  · unfold pair; omega
  exact Hedge.resist (fun t u paid => long (toll t _ u paid))
    ⟨fast,limit⟩ ⟨price,quota⟩ rfl (execute fast go) (execute price ok) (fun _ => Nat.le_refl _)

end Accelerando.V3.Anvil
