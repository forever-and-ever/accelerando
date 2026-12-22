import Accelerando.Models.Zen2.Span
import Accelerando.ISA.X86.Replay

namespace Accelerando.Zen2.Weir
open Joint Joint.Scoreboard X86 X86.SysV X86.Vex

variable {o : Op} {b a d : Nat} {z : Weir.Tile} {tr : List Event} {s : Spool}

private theorem noCopy (pathEq : path z = Station.core (tape b tr))
    (fits : Fits supply (footprint .single (plan z))) {e : Event}
    (mem : e ∈ tr) (op : e.op = .movsb) : False := by
  let tag := observe b e.touch
  let i : Instruction Reg Port := ⟨rename .movsb,⟨1,[unit .blocked]⟩,sources .movsb,targets .movsb⟩
  have event : Station.mk i tag ∈ tape b tr := by
    apply List.mem_flatMap.mpr
    refine ⟨_,mem,?_⟩
    rw [project,op]
    exact List.mem_cons_self
  have charged : i ∈ path z := by
    rw [pathEq]
    exact List.mem_map.mpr ⟨_,event,rfl⟩
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp charged
  have issue : v.back ∈ plan z := List.mem_flatMap.mpr ⟨_,hv,by simp⟩
  have draw : Draw.mk Port.blocked v.issue 1 ∈ footprint .single (plan z) := by
    refine List.mem_flatMap.mpr ⟨_,issue,?_⟩
    simp [Beat.back,Slot.draws,eq,i,unit,Workload.phase]
  have paid := Nat.le_trans (load_sublist (List.singleton_sublist.mpr draw) .blocked v.issue)
    (fits _ _)
  simp [load,demand,supply] at paid

theorem observed (pathEq : path z = Station.core (tape b tr))
    (fits : Fits supply (footprint .single (plan z))) (endAt : Done (plan z) d)
    (valid : s.Holds (Station.log (tape b tr) (plan z)))
    (sample : ∃ x ∈ tr, x.touch.samples a ∧ ∃ r, x = Vex.observe r x.op) :
    s.clock.atTick (a/64-b+1) ≤ d := by
  obtain ⟨x,mem,hit,r,form⟩ := sample
  have direct (p : Nat) (read : x.touch = .read p) : s.clock.atTick (a/64-b+1) ≤ d := by
    rw [read] at hit
    change p ≤ a ∧ a < p+32 at hit
    let ks := if p%64 ≤ 32 then [p/64-b] else [p/64-b,p/64-b+1]
    have mark : ∃ y ∈ tape b tr, y.probe = Probe.demand ks := by
      let e := decode x.op (splitAt x.touch) (observe b x.touch)
      have : ∃ y ∈ e, y.probe = Probe.demand ks := by
        unfold e
        rw [read]
        cases x.op <;> exact ⟨_,List.mem_cons_self,rfl⟩
      obtain ⟨y,hy,h⟩ := this
      exact ⟨y,List.mem_flatMap.mpr ⟨_,mem,hy⟩,h⟩
    obtain ⟨_,hy,tag⟩ := mark
    by_cases first : a/64 ≤ p/64
    · have bound := Spool.issued pathEq endAt valid hy tag (p/64-b)
        (by unfold ks; split <;> simp)
      exact Nat.le_trans (s.clock.order.mpr (by omega)) bound
    have bound := Spool.issued pathEq endAt valid hy tag (p/64-b+1)
      (by unfold ks; rw [if_neg (by omega)];simp)
    exact Nat.le_trans (s.clock.order.mpr (by omega)) bound
  have no := noCopy pathEq fits mem
  have same := congrArg Event.touch form
  cases cmp : x.op <;> rw [cmp] at same no <;>
    first | contradiction | exact direct _ same | rw [same] at hit; contradiction

end Accelerando.Zen2.Weir
