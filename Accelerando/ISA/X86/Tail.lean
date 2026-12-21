import Accelerando.ISA.X86.Preserve

namespace Accelerando.X86.Vex
open ISA SysV

/-- Same stack, flags convention and scratch rights. A tail callee
    may be handed a smaller input. -/
structure Within (small outer : Slice.Entry) : Prop where
  stack : sp small.regs = sp outer.regs
  direction : small.regs.df = outer.regs.df
  contained : Input outer (Slice.base small) (Slice.size small)

variable {small outer : Slice.Entry} {bank : Bank} {p : List Op}

theorem Within.legal {answer : Slice.Report} (h : Within small outer)
    (ok : (Slice.function answer).pre outer) (mode : small.regs.x87 = outer.regs.x87) :
    (Slice.function answer).pre small := by
  obtain ⟨stack,n,nowrap,separate⟩ := ok
  obtain ⟨lo,hi⟩ := h.contained
  refine ⟨?_,by omega,by omega,?_⟩
  · change abi.ready small.regs
    simp only [abi,h.stack,h.direction,mode]
    exact stack
  unfold Slice.separate at *
  rw [h.stack]
  omega

set_option maxRecDepth 4096 in
theorem Within.permits (h : Within small outer) (s : State) (op : Op) :
    Vex.permits small s op → Vex.permits outer s op := by
  have input {a n} (live : Input small a n) : Input outer a n := by
    have range := h.contained
    unfold Input at *
    omega
  have stack {a n} (kept : Private small a n) : Private outer a n := by
    unfold Private scratch at kept ⊢
    rw [h.stack] at kept
    exact kept
  have rd {a n} (ok : Read small s.cpu a n) : Read outer s.cpu a n :=
    ⟨ok.1,ok.2.imp input stack⟩
  cases op <;> simp only [Vex.permits] <;> try exact fun x => x
  · exact rd
  · exact fun ok => ⟨h.direction.symm.trans ok.1,input ok.2.1,stack ok.2.2.1,ok.2.2.2⟩
  · exact rd
  · exact fun ok => ⟨ok.1,stack ok.2⟩
  · exact rd

def handoff (outer : Slice.Entry) (s : State) : Slice.Entry :=
  ⟨Block.commit outer.regs s.cpu,s.mem⟩

/-- A routine beginning with XOR r,r kills the incoming arithmetic
    flags. Tail transfer preserves the *complete* log through RET. -/
theorem tail {s t : State} {tr : List Event} {r : Nat}
    (space : Within (handoff outer s) outer) (pred : s.cpu.pred = fun _ => none)
    (first : p[0]? = some (.zero r))
    (run : exec bank p (handoff outer s) t tr) (more : List Op) :
    (cursor outer bank).From observe (p++more) 0 s tr t := by
  obtain ⟨xs,last,go,stop,rfl⟩ := Cursor.Observed.fromZero run
  cases go with
  | nil =>
    rw [first] at stop
    change some (.zero r : Op) = some Op.ret at stop
    cases stop
  | @cons _ _ _ rest _ _ hit live ok after =>
    rw [first] at hit
    cases Option.some.inj hit
    have reset : step bank s (.zero r) = step bank (enter (handoff outer s)) (.zero r) := by
      simp only [step,registers,Block.put,store,handoff,enter,Block.initial,Block.commit,pred]
    refine ⟨.zero r :: rest,last,.cons (Cursor.firstFetch first) live trivial ?_,Cursor.firstFetch stop,?_⟩
    · simp only [cursor,jump,reset]
      exact after.extend space.permits
    simp only [List.cons_append,Cursor.log,cursor,reset]
    rfl

end Accelerando.X86.Vex
