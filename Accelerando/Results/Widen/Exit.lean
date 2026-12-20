import Accelerando.Results.Widen.Turn

namespace Accelerando.Widen.Slice
open AArch64.Extend
open AArch64 (Memory)

def take (r k : Nat) := if picked r k then 2^k else 0

private theorem unpack (r : Fin 8) : take r 2 + take r 1 + take r 0 = r.val := by
  revert r
  decide +kernel

variable (x : Slice) (old : Memory)

private theorem opt (k pc i : Nat) (z : List Insn) (b : k < 3)
    (here : (image x.mode)[pc]? = some (test x.mode k z))
    (row : ISA.Cursor.Linear straight (image x.mode) (pc+1) z)
    (step : x.Full old x.residue i (2^k) z) (s : State) (h : x.Ready old x.residue i s)
    (fits : i + take x.rest k * x.mode.lanes ≤ x.n) :
    ∃ t, x.bank.Path (image x.mode) pc s (test x.mode k z :: if picked x.rest k then z else [])
        (pc+1+z.length) t ∧ x.Ready old x.residue (i+take x.rest k*x.mode.lanes) t := by
  have jump := ISA.Cursor.Path.one (c:=x.bank) (s:=s) here
    (by simp [test,bank,cpu,ret]) trivial
  change x.bank.Path _ _ _ _ (if s.reg.num 1 / 2^(4-x.mode.b+k) % 2 = 0
    then pc+(1+z.length) else pc+1) s at jump
  rw [h.count] at jump
  by_cases live : picked x.rest k = true
  · rw [if_neg (mt (x.testBit k b).mp (fun miss => miss live))] at jump
    rw [take,if_pos live] at fits
    obtain ⟨safe,ready⟩ := step fits h.alignment _ h
    rw [take,if_pos live,if_pos live]
    exact ⟨_,jump.thenDo (walk row safe),ready⟩
  rw [if_pos ((x.testBit k b).mpr live),← Nat.add_assoc] at jump
  rw [take,if_neg live,if_neg live,Nat.zero_mul,Nat.add_zero]
  exact ⟨_,jump,h⟩

private theorem close (i : Nat) (s : State) (h : x.Ready old x.residue i s)
    (left : i+x.rest*x.mode.lanes+x.last = x.n) :
    ∃ t, x.bank.Path (image x.mode) 37 s (suffix x.mode (picked x.rest)) 59 t ∧
      t.mem = x.render old x.n := by
  have part : take x.rest 2 + take x.rest 1 + take x.rest 0 = x.rest :=
    unpack ⟨x.rest,x.small⟩
  rw [← part,Nat.add_mul,Nat.add_mul] at left
  obtain ⟨a,fourRan,fourOk⟩ := x.opt old 2 37 i (four x.mode) (by decide) rfl
    (by constructor <;> rfl) x.fourStep _ h (by omega)
  obtain ⟨b,twoRan,twoOk⟩ := x.opt old 1 46 _ (two x.mode) (by decide) rfl
    (by constructor <;> rfl) x.twoStep a fourOk (by omega)
  obtain ⟨c,oneRan,oneOk⟩ := x.opt old 0 52 _ (one x.mode) (by decide) rfl
    (by constructor <;> rfl) x.oneStep b twoOk (by omega)
  have size := Nat.mul_le_mul_right x.mode.dst x.pos.2.2.2
  rw [x.mode.full] at size
  have done := oneOk.wrote
  rw [Nat.zero_mul,Nat.add_zero] at done
  obtain ⟨safe,out⟩ := x.edgeSafe old (n:=x.last) (s:=c) (base:=oneOk.base)
    (by omega) (by rw [oneOk.alignment];omega) x.pos.2.2.2 oneOk.pointer oneOk.last done
  have row : ISA.Cursor.Linear straight (image x.mode) 57 (edge x.mode) := by
    constructor <;> rfl
  refine ⟨_,((fourRan.thenDo twoRan).thenDo oneRan).thenDo (walk row safe),?_⟩
  rw [out]
  congr 1
  omega

theorem machine (s : State) (p : s.reg.num 0 = x.p) (n : s.reg.num 1 = x.n)
    (d : s.reg.num 2 = x.d) (mem : s.mem = old) :
    ∃ t, x.bank.Runs (image x.mode) s (trace x.mode x.turns x.rest) t ∧
      t.mem = x.render old x.n := by
  obtain ⟨a,first,h⟩ := x.opened old s p n d mem
  have k : x.turns-1+1 = x.turns := by have := x.full; omega
  have total := x.layout
  rw [Nat.add_mul,Nat.mul_comm 8 x.turns,Nat.mul_assoc] at total
  obtain ⟨b,mid,w⟩ := x.loop old (x.turns-1) _ _ h (by rw [k]; omega)
  rw [k] at mid w
  obtain ⟨c,last,ok⟩ := x.close old _ _ w (by omega)
  refine ⟨c,⟨_,_,(first.thenDo mid).thenDo last,rfl,?_⟩,ok⟩
  exact (List.append_assoc _ _ _).symm

end Accelerando.Widen.Slice
