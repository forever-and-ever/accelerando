import Accelerando.Results.Sieve.Turn

namespace Accelerando.Sieve
open AArch64.Stencil
open AArch64 (Memory)

def keep (r i : Nat) := r / 2^(i-4) % 2 == 1
def picked (r i n : Nat) := if keep r i then 16*n else 0

def Part (m : Memory) (p n pc size : Nat) (code : List Insn) :=
  ∀ s : File, p ≤ s.num 5 → s.num 5+16*size ≤ p+n → s.num 5%16 = 0 →
    let t := execute m s code
    Path image m p n pc s code (pc+code.length) t ∧
      t.num 1 = s.num 1 ∧ (size ≠ 1 → t.num 5 = s.num 5+16*size) ∧
      (Intact t ↔ Intact s ∧ Good m (s.num 5) (16*size))

variable {m : Memory} {p n pc r i j size : Nat} {code : List Insn}

theorem select (s : File) (start : image[pc]? = some (testBit i code))
    (block : Part m p n (pc+1) size code)
    (bit : s.num 1 / 2^i % 2 = r / 2^(i-4) % 2)
    (lo : p ≤ s.num 5) (hi : s.num 5 + picked r i size ≤ p+n)
    (aligned : s.num 5%16 = 0) :
    ∃ t, Path image m p n pc s (testBit i code :: if keep r i then code else [])
       (pc+1+code.length) t ∧ t.num 1 = s.num 1 ∧
      (size ≠ 1 → t.num 5 = s.num 5+picked r i size) ∧
      (Intact t ↔ Intact s ∧ Good m (s.num 5) (picked r i size)) := by
  have jump := Path.one (mem := m) (p := p) (n := n) (s := s) start (by simp [testBit]) trivial
  simp only [testBit,Insn.next,bit,step] at jump
  by_cases ok : keep r i = true
  · have h : r / 2^(i-4) % 2 = 1 := beq_iff_eq.mp ok
    rw [h,if_neg (by decide)] at jump
    rw [if_pos ok,picked,if_pos ok]
    rw [picked,if_pos ok] at hi
    obtain ⟨ran,facts⟩ := block s lo hi aligned
    refine ⟨_,?_,facts⟩
    exact jump.thenDo ran
  have h : r / 2^(i-4) % 2 = 0 := by
    unfold keep at ok
    simp at ok
    omega
  rw [h,if_pos rfl] at jump
  rw [if_neg ok,picked,if_neg ok]
  refine ⟨s,?_,rfl,fun _ => rfl,by simp [Good]⟩
  rw [Nat.add_assoc]
  exact jump

set_option maxRecDepth 4096
set_option maxHeartbeats 3800000

private theorem group_ok (m : Memory) (p n : Nat) (wrap : p+n < 2^64) :
    Part m p n 56 8 eight ∧ Part m p n 74 4 four ∧
      Part m p n 84 2 two ∧ Part m p n 90 1 one := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro s lo hi aligned
    refine ⟨Linear.run (by decide +kernel) ?_,?_,?_,?_⟩
  all_goals
    simp [eight,four,two,one,group,Intact,execute,Safe,reader,ISA.Cursor.Safe,permits,step,File.num,
      File.setV,File.setX,List.range_succ,combine,clean_load _ _ 16 (by decide),
      eightfold,fourfold,twice,Nat.add_assoc]
  all_goals
    first
    | unfold inside; simp only [File.num] at hi lo aligned; solve | repeat' first | omega | constructor
    | simp only [File.num] at hi; omega
    | grind only

theorem tailPath (m : Memory) (p n : Nat) (wrap : p+n < 2^64)
    (s : File) (lo : p ≤ s.num 5) (hi : s.num 5 + 16*r ≤ p+n) (aligned : s.num 5%16 = 0)
    (residue : s.num 1/16 = r) (small : r < 12) :
    ∃ t, Path image m p n 55 s
      ((testBit 7 eight :: if keep r 7 then eight else []) ++
       (testBit 6 four :: if keep r 6 then four else []) ++
       (testBit 5 two :: if keep r 5 then two else []) ++
       (testBit 4 one :: if keep r 4 then one else [])) 92 t ∧
      (Intact t ↔ Intact s ∧ Good m (s.num 5) (16*r)) := by
  obtain ⟨a,b,c,d⟩ := group_ok m p n wrap
  have mass : picked r 7 8 + picked r 6 4 + picked r 5 2 + picked r 4 1 = 16*r := by
    exact (show ∀ x : Fin 12,
      picked x 7 8 + picked x 6 4 + picked x 5 2 + picked x 4 1 = 16*x.val
      by decide +kernel) ⟨r,small⟩
  have aligned' (k j : Nat) : picked r k j % 16 = 0 := by unfold picked; split <;> omega
  have := aligned' 7 8
  have := aligned' 6 4
  have := aligned' 5 2
  obtain ⟨s1,h1,v1,p1,e1⟩ := select (pc := 55) (i := 7) (r := r) s (by decide +kernel)
    a (by omega) lo (by omega) aligned
  specialize p1 (by decide)
  obtain ⟨s2,h2,v2,p2,e2⟩ := select (pc := 73) (i := 6) (r := r) s1 (by decide +kernel)
    b (by omega) (by omega) (by omega) (by omega)
  specialize p2 (by decide)
  obtain ⟨s3,h3,v3,p3,e3⟩ := select (pc := 83) (i := 5) (r := r) s2 (by decide +kernel)
    c (by omega) (by omega) (by omega) (by omega)
  specialize p3 (by decide)
  obtain ⟨s4,h4,_,_,e4⟩ := select (pc := 89) (i := 4) (r := r) s3 (by decide +kernel)
    d (by omega) (by omega) (by omega) (by omega)
  refine ⟨s4,((h1.thenDo h2).thenDo h3).thenDo h4,?_⟩
  rw [e4,e3,e2,e1,p3,p2,p1,← mass,chop,chop,chop]
  simp only [and_assoc,Nat.add_assoc]

end Accelerando.Sieve
