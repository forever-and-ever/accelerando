import Accelerando.Results.Utf8.Entry

namespace Accelerando.Utf8
open ISA X86 X86.Vex X86.SysV

def fire (a : Nat) : List Event :=
  ⟨.hint {base := 1},.fetch a⟩ :: code [.add 1 64,.cmp 1 8,Text.advance]

def prefetch (a : Nat) : Nat → List Event
  | 0 => []
  | n+1 => fire a ++ prefetch (a+64) n

def prelude (p n : Nat) := code [Text.size,Text.skip] ++
  if n < 1600 then [] else code Text.seed ++ prefetch p 25

namespace Buffer
variable {e : Slice.Entry} {d : Buffer e} {s : Vex.State}

private theorem loop {n : Nat} (count : 0 < n)
    (ready : d.Ready s) {a z : Nat} (lo : d.ptr ≤ a)
    (now : gpr s.cpu 1 = a) (endAt : gpr s.cpu 8 = z) (remaining : a + 64*n = z)
    (within : z ≤ d.ptr+d.n) :
    ∃ t, Path e 18 s (prefetch a n) 22 t ∧ d.Ready t := by
  induction n generalizing s a with
  | zero => omega
  | succ n ih =>
    let t := act s Text.warm
    have fits := d.fits
    rw [Nat.mul_succ] at remaining
    have ok : Safe e s Text.warm := by
      refine ⟨?_,trivial,trivial,trivial⟩
      exact d.read (a:={base := 1}) (s:=s) (Nat.zero_le _) now lo (by omega)
    have moved : gpr t.cpu 1 = a+64 := plus now (by omega)
    have stop : gpr t.cpu 8 = z := endAt
    have covered : d.Ready t :=
      ⟨ready.same,ready.origin,ready.count,ready.zero,ready.clean⟩
    have jump : (if Cond.below.holds t.cpu then 18 else 22) =
        (if n = 0 then 22 else 18) := by
      change (if (some (decide (gpr t.cpu 1 < gpr t.cpu 8))).getD false then 18 else 22) = _
      simp only [Option.getD_some,decide_eq_true_eq,moved,stop]
      split <;> split <;> omega
    have walk : Path e 18 s (fire a) (if n = 0 then 22 else 18) t := by
      have fixed : trace s Text.warm =
          ⟨.hint {base := 1},.fetch a⟩ :: code [.add 1 64,.cmp 1 8] := by
        rw [← now]; rfl
      have path := line (pc:=18) (by decide) ok
      rw [fixed] at path
      exact path.link (jumpTo (pc:=21) (cc:=.below) (wide:=false)
        (dst:=18) (by decide) (s:=t) rfl jump)
    rw [prefetch]
    by_cases last : n = 0
    · rw [if_pos last] at walk
      rw [last,prefetch,List.append_nil]
      exact ⟨_,walk,covered⟩
    rw [if_neg last] at walk
    obtain ⟨u,rest,out⟩ := ih (by omega) covered (by omega) moved stop (by omega)
    exact ⟨u,walk.link rest,out⟩

theorem prime (ready : d.Ready s) :
    ∃ t, Path e 14 s (prelude d.ptr d.n) 22 t ∧ d.Ready t := by
  let r := act s [Text.size]
  have test : Path e 14 s (code [Text.size,Text.skip]) (if d.n < 1600 then 22 else 16) r := by
    have p := line (pc:=14) (ops:=[Text.size]) (s:=s) (e:=e) (by decide)
      ⟨trivial,trivial⟩
    refine p.link (jumpTo (pc:=15) (cc:=.below) (wide:=false)
      (dst:=22) (by decide) (s:=r) rfl ?_)
    change (if (some (decide (gpr s.cpu 6 < 1600))).getD false then 22 else 16) = _
    simp [ready.count]
  unfold prelude
  split
  · next small =>
    rw [if_pos small] at test
    rw [List.append_nil]
    exact ⟨r,test,ready.same,ready.origin,ready.count,ready.zero,ready.clean⟩
  next large =>
    rw [if_neg large] at test
    let t := act r Text.seed
    have endAt : gpr t.cpu 8 = d.ptr+1600 := by
      change (BitVec.ofNat 64 (gpr s.cpu 7 + 1600)).toNat = _
      rw [ready.origin,exactWord (by have := d.fits; omega)]
    have start : Safe e r Text.seed := by
      refine ⟨trivial,⟨Nat.zero_le _,?_⟩,trivial⟩
      change gpr s.cpu 7 + 1600 < 2^64
      have := d.fits; rw [ready.origin]; omega
    have keep : d.Ready t := ⟨ready.same,ready.origin,ready.count,ready.zero,ready.clean⟩
    obtain ⟨u,walk,out⟩ := loop (n:=25) (by decide) keep
      (Nat.le_refl _) ready.origin endAt rfl (by omega)
    have setup : Path e 16 r (code Text.seed) 18 t := line (pc:=16) (by decide) start
    exact ⟨u,test.link (setup.link walk),out⟩

end Buffer
end Accelerando.Utf8
