import Accelerando.Specs.Scan

namespace Accelerando.Sieve

def count (p n : Nat) := (p%16+n+15)/16

structure Slice where
  p : Nat
  n : Nat
  large : 176 ≤ count p n
  bounded : n ≤ 2^63 - 1
  valid : p+n < 2^64

namespace Slice
variable (s : Slice)

def sectors := count s.p s.n
def head := 16 - s.p%16
def turns := (s.sectors-8)/12
def rest := (s.sectors-8)%12
def last := 1 + (s.p+s.n-1)%16
def cursor := s.p + s.head + 96
def terminal := s.cursor + 192*s.turns + 16*s.rest
def tail := 16*s.rest + s.last - 1

theorem full : 14 ≤ s.turns := by
  have : 176 ≤ s.sectors := s.large
  unfold turns
  omega

theorem small : s.rest < 12 := Nat.mod_lt _ (by decide)

theorem shape : s.sectors = 8+12*s.turns+s.rest := by
  have : 176 ≤ s.sectors := s.large
  unfold rest turns
  omega

theorem positive : 0 < s.head ∧ s.head ≤ 16 ∧ 0 < s.last ∧ s.last ≤ 16 := by
  unfold head last
  omega

theorem residue : s.tail < 192 ∧ s.tail/16 = s.rest ∧ s.tail%16+1 = s.last := by
  have := s.positive
  have := s.small
  unfold tail
  omega

theorem layout : s.n = s.head + 96 + 192*s.turns + 16*s.rest + s.last := by
  have := s.shape
  unfold head last
  unfold sectors count at this
  omega

theorem extent : s.terminal + s.last = s.p+s.n := by
  unfold terminal cursor
  have := s.layout
  omega

theorem charged : (Accelerando.sectors 16 s.p s.n).length = s.sectors := by
  have := s.large
  unfold count at this
  simp only [Accelerando.sectors,List.length_range',sectors,count]
  rw [if_neg (by omega)]
  omega

end Slice
end Accelerando.Sieve
