import Accelerando.Specs.Bitset
import Accelerando.ISA.AArch64.Tile

namespace Accelerando.Bitset
open AArch64

export AArch64.Tile (Entry base patch patched finish caller)

abbrev input : Entry → Input := Tile.input
abbrev contract := Tile.contract difference
abbrev extract : Entry → Cell → Byte := Tile.extract

def start (x : Input) : Entry :=
  ⟨caller,patch 69632 (fun j => x (false,j))
    (patch 73728 (fun j => x (true,j)) (fun _ => 0xaa))⟩

theorem inputs (x : Input) : input (start x) = x := by
  funext k
  obtain ⟨b,j⟩ := k
  have one : base caller 1 = 69632 := by decide
  have two : base caller 2 = 73728 := by decide
  cases b <;> simp [input,Tile.input,start,one,two,patched]
  rw [patch,dif_neg (by omega),patched]

def experiment : Experiment contract difference where
  start := start
  legal x := by
    change (caller.sp.toNat % 16 = 0 ∧ caller.nep = false) ∧ Tile.spans 32 caller
    unfold Tile.spans Tile.separate
    decide +kernel
  extract := extract
  result := by
    intro x t post
    have mem := post.2
    change t.data = patch 65536 (difference (input (start x))) _ at mem
    rw [inputs] at mem
    funext j
    exact (congrFun mem _).trans (patched _ _ _ j)

theorem initial (x : Input) (j : Cell) : experiment.extract (experiment.start x) j = 0xaa := by
  simp only [experiment,extract,Tile.extract,start]
  rw [patch,dif_neg (by omega),patch,dif_neg (by omega)]

end Accelerando.Bitset
