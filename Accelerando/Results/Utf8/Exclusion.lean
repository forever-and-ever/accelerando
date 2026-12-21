import Accelerando.Bounds.Fresh
import Accelerando.Results.Utf8.Traffic

namespace Accelerando.Utf8.Fresh
open Joint

abbrev Data := Nat → Byte
abbrev Stream := Nat → Data

/-- Both bases and lengths here count whole lines. -/
def line (b : Nat → Nat) (i : Nat) (x : Data) (j : Nat) := sector 64 x (b i + j)

def result (b w : Nat → Nat) (i : Nat) := answer (b i*64) (w i*64)

def Challenge (p : Pool) (r b w : Nat → Nat) (x : Stream) :=
  p.Rival r (line b) (result b w) x

variable {b w r : Nat → Nat} {p : Pool} {x : Stream} {n d : Nat}

/-- Buying all and only the input lines suffices, on invalid inputs too. -/
theorem enough (b w : Nat → Nat) (x : Stream) (n : Nat) :
    Pool.Replays (line b) (result b w) x n (Pool.active w n) := by
  intro y same i hi
  have bytes : (fun j : Fin (w i*64) => x i (b i*64+j.val)) =
      (fun j : Fin (w i*64) => y i (b i*64+j.val)) := by
    funext j
    have m := j.isLt
    have h := congrFun (same (i,j.val/64) ⟨hi,by dsimp; omega⟩)
      (⟨j.val%64,by omega⟩ : Fin 64)
    simpa only [line,sector,Nat.add_mul,Nat.add_assoc,Nat.mul_comm (j.val/64),Nat.div_add_mod]
      using h
  unfold result answer Stencil.block
  rw [show (fun j : Fin (w i*64) => (fun k => x i (b i*64+k)) j.val) = _ from bytes]

theorem forced (yes : ∀ i, i < n → result b w i (x i) = 1)
    (sorted : ∀ i j, i ≤ j → r i ≤ r j) (run : Challenge p r b w x n d) :
    p.frontier r w n ≤ d*p.channels := by
  refine Pool.Rival.floor run sorted (fun _ j => j) (fun _ _ _ h => h) ?_
  intro i hi j hj
  let proof := basis (w:=64) (base:=b i*64) (n:=w i*64) (m:=x i) (by decide) (yes i hi)
  have mem : b i+j ∈ proof.keys := by
    apply (mem_sectors (w:=64) (n:=w i*64) (base:=b i*64) (by decide) _).mpr
    exact ⟨⟨j*64,by omega⟩,by dsimp; omega⟩
  obtain ⟨y,keep,change⟩ := proof.essential _ mem
  exact ⟨y,fun k ne => keep (b i+k) (by omega),change⟩

end Accelerando.Utf8.Fresh
