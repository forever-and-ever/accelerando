import Accelerando.ISA.AArch64.Panel
import Accelerando.Results.Fold.Horizon
import Accelerando.Schedule.Cascade

namespace Accelerando.Fold.Emit
open AArch64 Words V3

def waves (m : Issue) (n : Nat) :=
  let width := Scalar.slots m
  (List.range ((n+width-1)/width)).map fun t =>
    ((List.range n).drop (t*width)).take width

def reduce (m : Issue) (n : Nat) :=
  Cascade.drain (fun i _ => i) [] (waves m n ++ List.replicate 4 [])

def read : List Nat → List Nat
  | [] => []
  | [i] => [0xf9400000 + i*1024 + i+1]
  | i::j::xs => (0xa9400000 + i*32768 + (j+1)*1024 + i+1)::read xs

def gates (op : Op) (pairs : List (Nat × Nat)) :=
  let base := match op with
    | .sum => 0x8b000000
    | .xor => 0xca000000
  pairs.zipIdx.map fun ((i,j),k) =>
    base + (j+1)*65536 + (i+1)*32 + (if k+1 = pairs.length then 0 else i+1)

def words (m : Issue) (n : Nat) (op : Op) :=
  if n = 1 then [0xf9400000]
  else (waves m n).flatMap read ++ gates op (reduce m n).pairs

def bytes (m : Issue) (n : Nat) (op : Op) :=
  (words m n op).flatMap Panel.le ++ AAPCS64.ret

def depth (m : Issue) (n : Nat) := Nat.log2 (Scalar.demand m n - 1)
def latency (m : Issue) (n : Nat) := depth m n + 1

def pays (m : Issue) (n : Nat) (op : Op) :=
  check m n op (latency m n) false (bytes m n op)

/-- Deadline is the isolated fold height of all the service waves.
    The converse itself only needs the smaller steering-safe tariff. -/
def budget (m : Issue) (n : Nat) :=
  let d := depth m n
  2^d < Scalar.demand m n ∧ 2^d < 16*Cascade.mass (waves m n) ∧
    16*Cascade.mass (waves m n) ≤ 2^(d+1)

instance (m : Issue) (n : Nat) : Decidable (budget m n) := by
  unfold budget; infer_instance

theorem pressure (m : Issue) : ∀ i : Fin 16, budget m (i.val+1) := by
  cases m <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
theorem covers (m : Issue) (op : Op) : ∀ i : Fin 16, pays m (i.val+1) op := by
  cases m <;> cases op <;> decide +kernel

theorem optimal (m : Issue) (op : Op) (n : Nat) (pos : 0 < n) (small : n ≤ 16) :
    Clock.Duel (Scalar.clock m) (Relay.policy m) (Harvest.contract n op)
      (competitors n op small (depth m n)) (program n false (bytes m n op)) (latency m n) := by
  cases n with
  | zero => contradiction
  | succ n =>
    let i : Fin 16 := ⟨n,by omega⟩
    exact raw pos small (pressure m i).1 (covers m op i)

end Accelerando.Fold.Emit
