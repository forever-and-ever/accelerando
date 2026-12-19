import Accelerando.ISA.AArch64.Calling

namespace Accelerando.AArch64.Pairwise
open AAPCS64

/-- Fixed register forms only. RET X30 must be the last instruction. -/
inductive Insn where
  | load0 | load1 | uabd | uaddlp | uadalp | uaddlv | fmov
  deriving DecidableEq

def decode : List Nat → Option (List Insn)
  | [0xc0,0x03,0x5f,0xd6] => some []
  | 0x00::0x70::0xc1::0x4c::xs => (decode xs).map (.load0 :: ·)
  | 0x41::0x70::0xc3::0x4c::xs => (decode xs).map (.load1 :: ·)
  | 0x00::0x74::0x21::0x6e::xs => (decode xs).map (.uabd :: ·)
  | 0x02::0x28::0x20::0x6e::xs => (decode xs).map (.uaddlp :: ·)
  | 0x02::0x68::0x20::0x6e::xs => (decode xs).map (.uadalp :: ·)
  | 0x40::0x38::0x70::0x6e::xs => (decode xs).map (.uaddlv :: ·)
  | 0x00::0x00::0x26::0x1e::xs => (decode xs).map (.fmov :: ·)
  | _ => none

abbrev Bytes := Fin 16 → Nat
abbrev Halves := Fin 8 → Nat

structure State where
  x0 : Word
  x2 : Word
  v0 : Bytes
  v1 : Bytes
  v2 : Halves
  loads : List Nat

def enter (r : Registers) : State :=
  ⟨r.x 0, r.x 2, fun j => (r.v 0 j).toNat, fun j => (r.v 1 j).toNat,
   fun j => (r.v 2 (2*j.val)).toNat + 256 * (r.v 2 (2*j.val+1)).toNat, []⟩

def lo (j : Fin 8) : Fin 16 := ⟨2*j.val,by omega⟩
def hi (j : Fin 8) : Fin 16 := ⟨2*j.val+1,by omega⟩

def update (a : Halves) (v : Bytes) : Halves :=
  fun i => (a i + (v (lo i) + v (hi i))) % 65536

def reduce (a : Halves) := ((List.finRange 8).map a).sum
def scalar (n : Nat) : Bytes := fun i => if i.val < 4 then n / (256 ^ i.val) % 256 else 0
def low (v : Bytes) := v 0 + v 1 * 256 + v 2 * 65536 + v 3 * 16777216

theorem low_scalar (n : Nat) : low (scalar n) = n % 2^32 := by
  change n / 1 % 256 + n / 256 % 256 * 256 + n / 65536 % 256 * 65536 +
    n / 16777216 % 256 * 16777216 = _
  have digit (i : Nat) := Nat.mod_add_div (n / i) 256
  have a := digit 256
  have b := digit 65536
  have c := digit 16777216
  simp [Nat.div_div_eq_div_mul] at a b c ⊢
  omega

def advance (r : Registers) (mem : Memory) (s : State) : Insn → State
  | .load0 => {s with
    v0 := fun j => (mem (s.x0.toNat + j.val)).toNat
    x0 := s.x0 + r.x 1
    loads := s.loads ++ [s.x0.toNat]}
  | .load1 => {s with
    v1 := fun j => (mem (s.x2.toNat + j.val)).toNat
    x2 := s.x2 + r.x 3
    loads := s.loads ++ [s.x2.toNat]}
  | .uabd => {s with v0 := fun j => (s.v0 j - s.v1 j) + (s.v1 j - s.v0 j)}
  | .uaddlp => {s with v2 := update (fun _ => 0) s.v0}
  | .uadalp => {s with v2 := update s.v2 s.v0}
  | .uaddlv => {s with v0 := scalar (reduce s.v2)}
  | .fmov => {s with x0 := BitVec.ofNat 64 (low s.v0)}

/-- Project V0..2 out of the exit observation. -/
def leave (r : Registers) (s : State) :=
  resume {r with x := fun i => if i = 0 then s.x0 else if i = 2 then s.x2 else r.x i}

end Accelerando.AArch64.Pairwise
