import Accelerando.ISA.AArch64.Ink

namespace Accelerando.AArch64.Stencil
open AAPCS64

def vectorScratch (i : Nat) := i < 8 || 16 ≤ i

def Insn.scratch : Insn → Bool
  | .align d _ | .nibble d _ | .high d _ | .plus d .. | .minus d ..
  | .add d .. | .sub d .. | .subs d .. | .zero d | .orX d .. => d ≤ 17
  | .ldp d e .. => d ≤ 17 && e ≤ 17
  | .orV d .. | .ld1b d .. | .ldr d .. => vectorScratch d
  | _ => true

/-- Includes LR, because this witness never needs to spill or
    temporarily borrow it. This is not a restriction on rivals. -/
structure Keeps (s t : File) : Prop where
  x : ∀ i, 19 ≤ i → t.x i = s.x i
  v : ∀ i, 8 ≤ i → i < 16 → t.v i = s.v i

variable {s t : File} {m : Memory} {path image : List Insn} {p n pc last : Nat}

theorem Insn.saves {i : Insn} (ok : i.scratch) : Keeps s (step m s i) := by
  constructor
  · intro r lo
    cases i <;> simp [scratch,step,File.setX,File.setV,File.setP] at ok ⊢
    all_goals repeat' first | rfl | omega | split
  intro r lo hi
  cases i <;> simp [scratch,vectorScratch,step,File.setX,File.setV,File.setP] at ok ⊢
  all_goals repeat' first | rfl | omega | split

theorem Path.keeps (h : Path image m p n pc s path last t) (ok : image.all Insn.scratch) :
    Keeps s t := by
  have valid (i : Insn) (h : i ∈ image) (a : File) : Keeps a (step m a i) :=
    Insn.saves (List.all_eq_true.mp ok i h)
  exact ⟨fun j lo => h.frame (fun r => r.x j) (fun i hi a => (valid i hi a).x j lo),
    fun j lo hi => h.frame (fun r => r.v j) (fun i hi' a => (valid i hi' a).v j lo hi)⟩

theorem Keeps.restores {r : Registers} (keep : Keeps (initial r) t) :
    abi.observe (returned r t) = abi.expect r := by
  have link : t.x 30 = r.x 30 := keep.x 30 (by decide)
  have xs : (fun i : Fin 11 => t.x (19+i.val)) = fun i => r.x (19+i.val) :=
    funext fun i => keep.x _ (by omega)
  have vs : (fun i : Fin 8 => t.v (8+i.val)) = fun i => r.v (8+i.val) :=
    funext fun i => keep.v _ (by omega) (by omega)
  simp only [abi,view,returned,link,xs]
  congr 1
  exact funext fun i => funext fun j => congrFun (congrFun vs i) j.val

theorem Runs.restores {r : Registers} (h : Runs image m p n (initial r) path t)
    (ok : image.all Insn.scratch) : abi.observe (returned r t) = abi.expect r := by
  obtain ⟨_,_,ran,_⟩ := h
  exact (Path.keeps ran ok).restores

end Accelerando.AArch64.Stencil
