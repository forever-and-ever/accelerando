import Accelerando.Results.Utf8.Mosaic.Bursts

namespace Accelerando.Utf8.Mosaic
open Joint X86 X86.SysV X86.Vex
open Hot (Caller)

def isolated (v : Stream) (n : Nat) :=
  ∀ i j, i < n → j < n → 128 ≤ (v i).toNat → 128 ≤ (v j).toNat →
    i+96 < j → i+4000 ≤ j

variable {e : Slice.Entry} {v : Stream} {n : Nat}

theorem islands (ok : isolated v n) : Spaced v n 14 := by
  rintro i j ⟨hi,x,xl,xr,sx⟩ ⟨hj,y,yl,yr,sy⟩ diff
  have := ok x y (by omega) (by omega) sx sy (by omega)
  omega

theorem narrow (ok : Legal e) (aligned : Slice.base e%32 = 0) (large : 512 ≤ Slice.size e)
    (size : 1180 ≤ lines e) (air : isolated (content e) (Slice.size e)) :
    Profile e 3 69 := by
  obtain ⟨u,paid⟩ := spaced (wide:=false) (rate:=3) (peak:=69) (islands air)
    (by decide) (by decide) (by decide)
  exact ⟨ok,large,size,false,u,.inl aligned,by decide,paid⟩

theorem anywhere (ok : Legal e) (large : 512 ≤ Slice.size e)
    (size : 1164 ≤ lines e) (air : isolated (content e) (Slice.size e)) :
    Profile e 4 65 := by
  obtain ⟨u,paid⟩ := spaced (wide:=true) (rate:=4) (peak:=65) (islands air)
    (by decide) (by decide) (by decide)
  exact ⟨ok,large,size,true,u,.inr rfl,by decide,paid⟩

/- A literal non-ASCII inhabitant, including its unaligned ABI.
    Per 4 KiB: 48 copies of U+00E9 and 4000 spaces. -/
namespace Example

def page (i : Nat) : Byte :=
  if i%4096 < 96 then if i%2 = 0 then 0xc3 else 0xa9 else 32

def field : Slice.Entry :=
  ⟨⟨(fun r => if r = 7 then 65549 else if r = 6 then 131072 else if r = 4 then 32776 else 0),
    fun _ _ => 0,4096,8192,false,false,true,0,0⟩,fun i => page (i-65549)⟩

theorem text : content field = page := by
  funext j
  have start : Slice.base field = 65549 := by decide +kernel
  rw [content,start]
  simp only [field,Nat.add_sub_cancel_left]

private theorem stream (i m : Nat) (even : i%2 = 0) :
    Valid (Stencil.block (2*m) fun j => page (i+j)) := by
  induction m generalizing i with
  | zero => simpa [Stencil.block] using Valid.empty
  | succ m ih =>
    have rest := ih (i+2) (by omega)
    have cons (x : Stream) (k : Nat) : Stencil.block (k+1) x =
        x 0 :: Stencil.block k (fun j => x (j+1)) := by
      unfold Stencil.block
      rw [List.ofFn_succ]
      rfl
    rw [Nat.mul_succ,cons,cons,Nat.add_zero]
    have eq : (fun j => page (i+(j+1+1))) = fun j => page (i+2+j) := by
      funext j;congr 1;omega
    rw [eq]
    by_cases lead : i%4096 < 96
    · rw [show page i = 0xc3 by simp [page,lead,even],
          show page (i+1) = 0xa9 by
            rw [page,if_pos (by omega),if_neg (by omega)]]
      exact .two (by decide) (by decide) (by unfold Tail;decide) rest
    rw [show page i = 32 by rw [page,if_neg lead],
      show page (i+1) = 32 by rw [page,if_neg (by omega)]]
    exact .one (by decide) (.one (by decide) rest)

theorem pageValid (m : Nat) : Valid (Stencil.block (2*m) page) := by
  simpa only [Nat.zero_add] using stream 0 m rfl

theorem accepted : Accept field := by
  unfold Accept answer
  rw [if_pos]
  change Valid (Stencil.block 131072 (content field))
  rw [text]
  exact pageValid 65536

theorem scattered : isolated (content field) (Slice.size field) := by
  rw [text]
  intro i j _ _ x y apart
  have marked {a : Nat} (h : 128 ≤ (page a).toNat) : a%4096 < 96 := by
    apply Classical.byContradiction
    intro plain
    rw [page,if_neg plain] at h
    exact (by decide : ¬ 128 ≤ (32 : Byte).toNat) h
  have := marked x
  have := marked y
  omega

def source : Spool := ⟨⟨fun i => 12+i*4,fun i => by rw [Nat.succ_mul];omega⟩,179⟩
def batch : Caller := fun _ => field

theorem feasible : Profile field 4 65 :=
  anywhere (by
    change abi.ready field.regs ∧ Slice.legal field
    unfold abi Slice.legal Slice.separate
    dsimp only
    decide +kernel) (by decide +kernel) (by decide +kernel) scattered

theorem keepsPace :
    Slope (Witness source batch) (Rival source batch) 8196 1 450 0 := by
  have ok : Supply source 4 65 :=
    ⟨by decide,fun _ => rfl,by decide +kernel,by decide +kernel⟩
  exact optimal (q:=2049) ok (fun _ => feasible) (fun _ => by exact
    (by decide +kernel : lines field = 2049)) (fun _ => accepted)

end Example
end Accelerando.Utf8.Mosaic
