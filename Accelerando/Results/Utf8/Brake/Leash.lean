import Accelerando.Models.Zen2.Reorder
import Accelerando.Results.Utf8.Brake.Count
import Accelerando.Results.Utf8.Brake.Rates

namespace Accelerando.Utf8.Brake.Fence
open Joint Joint.Scoreboard Zen2 X86.Vex
open Dual (pairs fork)
open Brake.Squash (front predicted)

set_option maxRecDepth 4096

abbrev request (b : Nat) := Caption.asks (Weir.caption b)
abbrev load (b : Nat) := Caption.uses (Weir.caption b)

/-- All full scans with these explicit service and reorder constraints,
    including calendars other than the certified one. -/
abbrev Timed (tr : List Event) (b q entries transit deadline : Nat) :=
  Leash tr (· < q) (request b) (load b) entries transit deadline

private def mark (e : Event) := match e.touch with
  | .fetch a => some a
  | _ => none

private def hints (es : List Event) := es.filterMap mark

private theorem append (xs ys : List Event) : hints (xs ++ ys) = hints xs ++ hints ys :=
  List.filterMap_append

private theorem silent (ops : List Op) : hints (code ops) = [] := by
  induction ops with
  | nil => rfl
  | cons a ops ih => exact ih

private theorem touch {b j : Nat} {e : Event} (req : request b e j)
    {xs : List Event} (mem : e ∈ xs) : ∃ a ∈ hints xs, a/64-b = j := by
  change Weir.observe b e.touch = .request j at req
  cases eq : e.touch <;> simp [eq,Weir.observe] at req
  exact ⟨_,List.mem_filterMap.mpr ⟨e,mem,by simp [mark,eq]⟩,req⟩

variable (z : Pitch) {q i j r b h a u v : Nat}

private theorem firstHints (b q u : Nat) :
    hints (front z b q u) =
    hints (Dual.exposed (b*64) (Dual.seam (q*64)) 0 (z.lead+1)) ++
      hints (turns z (b*64) (q*64) 0 u) := by
  simp only [front,Dual.start,append,silent,List.nil_append,List.append_nil]
  rw [show hints (group (b*64) 0 Dual.head) = [] by rfl,List.append_nil]

private theorem warm {m : Nat} (big : 512 ≤ q) (endAt : i+m ≤ z.lead+1)
    (mem : a ∈ hints (Dual.exposed (b*64) (Dual.seam (q*64)) i m)) :
    a/64-b ≤ z.lead ∨ fork q ≤ a/64-b+1 := by
  induction m generalizing i with
  | zero => contradiction
  | succ m ih =>
    change a ∈ (b*64+64*i) :: (b*64+Dual.seam (q*64)+64*i-64) ::
      hints (Dual.exposed (b*64) (Dual.seam (q*64)) (i+1) m) at mem
    rcases List.mem_cons.mp mem with rfl|more
    · omega
    rcases List.mem_cons.mp more with rfl|more
    · rw [Dual.middle big]; omega
    exact ih (by omega) more

private theorem addresses (p n i : Nat) :
    hints (record z p n i) =
      [p+Dual.low i+(Dual.ahead n i z-Dual.low i),
       p+Dual.high n i+(Dual.next n i z-Dual.high n i)] := by rfl

private theorem region (big : 512 ≤ q) (left : i+r+z.lead < pairs q)
    (mem : a ∈ hints (turns z (b*64) (q*64) i r)) :
    a/64-b ≤ i+r+z.lead ∨ fork q ≤ a/64-b+1 := by
  induction r generalizing i with
  | zero => contradiction
  | succ r ih =>
    rw [turns,append] at mem
    rcases List.mem_append.mp mem with here|more
    · have early : i+z.lead < Dual.depth (q*64) := by rw [Dual.count big]; omega
      simp only [addresses,Dual.ahead,Dual.next,Dual.lead,if_pos early,Dual.low,Dual.high,
        Dual.middle big,List.mem_cons,List.not_mem_nil,or_false] at here
      omega
    simpa only [show i+1+r = i+r.succ by omega] using ih (i:=i+1) (by omega) more

private theorem segment (_big : 512 ≤ q) (lt : u < pairs q) :
    ∃ xs, predicted z b q = front z b q u ++ (record z (b*64) (q*64) u ++ xs) := by
  have eq : pairs q = u+(pairs q-u-1+1) := by omega
  refine ⟨turns z (b*64) (q*64) (u+1) (pairs q-u-1) ++ finish z (b*64) (q*64) (pairs q),?_⟩
  change front z b q (pairs q) ++ _ = _
  rw [congrArg (front z b q) eq,Squash.splice,turns]
  simp only [List.append_assoc]

theorem earliest (big : 512 ≤ q) (left : u+z.lead+2 < fork q)
    {e : Event} (atH : (predicted z b q)[h]? = some e) (hint : request b e (u+z.lead+1)) :
    (front z b q u).length+25 ≤ h := by
  have := Dual.split big
  obtain ⟨xs,row⟩ := segment z (b:=b) big (u:=u) (by omega)
  rw [row] at atH
  by_cases before : h < (front z b q u).length
  · rw [List.getElem?_append_left before] at atH
    obtain ⟨a,mem,eq⟩ := touch hint (List.mem_of_getElem? atH)
    rw [firstHints] at mem
    have : a/64-b ≤ u+z.lead ∨ fork q ≤ a/64-b+1 := by
      rcases List.mem_append.mp mem with w|r
      · have := warm z big (by omega) w; omega
      simpa using region z big (by omega) r
    omega
  rw [List.getElem?_append_right (by omega)] at atH
  apply Nat.le_of_not_gt
  intro lt
  have len : (record z (b*64) (q*64) u).length = 73 := by rfl
  rw [List.getElem?_append_left (by omega)] at atH
  have quiet : hints ((record z (b*64) (q*64) u).take 25) = [] := by rfl
  obtain ⟨a,mem,_⟩ := touch hint (List.mem_of_getElem? (show
      ((record z (b*64) (q*64) u).take 25)[h-(front z b q u).length]? = some e by
    rw [List.getElem?_take,if_pos (by omega),atH]))
  rw [quiet] at mem
  contradiction

theorem splitRead (big : 512 ≤ q) (lt : i < pairs q) :
    ∃ e, (predicted z b q)[(front z b q i).length+3]? = some e ∧ load b e (1+i) 7 := by
  obtain ⟨xs,row⟩ := segment z (b:=b) big lt
  rw [row,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (show 3 < (record z (b*64) (q*64) i).length by
      change 3 < 73; decide)]
  let a := b*64+Dual.low i-1
  refine ⟨⟨.memory .band 7 14 {base := 7,disp := -1},.read a⟩,rfl,[i,i+1],?_,?_,?_⟩
  · change Weir.observe b (.read a) = _
    rw [Weir.observe,if_neg (by unfold a Dual.low; omega),show a/64-b = i by unfold a Dual.low; omega]
  · simp [Nat.add_comm]
  change 7 = (Weir.read (Weir.splitAt (.read a))).duration
  rw [show Weir.splitAt (.read a) = true by simp [Weir.splitAt]; unfold a Dual.low; omega]
  rfl

variable {E d τ t : Nat}

theorem link (big : 512 ≤ q) (room : E ≤ 73*d+22)
    (below : 1+i+(z.lead+d)+1 < fork q) :
    Leash.Link (predicted z b q) (request b) (load b) E 7 (1+i) (1+i+(z.lead+d)) := by
  have := Dual.split big
  obtain ⟨e,atI,read⟩ := splitRead z (b:=b) big (i:=i) (by omega)
  refine ⟨_,_,atI,read,?_⟩
  intro h a pos req
  rw [show 1+i+(z.lead+d) = i+d+z.lead+1 by omega] at req
  have key := earliest z big (by omega) pos req
  unfold front at key ⊢
  rw [List.length_append,steps] at key ⊢
  omega

theorem horizon (big : 512 ≤ q) (room : E ≤ 73*d+22)
    (run : Timed (predicted z b q) b q E τ t) :
    (fork q-3)/(z.lead+d)*(τ+8)+τ ≤ t := by
  have := Dual.split big
  have span := Nat.mul_div_le (fork q-3) (z.lead+d)
  apply Leash.chain run (fun i => 1+(z.lead+d)*i) (δ:=7)
  · intro i le
    have := Nat.mul_le_mul_left (z.lead+d) le
    omega
  intro i hi
  have := Nat.mul_le_mul_left (z.lead+d) hi
  rw [Nat.mul_succ] at this ⊢
  rw [← Nat.add_assoc]
  exact link z big room (by omega)

theorem short (big : 4096 ≤ q)
    (run : Timed (predicted .h12 b q) b q 150 320 t) :
    11*((q+52)*10) < 10*t := by
  have := horizon .h12 (by omega) (d:=2) (by decide) run
  rw [show Pitch.h12.lead = 12 by rfl] at this
  unfold fork pairs at this
  omega

theorem wider (big : 4096 ≤ q)
    (run : Timed (predicted .h12 b q) b q 224 320 t) :
    21*((q+52)*10) < 20*t := by
  have := horizon .h12 (by omega) (d:=3) (by decide) run
  rw [show Pitch.h12.lead = 12 by rfl] at this
  unfold fork pairs at this
  omega

end Accelerando.Utf8.Brake.Fence
