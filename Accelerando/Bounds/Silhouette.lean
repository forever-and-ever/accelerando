import Accelerando.Core.Rice
import Accelerando.Bounds.Bands
import Accelerando.Bounds.Census

namespace Accelerando
namespace Silhouette
variable {f g : Nat → Nat} {b : Nat}

def Shortens (f : Nat → Nat) := ∀ ⦃i j⦄, i ≤ j → f j ≤ f i

def clip (b : Nat) (f : Nat → Nat) (i : Nat) := if i < b then f i else 0
def drop (b : Nat) (f : Nat → Nat) (i : Nat) := clip b f i - clip b f (i+1)

theorem edge (s : Shortens f) (b i : Nat) :
    drop b f i + clip b f (i+1) = clip b f i := by
  rw [drop,Nat.sub_add_cancel]
  have := s (Nat.le_succ i)
  unfold clip; split <;> split <;> omega

theorem cost (s : Shortens f) (b) :
    demand (fun i => drop b f i*(i+1)) (List.range b) ≤ demand f (List.range b) := by
  have pay (k) : demand (fun i => drop b f i*(i+1)) (List.range k) + clip b f k*k =
      demand (clip b f) (List.range k) := by
    induction k with
    | zero => simp [demand]
    | succ k ih =>
      have next := congrArg (· * (k+1)) (edge s b k)
      rw [Nat.add_mul,Nat.mul_succ (clip b f k)] at next
      rw [List.range_succ,demand_append,demand_append]
      simp only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at ih ⊢
      omega
  have cut := pay b
  have mono : demand (clip b f) (List.range b) ≤ demand f (List.range b) :=
    demand_mono (fun i hi => by rw [clip,if_pos (List.mem_range.mp hi)];exact Nat.le_refl _)
  omega

def encode (b : Nat) (f : Nat → Nat) := Rice.pack b (drop b f) (List.range b)

theorem decode (s : Shortens f) (t : Shortens g) (same : encode b f = encode b g) :
    ∀ i < b, f i = g i := by
  have recover (n i) (limit : b ≤ i+n) : clip b f i = clip b g i := by
    induction n generalizing i with
    | zero => simp [clip,show ¬i < b by omega]
    | succ n ih =>
      by_cases used : i < b
      · have := ih (i+1) (by omega)
        have := Rice.injective same i (List.mem_range.mpr used)
        have := edge s b i
        have := edge t b i
        omega
      simp [clip,used]
  exact fun i hi => by simpa [clip,hi] using recover b i (by omega)

end Silhouette

namespace Bands
open Silhouette
variable {V U : Type} (n : V → Nat) (vs : List V) {b : Nat}

theorem layers (h : Nat) : demand (width n vs) (List.range h) = area n vs h := by
  induction h with
  | zero => simp [area,demand,List.map_const']
  | succ i ih => rw [List.range_succ,demand_append,ih,step];rfl

theorem size (h : Nat) : demand (width n vs) (List.range h) ≤ demand n vs := by
  rw [layers]
  exact demand_mono fun _ _ => Nat.min_le_right _ _

theorem narrows : Shortens (width n vs) := by
  intro i j le
  apply demand_mono
  intro _ _
  split <;> split <;> omega

def dual (b : Nat) := width (width n vs) (List.range (b*b))

private theorem initial {f : Nat → Nat} (p : Shortens f) (h a i : Nat) :
    i < width f (List.range a) h ↔ i < a ∧ h < f i := by
  induction a with
  | zero => simp [width,demand]
  | succ a ih =>
    have no : width f (List.range a) h ≤ a := by
      have u : width f (List.range a) h ≤ demand (fun _ => 1) (List.range a) :=
        demand_mono fun _ _ => by split <;> omega
      simpa [demand,List.map_const'] using u
    have all (ok : h < f a) : a ≤ width f (List.range a) h := by
      have u : demand (fun _ => 1) (List.range a) ≤ width f (List.range a) h := by
        refine demand_mono fun x mem => ?_
        have := p (Nat.le_of_lt (List.mem_range.mp mem))
        rw [if_pos (by omega)];exact Nat.le_refl _
      simpa [demand,List.map_const'] using u
    have more : width f (List.range (a+1)) h = width f (List.range a) h +
        (if h < f a then 1 else 0) := by rw [width,List.range_succ,demand_append];rfl
    rw [more]
    by_cases same : i = a
    · subst i; split <;> omega
    split
    · by_cases u : i < a
      · have := p (Nat.le_of_lt u); specialize all (by omega);omega
      omega
    omega

variable {n vs}

def packet (b : Nat) (n : V → Nat) (vs : List V) :=
  (encode b (width n vs),encode b (dual n vs b))

theorem packet.fits (cap : demand n vs ≤ b*b) :
    (packet b n vs).1 < 2^(4*b) ∧ (packet b n vs).2 < 2^(4*b) := by
  have u := Nat.le_trans (size n vs (b*b)) cap
  exact ⟨Rice.budget _ (Nat.le_trans (cost (narrows n vs) b) (Nat.le_trans (size n vs b) cap)),
    Rice.budget _ (Nat.le_trans (cost (narrows _ _) b) (Nat.le_trans (size _ _ b) u))⟩

private theorem fringe (cap : demand n vs ≤ b*b) {i : Nat} (ge : b ≤ i) :
    width n vs i ≤ b ∧ (0 < width n vs i → i < b*b) := by
  have piece : demand (fun _ => width n vs i) (List.range (i+1)) ≤
      demand (width n vs) (List.range (i+1)) :=
    demand_mono (fun j hj => narrows n vs (Nat.le_of_lt_succ (List.mem_range.mp hj)))
  have := Nat.le_trans piece (Nat.le_trans (size _ _ _) cap)
  have shape : (i+1) * width n vs i ≤ b*b := by
    simpa only [demand,List.map_const',List.length_range,List.sum_replicate_nat] using this
  constructor
  · apply Nat.le_of_not_gt
    intro tall
    have := Nat.mul_le_mul (Nat.succ_le_succ ge) tall
    rw [Nat.succ_mul,Nat.mul_succ,show i.succ = i+1 by rfl] at this
    omega
  intro pos
  have := Nat.le_mul_of_pos_right (i+1) pos
  omega

theorem recover {k : U → Nat} {xs : List U} (v : demand n vs ≤ b*b) (u : demand k xs ≤ b*b)
    (eq : packet b n vs = packet b k xs) : ∀ h, area n vs h = area k xs h := by
  have front := decode (narrows n vs) (narrows k xs) (congrArg Prod.fst eq)
  have side : ∀ j < b, dual n vs b j = dual k xs b j :=
    decode (narrows _ _) (narrows _ _) (congrArg Prod.snd eq)
  have complete (i) : width n vs i = width k xs i := by
    by_cases early : i < b
    · exact front i early
    obtain ⟨p,p'⟩ := fringe v (Nat.le_of_not_gt early)
    obtain ⟨q,q'⟩ := fringe u (Nat.le_of_not_gt early)
    have scale (j) (l : j < b) :
        i < b*b ∧ j < width n vs i ↔ i < b*b ∧ j < width k xs i := by
      rw [← initial (narrows n vs),← initial (narrows k xs),← dual,← dual,side j l]
    by_cases sm : width n vs i < width k xs i
    · have := scale (width n vs i) (by omega);omega
    by_cases lg : width k xs i < width n vs i
    · have := scale (width k xs i) (by omega);omega
    omega
  intro h
  rw [← layers,← layers,funext complete]

def imprint (n : V → Nat) (vs : List V) (limit : demand n vs ≤ b*b) : Fin (2^(8*b)) :=
  let a := packet b n vs
  let ok := packet.fits limit
  let code := Census.Code.index (2^(4*b))
  let e : 2^(4*b)*2^(4*b) = 2^(8*b) := by rw [← Nat.pow_add,show 4*b+4*b = 8*b by omega]
  ((code.pair code).rank (⟨a.1,ok.1⟩,⟨a.2,ok.2⟩)).cast e

theorem unpack {k : U → Nat} {xs : List U}
    {v : demand n vs ≤ b*b} {u : demand k xs ≤ b*b}
    (eq : imprint n vs v = imprint k xs u) : ∀ h, area n vs h = area k xs h := by
  apply recover v u
  let code := Census.Code.index (2^(4*b))
  have e : 2^(4*b)*2^(4*b) = 2^(8*b) := by rw [← Nat.pow_add,show 4*b+4*b = 8*b by omega]
  have h := congrArg (fun i => (code.pair code).read (Fin.cast e.symm i)) eq
  simp only [imprint,Fin.cast_cast,Fin.cast_refl,id_eq,code,(Census.Code.pair _ _).left] at h
  exact congrArg (fun z => (z.1.val,z.2.val)) h

end Bands
end Accelerando
