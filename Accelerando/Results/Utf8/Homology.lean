import Accelerando.Results.Utf8.Motif

namespace Accelerando.Utf8.Motif
open Joint Joint.Scoreboard Zen2 Zen2.Weir X86.Vex

theorem splice (b : Nat) (l r : List Event) :
    tape b (l++r) = tape b l ++ tape b r := List.flatMap_append

private theorem relabel (o : Op) (s : Bool) (tag : Probe Nat) (d r : Nat → Nat) :
    (decode o s tag).map (Station.relabel d r) = decode o s (tag.rekey d r) := by
  cases o <;> rfl

theorem sameCode (b : Nat) (ops : List Op) : tape b (code ops) = tape 0 (code ops) := by
  simp only [tape,code,List.flatMap_map,project,Weir.observe]

private theorem bare (ops : List Op) (d r : Nat → Nat) :
    (tape 0 (code ops)).map (Station.relabel d r) = tape 0 (code ops) := by
  simp only [tape,code,List.flatMap_map,List.map_flatMap,project,relabel,Weir.observe,Probe.rekey]

private def offsetOK (p : Nat) : Op → Bool
  | .memory _ _ _ a | .load _ a => (-a.disp).toNat ≤ p
  | _ => true

private theorem readMove {r : Nat → Nat} (b i a : Nat) :
    splitAt (.read ((b+i)*64+a)) = splitAt (.read a) ∧
    Weir.observe b (.read ((b+i)*64+a)) =
      (Weir.observe 0 (.read a)).rekey (i+·) r := by
  have key : ((b+i)*64+a)/64-b = i+a/64 := by omega
  have same : ((b+i)*64+a)%64 = a%64 := by omega
  simp only [splitAt,Weir.observe,key,same,Nat.sub_zero,Probe.rekey]
  split <;> simp [Nat.add_assoc]

/-- Translate an aligned group, but let the hint target change
    independently of the read keys at the last lookahead. -/
private theorem slide (b i p a h j : Nat) (ops : List Op)
    (bounds : ops.all (offsetOK p)) (request : ∀ ad, Op.hint ad ∈ ops →
        ((b+i)*64+p+a)/64-b = j) :
    tape b (group ((b+i)*64+p) a ops) =
      (tape 0 (group p h ops)).map (Station.relabel (i+·) (fun _ => j)) := by
  simp only [tape,group,List.flatMap_map,List.map_flatMap]
  rw [List.flatMap_def,List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro o mem
  have enough := List.all_eq_true.mp bounds o mem
  simp only [project,relabel]
  cases o <;> try rfl
  · simp only [splitAt,Weir.observe,Probe.rekey,request _ mem]
  all_goals
    simp only [offsetOK,decide_eq_true_eq] at enough
    have move (x y : Nat) (small : y ≤ p) :
        (b+i)*64+p+x-y = (b+i)*64+(p+x-y) := by omega
    dsimp only
    rw [move _ _ enough,(readMove (r:=fun _ => j) b i _).1,
      (readMove (r:=fun _ => j) b i _).2]

theorem shiftHead (b : Nat) : tape b (header (b*64)) = opening := by
  have m := slide b 0 0 0 0 0 Text.first (by decide +kernel) (by
    intro a mem; omega)
  simp only [Nat.add_zero] at m
  unfold opening header
  rw [splice,splice,sameCode b,m]
  have neutral : (tape 0 (group 0 0 Text.first)).map
      (Station.relabel (0+·) (fun _ => 0)) = tape 0 (group 0 0 Text.first) := by decide +kernel
  rw [neutral]

theorem shiftExit (b j : Nat) : tape b (ending ((b+j)*64)) =
    exit.map (Station.relabel (j+·) (fun _ => 0)) := by
  have m := slide b j 0 0 0 0 Text.finish (by decide) (by
    intro a mem; simp [Text.finish,Text.verdict] at mem)
  simp only [Nat.add_zero] at m
  unfold exit ending
  rw [splice,splice,List.map_append,bare,m,sameCode b]

theorem shiftHint (b i : Nat) : tape b (fire ((b+i)*64)) =
    hint.map (Station.relabel id (fun _ => i)) := by
  have m : ((b+i)*64)/64-b = i := by omega
  simp only [tape,fire,List.flatMap_cons,hint,List.map_append,List.map_flatMap,code,
    List.flatMap_map,project,relabel,Weir.observe,Probe.rekey,m]
  rfl

def target (q i : Nat) := if i+24 < q then i+24 else i

theorem shiftTurn (b q i : Nat) (pos : 1 ≤ i) :
    tape b (roundLog ((b+i)*64) (q*64-i*64)) =
      turn.map (Station.relabel (i-1+·) (fun _ => target q i)) := by
  have l := slide b (i-1) 64 (lead (q*64-i*64)) (lead 8192) (target q i)
    Text.left (by decide +kernel) (by
      intro a _; unfold lead target; split <;> split <;> omega)
  have r := slide b (i-1) 128 0 0 (target q i) Text.right (by decide +kernel) (by
    intro a mem
    have no : ∀ o ∈ Text.right, (match o with | .hint .. => false | _ => true) = true :=
      by decide +kernel
    exact False.elim (by have := no _ mem; contradiction))
  rw [show (b+(i-1))*64+64 = (b+i)*64 by omega] at l
  rw [show (b+(i-1))*64+128 = (b+i)*64+64 by omega] at r
  unfold turn roundLog
  simp only [splice,List.map_append,bare,sameCode b,l,r]

end Accelerando.Utf8.Motif
