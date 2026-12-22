import Accelerando.Results.Fold.Transport
import Accelerando.Models.V3.Passage

namespace Accelerando.Fold.Translate
open Words AArch64 Harvest
variable {n d : Nat} {t : V3.Anvil.Table n} {x : V3.Scalar.Input n}
    {s : State n} {r : Anvil.File Word} {a : Anvil.File Nat} {deck : Deck n}
    {m : V3.Issue} {xs : List Harvest.Insn} {test : Bool}

theorem preserve (h : Live t x s r a) (place : (V3.backend m).Run (trace deck).path t.slots d)
    (done : walk s xs = some deck) :
    let out := Anvil.run x (project n xs) r
    out.value = evaluate x deck.root ∧
      t.allows d s.log.length a out.path ∧
      s.log.map (·.node.form) ++ out.path.map (·.form) = deck.events.map (·.node.form) := by
  induction xs generalizing s r a with
  | nil =>
    obtain ⟨v,final,rfl⟩ := Option.map_eq_some_iff.mp
      (show finish s = some deck from done)
    obtain ⟨eq,slot,paid,stamp⟩ := h.wired _ _ final
    have complete := place.done slot (List.mem_iff_getElem?.mpr ⟨_,paid⟩)
    refine ⟨eq,⟨?_,trivial⟩,?_⟩
    · change ∀ j ∈ ([0] : List Nat), a j ≤ d
      simpa [stamp]
    simp [project,express,Anvil.run]
  | cons i is ih =>
    rw [walk,List.foldlM_cons] at done
    cases go : s.next i with
    | none => rw [go] at done; contradiction
    | some u =>
      rw [go] at done
      obtain ⟨allowed,live,count,forms⟩ := push (u := u) (xs := is) h place go done
      obtain ⟨value,rest,shape⟩ := ih live done
      rw [count] at rest
      rw [forms,List.append_assoc,List.singleton_append] at shape
      simp only [unfolds,Anvil.Execution.prepend,List.map_cons]
      exact ⟨value,⟨allowed,rest⟩,shape⟩

theorem image (place : (V3.backend m).Run (trace deck).path t.slots d)
    (asm : assemble n test xs = some deck) (x : V3.Scalar.Input n) :
    let out := Anvil.run x (branch n test xs) Tile.caller.x
    out.value = evaluate x deck.root ∧ t.allows d 0 (fun _ => 0) out.path ∧
    out.path.map (·.form) = deck.events.map (·.node.form) := by
  have live : Live t x (initial test) Tile.caller.x (fun _ => 0) :=
    ⟨fun _ _ => rfl,fun _ _ no => nomatch no⟩
  obtain ⟨value,allowed,forms⟩ := preserve (xs := xs) live place asm
  cases test
  · exact ⟨value,allowed,forms⟩
  have stamp : t.advance 0 (decision n) (fun _ => 0) = fun _ => 0 := by
    funext j; simp [V3.Anvil.Table.advance]
  refine ⟨value,⟨fun _ _ => Nat.zero_le _,?_⟩,forms⟩
  rw [← stamp] at allowed
  exact allowed

theorem reuse {op : Op} {plan : V3.Scalar.Plan} {code : List Harvest.Insn}
    (asm : assemble n test code = some deck) (full : complete op deck.root)
    (place : (V3.backend m).Run (trace deck).path plan d) (x : V3.Scalar.Input n) :
    let out := Anvil.run x (branch n test code) Tile.caller.x
    let t : V3.Anvil.Table n := ⟨out.path,plan⟩
    out.value = result op x ∧ (V3.backend m).Run t.path plan d ∧
      t.allows d 0 (fun _ => 0) out.path := by
  let out := Anvil.run x (branch n test code) Tile.caller.x
  let t : V3.Anvil.Table n := ⟨out.path,plan⟩
  obtain ⟨value,valid,forms⟩ := image (t := t) place asm x
  refine ⟨value.trans (evaluated _ full),V3.service place ?_,valid⟩
  change out.path.map (fun e => (⟨e.form,[]⟩ : Palette.Node Block.Form)) = _
  have eq := congrArg (List.map (fun f => (⟨f,[]⟩ : Palette.Node Block.Form))) forms
  simpa only [trace,out,List.map_map,Function.comp_def] using eq


theorem attained {bytes : List Nat} {op : Op}
    (price : check m n op d test bytes) :
    ∃ code, body bytes = some code ∧ ∀ x : V3.Scalar.Input n,
      let exec := Anvil.run x (branch n test code) Tile.caller.x
      exec.value = result op x ∧ V3.Anvil.Arrival m (V3.rate m .result) exec.path d := by
  obtain ⟨deck,hit,ok⟩ : ∃ deck, readback n test bytes = some deck ∧ settled m op d deck := by
    unfold check at price
    cases hit : readback n test bytes with
    | none => rw [hit] at price; contradiction
    | some deck => rw [hit] at price; exact ⟨deck,rfl,price⟩
  obtain ⟨code,decode,asm⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨facts,paid⟩ := Bool.and_eq_true_iff.mp ok
  have full := (Bool.and_eq_true_iff.mp facts).1
  obtain ⟨p,ran,legal,_,done⟩ :=
    (Joint.Arbiter.reaches_iff (V3.Scalar.engine m) V3.Relay.source V3.Scalar.permits _ _).mp paid
  have place := V3.Scalar.behind m legal done
  refine ⟨code,decode,fun x => ?_⟩
  obtain ⟨value,legal,ready⟩ := reuse asm full place x
  exact ⟨value,_,legal,(fun t => legal.legal.resources .result t),ready,V3.Relay.pipeline ran⟩

end Accelerando.Fold.Translate
