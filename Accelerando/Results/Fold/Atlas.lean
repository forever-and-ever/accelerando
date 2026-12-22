import Accelerando.Results.Fold.Receipt
import Accelerando.Results.Fold.Flight

namespace Accelerando.Fold.Atlas
open AArch64 Words V3
open Lean (Json toJson)

abbrev Case := Issue × Op × Nat

def profiles : List Issue := [.ports,.pairs,.openPipe]

def suite : List Case :=
  profiles.flatMap fun m => [Op.sum,Op.xor].flatMap fun op =>
    (List.range 16).map fun i => (m,op,i+1)

def name : Issue → String
  | .ports => "ports"
  | .pairs => "pairs"
  | .openPipe => "open"

def title : Op → String
  | .sum => "sum"
  | .xor => "xor"

def code (c : Case) := Emit.bytes c.1 c.2.2 c.2.1

def titles := suite.map fun c => "accelerando_" ++ name c.1 ++ "_" ++ title c.2.1 ++ toString c.2.2

def forecast (profile : Issue) (op : Op) (n : Nat) (body : List Nat) : Option Nat := do
  let d ← Harvest.readback n false body
  let p ← Joint.Arbiter.result (Scalar.engine profile) Relay.source (trace d) 40
  let t := Joint.elapsed p
  guard (settled profile op t d)
  return t

def receipt (c : Case) : Json :=
  let (m,op,n) := c
  Json.mkObj [
    ("profile",toJson (name m)),("op",toJson (title op)),("words",toJson n),
    ("code",toJson (code c)),("minimum",toJson (Emit.latency m n)),
    ("mass",toJson (Scalar.demand m n)),("required_labels",toJson (labels n+1)),
    ("waves",toJson (Emit.waves m n)),("gates",toJson (Emit.reduce m n).pairs),
    ("schedule",toJson (Receipt.audit m n op false (code c))),
    ("forecasts",Json.mkObj (profiles.map fun p => (name p,toJson (forecast p op n (code c)))))]

def certificate := toJson (suite.map receipt)

def Certified (c : Case) (bytes : List Nat) :=
  let (m,op,n) := c
  ∃ small : n ≤ 16,
    Clock.Duel (Scalar.clock m) (Relay.policy m) (Harvest.contract n op)
      (competitors n op small (Emit.depth m n)) (program n false bytes) (Emit.latency m n) ∧
    Free m n op false bytes (Emit.depth m n) ∧
    Soonest m n op false bytes (Emit.latency m n)

theorem checked (bodies : List (List Nat)) (same : bodies = suite.map code) :
    bodies.length = 96 ∧ ∀ pair ∈ suite.zip bodies, Certified pair.1 pair.2 := by
  subst bodies
  refine ⟨by decide +kernel,?_⟩
  intro p h
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp h
  rw [List.zip,List.getElem?_zipWith,List.getElem?_map] at hit
  cases cell : suite[i]? with
  | none => simp [cell] at hit
  | some c =>
    simp [cell] at hit
    subst p
    obtain ⟨m,op,n⟩ := c
    have mem := List.mem_of_getElem? cell
    obtain ⟨_,_,rows⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,_,places⟩ := List.mem_flatMap.mp rows
    obtain ⟨k,length,eq⟩ := List.mem_map.mp places
    rw [List.mem_range] at length
    cases eq
    exact ⟨length,Emit.optimal m op _ (by omega) length,
      Emit.rivals m op _ (by omega) length, Emit.earliest m op _ (by omega) length⟩

end Accelerando.Fold.Atlas
