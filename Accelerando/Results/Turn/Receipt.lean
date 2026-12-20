import Accelerando.Results.Fold.Atlas
import Accelerando.Results.Turn.Frontier

namespace Accelerando.Turn
open AArch64 Harvest Fold Joint Joint.Rotor V3
open Lean (Json toJson)

def stream (law : Rotor.Law) (a : Phase) (tr : Scalar.Trace) := do
  let p ← Arbiter.result Scalar.physical (Carousel.source law a) tr 48
  guard (Carousel.accepts law a tr (elapsed p))
  return p

def phase (law : Rotor.Law) (n : Nat) (u : Deck n) (a : Phase) : Option Json := do
  let tr := trace u
  let p ← stream law a tr
  return Json.mkObj [
    ("release",toJson (Carousel.times law a tr.path)),
    ("schedule",Receipt.plan n u p Scalar.physical)]

def profile (law : Rotor.Law) (u : Deck 14) : Json :=
  let items := (Carousel.pick 0 (Carousel.forms (trace u).path)).map Prod.snd
  Json.mkObj [
    ("phases",toJson ((List.finRange 3).map (phase law 14 u))),
    ("invoice",toJson (Rotor.invoice law items))]

def receipt (op : Words.Op) (bytes : List Nat) : Option Json := do
  let u ← readback 14 false bytes
  guard (complete op u.root && valid u)
  return Json.mkObj [
    ("slots",toJson (capacity (Carousel.forms (trace u).path))),
    ("rotor-v1",profile Rotor.wheel u),
    ("rotor-direct",profile Rotor.silent u)]

def forecast (op : Words.Op) (n : Nat) (bytes : List Nat) : Option Json := do
  let u ← readback n false bytes
  guard (complete op u.root && valid u)
  let tr := trace u
  let roll := fun law => (List.finRange 3).mapM fun a =>
    (stream law a tr).map elapsed
  let rotor ← roll Rotor.wheel
  let direct ← roll Rotor.silent
  let relay ← Atlas.forecast .ports op n bytes
  let triad ← Arbiter.result Triple.engine Relay.source tr 48
  guard (Triple.reaches tr (elapsed triad))
  return Json.mkObj [
    ("rotor-v1",toJson rotor),("rotor-direct",toJson direct),
    ("relay-v1",toJson [relay]),("triad-v1",toJson [elapsed triad])]

end Accelerando.Turn
