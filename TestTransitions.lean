import Pendula.Eval

set_option autoImplicit false

open Pendula.Front

private def reservation (present : Bool) (quantity holder : Int) : Value :=
  .record "Transitions::Reservation"
    [("presente", .truth present), ("quantite", .num quantity), ("titulaire", .num holder)]

private def state (available total : Int) (target observation : Value) : Value :=
  .record "Transitions::Etat"
    [("disponible", .num available), ("total", .num total), ("cible", target), ("observation", observation)]

private def check (unit : UnitK) (clause op : String) (before : Value) (args : List String)
    (expectedOutcome expectedAfter : Value) : IO Unit := do
  let context := s!"{System.Platform.target} Transitions::{op}::{clause}"
  let actual ← match unit.run s!"Transitions::{op}" (before.render :: args) with
    | .ok value => pure value
    | .error issue => throw <| IO.userError s!"{context} : {issue}"
  unless actual == expectedOutcome do
    throw <| IO.userError s!"{context} : {expectedOutcome.render} attendu, obtenu {actual.render}"
  let after := match actual with
    | .success next => next
    | _ => before
  unless after == expectedAfter do
    throw <| IO.userError s!"{context} : état attendu {expectedAfter.render}, obtenu {after.render}"

private def rejectCandidate (unit : UnitK) (op clause : String) (before : Value)
    (args : List String) (candidate : Value) : IO Unit := do
  let context := s!"{System.Platform.target} Transitions::{op}::{clause}"
  let some decl := unit.program.find? (·.name.text == s!"Transitions::{op}")
    | throw <| IO.userError s!"{context} : déclaration manquante"
  match unit.checkCandidate decl (before.render :: args) (some candidate) with
  | .error issue =>
    unless issue.tag == "POSTCONDITION" && issue.clause.any (·.text == clause) do
      throw <| IO.userError s!"{context} : {issue}"
  | .ok () => throw <| IO.userError s!"{context} : résultat incorrect autorisé : {candidate.render}"

def main : IO Unit := do
  let path := "examples-transitions/Transitions.pdl"
  let text ← IO.FS.readFile path
  let unit ← IO.ofExcept (do build [← parseSource path text])
  let absent := reservation false 0 0
  let a := reservation true 3 71
  let b := reservation true 2 82
  let before := state 10 12 absent b
  let after := state 7 12 a b
  check unit "res_succes" "reserver" before ["1", "2", "3", "71"] (.success after) after
  let exact := state 0 12 (reservation true 10 71) b
  check unit "res_succes" "reserver" before ["1", "2", "10", "71"] (.success exact) exact
  rejectCandidate unit "reserver" "res_succes" before ["1", "2", "10", "71"] (.failure "StockInsuffisant")
  rejectCandidate unit "reserver" "res_succes" before ["1", "2", "3", "71"]
    (.success (state 7 12 a (reservation true 2 71)))
  check unit "res_stock" "reserver" before ["1", "2", "11", "71"] (.failure "StockInsuffisant") before
  check unit "res_quantite" "reserver" before ["1", "2", "-2147483648", "71"]
    (.failure "QuantiteNonPositive") before
  let occupied := state 10 12 b absent
  check unit "res_quantite" "reserver" occupied ["2", "1", "0", "82"] (.failure "QuantiteNonPositive") occupied
  for quantity in ["11", "2"] do
    check unit "res_identifiant" "reserver" occupied ["2", "1", quantity, "82"] (.failure "IdentifiantPris") occupied
  check unit "ann_succes" "annuler" after ["1", "2"] (.success before) before
  rejectCandidate unit "annuler" "ann_succes" after ["1", "2"] (.success (state 10 12 a b))
  check unit "ann_absente" "annuler" before ["1", "2"] (.failure "ReservationAbsente") before
  let sameBefore := state 10 12 absent absent
  let sameAfter := state 7 12 a a
  check unit "res_succes" "reserver" sameBefore ["1", "1", "3", "71"] (.success sameAfter) sameAfter
  check unit "ann_succes" "annuler" sameAfter ["1", "1"] (.success sameBefore) sameBefore
  let observed := reservation true 0 82
  let nearMaximum := state 2147483646 2147483647 (reservation true 1 71) observed
  let atMaximum := state 2147483647 2147483647 absent observed
  check unit "ann_succes" "annuler" nearMaximum ["1", "2"] (.success atMaximum) atMaximum
  rejectCandidate unit "annuler" "ann_succes" nearMaximum ["1", "2"]
    (.success (state 2147483646 2147483647 absent observed))
  -- The raw overflow case is outside the valid-state rule, not a business refusal.
  let maximum := state 2147483647 2147483647 (reservation true 1 71) observed
  match unit.run "Transitions::annuler" [maximum.render, "1", "2"] with
  | .error issue =>
    unless issue.tag == "OVERFLOW" do
      throw <| IO.userError s!"{System.Platform.target} Transitions::annuler::ann_succes : {issue}"
  | .ok value =>
    throw <| IO.userError s!"{System.Platform.target} Transitions::annuler::ann_succes : OVERFLOW attendu, obtenu {value.render}"
  IO.println s!"{System.Platform.target} : transitions 2B, six clauses et observation de la cible contrôlées"
