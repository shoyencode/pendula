import ProofSequence
import ProofProjection
import Lean.Data.Json

set_option autoImplicit false

namespace Pendula.StockSequence

open StockInvariant StockProjection Front

private structure Difference where
  field : String
  expected : String
  observed : String
  deriving BEq

private partial def fieldDifferences (path : String) (expected actual : Value) : List Difference :=
  if expected == actual then [] else
    match expected, actual with
    | .record name fields, .record other values =>
      if name == other && fields.map Prod.fst == values.map Prod.fst then
        (fields.zip values).flatMap fun ((key, e), (_, a)) =>
          fieldDifferences (if path.isEmpty then key else s!"{path}.{key}") e a
      else [⟨if path.isEmpty then "etat" else path, expected.render, actual.render⟩]
    | _, _ => [⟨if path.isEmpty then "etat" else path, expected.render, actual.render⟩]

private def issueTag : Value → String
  | .success _ => "success"
  | .failure reason => reason
  | _ => "NOT_RESULT"

private def differences (expected actual : Value) : List Difference :=
  match expected, actual with
  | .success e, .success a => fieldDifferences "" e a
  | _, _ => if expected == actual then [] else [⟨"issue", issueTag expected, issueTag actual⟩]

private structure Probe where
  unaligned : UnitK
  step : Nat
  difference : Difference

private def checkCall (unit : UnitK) (label op clause : String) (step observer : Nat)
    (request : Int32) (before expected : Value) (args : List String)
    (probe : Option Probe := none) : IO Value := do
  let name := s!"Transitions::{op}"
  let inputs := before.render :: args
  let context := s!"{System.Platform.target} {label} {clause} étape={step} observation={observer} demande={request.toInt}"
  let actual ← match unit.run name inputs with
    | .ok value => pure value
    | .error issue => throw <| IO.userError s!"{context} : {issue}"
  let diagnostic (code : String) (fields : List (String × Lean.Json)) :=
    (Lean.Json.mkObj ([
      ("host", Lean.toJson System.Platform.target), ("code", Lean.toJson code),
      ("sequence", Lean.toJson label),
      ("clause", Lean.toJson clause), ("step", Lean.toJson step),
      ("operation", Lean.toJson op), ("observer", Lean.toJson observer),
      ("request", Lean.toJson request.toInt)] ++ fields)).compress
  let report code (d : Difference) := diagnostic code [("field", Lean.toJson d.field),
    ("expected", Lean.toJson d.expected), ("observed", Lean.toJson d.observed)]
  match probe.filter (·.step == step), differences expected actual with
  | none, [] => pure ()
  | some p, d :: rest =>
    unless d == p.difference && rest.isEmpty do
      throw <| IO.userError s!"Écart inattendu ou non isolé : {report "S2_FIRST_DIFFERENCE" d}"
    match p.unaligned.run name inputs with
    | .error issue =>
      unless issue.tag == "POSTCONDITION" && issue.clause.any (·.text == clause) do
        throw <| IO.userError s!"{context} : rejet par la postcondition attendu, obtenu {issue}"
      IO.println (diagnostic "S2_CONTRACT_REJECTED" [("tag", Lean.toJson issue.tag)])
    | .ok value =>
      throw <| IO.userError s!"{context} : rejet par la postcondition attendu, obtenu {value.render}"
    IO.println (report "S2_FIRST_DIFFERENCE" d)
  | some _, [] => throw <| IO.userError s!"{context} : contre-épreuve indiscernable du nominal"
  | none, d :: _ => throw <| IO.userError (report "SEQ_FIRST_DIFFERENCE" d)
  pure actual

private def checkSequence (unit : UnitK) (label : String) (s : State Nat Nat)
    (request : Int32) (view : View Nat Nat) (probe : Option Probe := none) : IO Unit := do
  let observer := view.observer
  let holder := 71
  let ids := [toString (view.idCode view.target).toInt, toString (view.idCode observer).toInt]
  let .ok reserved := reserve s view.target request holder
    | throw <| IO.userError s!"{System.Platform.target} {label} res_succes : fixture refusée par le modèle"
  let before := project view s
  let result ← checkCall unit label "reserver" "res_succes" 1 observer request before
    (.success (project view reserved))
    (ids ++ [toString request.toInt, toString (view.holderCode holder).toInt]) probe
  if probe.any (·.step == 1) then return
  let .success actual := result
    | throw <| IO.userError s!"{System.Platform.target} {label} res_succes : succès obligatoire"
  let _ ← checkCall unit label "annuler" "ann_succes" 2 observer request actual (.success before) ids probe

private def compile (path text : String) : IO UnitK :=
  match (do build [← parseSource path text]) with
  | .error issue => throw <| IO.userError s!"{System.Platform.target} SEQ-1 {path} : {issue}"
  | .ok unit => pure unit

private def replaceOnce (label text before after : String) : IO String :=
  match text.splitOn before with
  | [left, right] => pure (left ++ after ++ right)
  | _ => throw <| IO.userError s!"{System.Platform.target} {label} : ancre non unique : {before}"

private def s2View (observer : Nat) : View Nat Nat :=
  ⟨1, observer, fun id => Int32.ofNat id - 2, Int32.ofNat⟩

private def checkVariant (source label : String) (step : Nat)
    (body clause : String × String) (difference : Difference) : IO Unit := do
  let mutated ← replaceOnce label (source.replace "\r\n" "\n") body.1 body.2
  let unaligned ← compile s!"{label}-contrat-nominal.pdl" mutated
  let aligned ← compile s!"{label}-contrat-fixture.pdl" (← replaceOnce label mutated clause.1 clause.2)
  checkSequence aligned label s2 3 (s2View 2) (some ⟨unaligned, step, difference⟩)

private def checkSource : IO Unit := do
  let path : System.FilePath := System.FilePath.mk "examples-transitions" / "Transitions.pdl"
  let bytes ← IO.FS.readBinFile path
  let some text := String.fromUTF8? bytes
    | throw <| IO.userError s!"{System.Platform.target} SEQ-1 {path} : UTF8"
  let unit ← compile path.toString text
  let atLimit : State Nat Nat := ⟨2147483647, 2147483647, [(2, ⟨0, 100⟩)], by decide⟩
  let observers := [1, 2, 3]
  for observer in observers do
    checkSequence unit "S2" s2 3 (s2View observer)
    checkSequence unit "I32_MAX" atLimit 2147483647
      ⟨1, observer, fun id => Int32.ofNat id - 2, fun holder => Int32.ofNat holder - 100⟩
  IO.println s!"{System.Platform.target} : 2D SEQ-1 K2_COMPOSED {2 * observers.length} séquences"
  let _ ← checkCall unit "S2-res_stock" "reserver" "res_stock" 1 2 11 (project (s2View 2) s2)
    (.failure "StockInsuffisant") ["-1", "0", "11", "71"]
  -- Only the fixture clauses let the deliberately wrong results reach the independent oracle.
  checkVariant text "S2-refus-systematique" 1
    ("else if quantite > etat.disponible then", "else if quantite > 0 then")
    ("error(StockInsuffisant) => false;", "error(StockInsuffisant) => true;")
    ⟨"issue", "success", "StockInsuffisant"⟩
  checkVariant text "S2-restitution-a-7" 2
    ("disponible: etat.disponible + etat.cible.quantite,", "disponible: etat.disponible,")
    ("as_int(etat.disponible) + as_int(etat.cible.quantite)", "as_int(etat.disponible)")
    ⟨"disponible", "10", "7"⟩
  let altered := "else if etat.observation.presente then Reservation { presente: true, " ++
    "quantite: etat.observation.quantite, titulaire: etat.cible.titulaire } else etat.observation"
  checkVariant text "S2-titulaire-B-altere" 2
    ("if id = observe then absente else etat.observation", "if id = observe then absente " ++ altered)
    ("(apres.observation = (if id = observe then apres.cible else etat.observation));\n      error(ReservationAbsente)",
      "(apres.observation = (if id = observe then apres.cible " ++ altered ++ "));\n      error(ReservationAbsente)")
    ⟨"observation.titulaire", "82", "71"⟩

#eval checkSource

end Pendula.StockSequence
