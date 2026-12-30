import Pendula.Proof.Comparison

set_option autoImplicit false

open Pendula Pendula.Front Pendula.Proof Pendula.Snapshot

private def check (ok : Bool) (detail : String) : IO Unit :=
  unless ok do throw <| IO.userError s!"{System.Platform.target} : {detail}"

private def checked {α : Type} (action : Control α) : IO α := do
  match ← action.run with
  | .ok value => return value
  | .error failure => throw <| IO.userError (toString failure.issue)

private def reject {α : Type} (out : Except Issue α) (detail : String) : IO Unit := do
  let .error e := out | throw <| IO.userError s!"acceptation inattendue : {detail}"
  check (!e.tag.isEmpty && e.tag != "INTERNAL") s!"{detail} : {e}"

private def checkRun (unit : UnitK) (name : String) (args : List String) (expected : String) :
    IO Unit := do
  let actual ← IO.ofExcept (unit.run name args)
  check (actual.render == expected) s!"{name} {args} : {expected} attendu, obtenu : {actual.render}"

private def fromText (text : String) (sources : List Source := []) : Except Issue UnitK := do
  build ((← parseSource "Cas.pdl" text) :: sources)

private def testValues (f : Frozen) : IO Unit := do
  let canonical := "Capteur::Releve{numero:7,lecture:Mesures::Lecture{valeur:-2,valide:true}}"
  let reversed := "Capteur::Releve{lecture:Mesures::Lecture{valide:true,valeur:-2},numero:7}"
  let invalid := reversed.replace "true" "false"
  checkRun f.unit "Capteur::relever" ["7", "-2", "true"] canonical
  checkRun f.unit "Capteur::extraire" [reversed] "-2"
  checkRun f.unit "Capteur::lire" [canonical] "ok(Mesures::Lecture{valeur:-2,valide:true})"
  checkRun f.unit "Capteur::lire" [invalid] "error(Invalide)"
  let header := "module Cas; import Capteur; import Mesures;
    record Lecture { valeur: I32, valide: Bool } "
  let unit ← IO.ofExcept (fromText (header ++ "
    fn egaux(a: Capteur::Releve, b: Capteur::Releve) -> Bool { a = b }
    fn distincts(a: Capteur::Releve, b: Capteur::Releve) -> Bool { a != b }
    fn lireOuZero(r: Capteur::Releve) -> I32 {
      case Capteur::lire(r) { ok(bind x) => x.valeur; error(Invalide) => 0; }
    }") f.sources)
  for (other, same) in [(reversed, true), (invalid, false), (reversed.replace "-2" "2", false),
      (reversed.replace "numero:7" "numero:8", false)] do
    checkRun unit "Cas::egaux" [canonical, other] (toString same)
    checkRun unit "Cas::distincts" [canonical, other] (toString (!same))
  checkRun unit "Cas::lireOuZero" [reversed] "-2"
  checkRun unit "Cas::lireOuZero" [invalid] "0"
  for bad in [reversed.replace "Mesures::Lecture" "Cas::Lecture", reversed.replace "-2" "1+2",
      reversed.replace "-2" "2147483648", reversed.replace "valide:true," "",
      reversed.replace "numero:7" "numero:7,numero:8"] do
    reject (unit.run "Capteur::extraire" [bad]) bad
  reject (fromText (header ++ "fn f(x: Lecture, y: Mesures::Lecture) -> Bool { x = y }") f.sources)
    "égalité entre homonymes de modules différents"
  reject (fromText "module Cas; import Capteur; fn f(x: Mesures::Lecture) -> Bool { x.valide }"
    f.sources) "import seulement transitif"

private def testTypes : IO Unit := do
  let header := "module Cas; record Duo { x: I32, y: Bool } "
  let valid ← IO.ofExcept (fromText (header ++ "fn f() -> I32 { Duo { y: true, x: 1 }.x }"))
  checkRun valid "Cas::f" [] "1"
  for bad in [
    "fn f() -> Duo { Duo { x: 1 } }",
    "fn f() -> Duo { Duo { x: 1, y: true, z: 0 } }",
    "fn f() -> Duo { Duo { x: 1, y: true, x: 2 } }",
    "fn f() -> Duo { Duo { x: false, y: true } }",
    "fn f(d: Duo) -> I32 { d.z }",
    "record Autre { x: I32, y: Bool } fn f(d: Duo) -> Autre { d }",
    "record Vide {}",
    "record Double { x: I32, x: Bool }",
    "record Boucle { enfant: Boucle }",
    "record Avant { enfant: Apres } record Apres { x: I32 }",
    "record Interdit { champ: Result<Duo, Echec> }",
    "fn f(d: Result<Duo, Echec>) -> Bool { true }"
  ] do
    reject (fromText (header ++ bad)) bad
  -- Each occurrence counts, even when both fields reuse the same declaration.
  let tree := header ++ "record A { g: Duo, d: Duo } record B { g: A, d: A }
    record C { g: B, d: B } record D { g: C, d: C } record E { racine: D }"
  discard <| IO.ofExcept (fromText tree)
  reject (fromText (tree ++ " record F { racine: E }")) "65 nœuds développés au lieu de 64"

private def testStrict (f : Frozen) (tmp : System.FilePath) : IO Unit := do
  let cert ← IO.ofExcept (Certificate.decode (← Search.generate f).encode)
  let report ← checked (replay f cert)
  let expected := [("Capteur::relever", "contenu"), ("Capteur::extraire", "exacte"),
    ("Capteur::lire", "decision")]
  check (report.functions.map (·.decl.name.text) == expected.map Prod.fst)
    "examples-records : inventaire incorrect"
  for fn in report.functions, (name, label) in expected do
    let goals := fn.goals.map (fun g => (g.id, g.status))
    check (fn.decl.clauses.map (·.label.text) == [label] && fn.verdict == .proved &&
      goals == [("domain", "INHABITED"), ("execution", "PROVED"), ("defined", "PROVED"),
        ("unique", "PROVED")]) s!"{name}::{label} : {goals}"
  check (report.verdict == .proved && report.findings.isEmpty)
    s!"examples-records : profil strict non établi ({report.verdict.label})"

  -- Only the imported layout changes; the qualified type names stay the same.
  let src := tmp / "schema"
  IO.FS.createDir src
  for file in f.package.inputs do
    IO.FS.writeFile (src / file.path) (file.text.replace "valeur: I32, valide: Bool" "valide: Bool, valeur: I32")
  let other ← reopen (← capture src tmp)
  let .error failure ← (replay other {cert with snapshot := other.id}).run
    | throw <| IO.userError "certificat réutilisé sur un autre schéma"
  check (failure.exitCode == 3 && failure.issue.tag == "CERT_REJECTED" &&
    failure.issue.detail == "K_SUBJECT") s!"substitution du sujet : {failure.issue}"
  let swapped := {f with unit := {f.unit with records := other.unit.records}}
  check (!(Reader.validate swapped).isOk) "déclarations K substituées acceptées par le lecteur"
  let diff ← checked (Comparison.analyze f other false)
  check (diff.verdict == .refuted && diff.functions.length == expected.length &&
    diff.functions.all (·.classification == some "SIGNATURE_CHANGED"))
    "changement de schéma imbriqué ignoré par la comparaison"

private def testCounterexamples (tmp : System.FilePath) : IO Unit := do
  let src := tmp / "contre"
  IO.FS.createDir src
  IO.FS.writeFile (src / "Cas.pdl") "module Cas;
record Lecture { valeur: I32, valide: Bool }
record Releve { numero: I32, lecture: Lecture }
record Triple { debut: I32, milieu: I32, fin: I32 }

fn copie(r: Releve) -> Releve
  requires exemple: r.numero = 7 and r.lecture.valeur = -2;
  ensures partiel: result.numero = r.numero and result.lecture.valeur = r.lecture.valeur;
{ r }

fn projeter() -> I32
  ensures fixe: result = 7;
{
  Triple {
    fin: 2147483647 + 1,
    debut: -2147483648 - 1,
    milieu: 7
  }.milieu
}"
  let f ← reopen (← capture src tmp)
  let report ← checked (replay f (← Search.generate f))
  let [weak, fault] := report.functions | throw <| IO.userError "deux contre-épreuves attendues"
  let [missing] := weak.diagnostics | throw <| IO.userError "NON_UNIQUE attendu seul"
  check (report.verdict == .refuted && weak.verdict == .refuted &&
    weak.goals.map (fun g => (g.id, g.status)) == [("domain", "INHABITED"), ("execution", "PROVED"),
      ("defined", "PROVED"), ("unique", "REFUTED")] &&
    missing.operation == some "Cas::copie" && missing.obligation == some "unique" &&
    missing.issue.tag == "NON_UNIQUE" && missing.issue.clause == some ⟨"Cas.pdl", 8, 11, "partiel"⟩)
    "Cas::copie::partiel : seule l'unicité doit échouer"
  let some w := missing.witness | throw <| IO.userError "Cas::copie : témoin absent"
  let result := fun b => Value.record "Cas::Releve" [("numero", .num 7),
    ("lecture", .record "Cas::Lecture" [("valeur", .num (-2)), ("valide", .truth b)])]
  let [("r", input)] := w.inputs | throw <| IO.userError "Cas::copie : entrée r absente"
  let actual ← IO.ofExcept (f.unit.run "Cas::copie" w.args)
  check (actual == input && w.allowed.contains actual) "Cas::copie : le corps doit rendre l'entrée"
  check (w.allowed.length == 2 && w.allowed.contains (result true) && w.allowed.contains (result false))
    "Cas::copie::partiel : deux réponses distinctes sur la seule feuille valide attendues"
  for value in w.allowed do
    IO.ofExcept (f.unit.checkCandidate weak.decl w.args (some value))

  -- Both unselected fields overflow. The first written, not the first declared, must fail.
  let [bad] := fault.diagnostics | throw <| IO.userError "OVERFLOW attendu seul"
  let .error actual := f.unit.run "Cas::projeter" [] | throw <| IO.userError "projection trop tôt"
  check (fault.verdict == .refuted && bad.operation == some "Cas::projeter" &&
    bad.issue.owner == some "Cas::projeter" &&
    bad.obligation == some "execution" && bad.issue.tag == "OVERFLOW" &&
    bad.issue.location == some ⟨"Cas.pdl", 15, 21, "+"⟩ && bad.issue.clause.isNone &&
    actual.tag == bad.issue.tag && actual.location == bad.issue.location &&
    bad.witness.any (·.allowed == [.num 7])) "Cas::projeter : ordre, site de faute ou réponse permise"

def main : IO Unit := IO.FS.withTempDir fun tmp => do
  let f ← reopen (← capture "examples-records" tmp)
  testValues f
  testTypes
  testStrict f tmp
  testCounterexamples tmp
  IO.println "Pendula 2A : enregistrements, preuves K/2 et contre-épreuves conformes"
