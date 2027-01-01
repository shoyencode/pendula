import Pendula.Command
import Pendula.Proof.Comparison

set_option autoImplicit false

open Lean (Json toJson)
open Pendula Pendula.Front Pendula.Proof Pendula.Snapshot Pendula.Diagnostics

private def check (ok : Bool) (detail : String) : IO Unit :=
  unless ok do throw <| IO.userError detail

private def obtain {α : Type} (x : Control α) : IO α := do
  match ← x.run with
  | .ok a => return a
  | .error failure => throw <| IO.userError (toString failure.issue)

private def testOptions : IO Unit := do
  let config := "{\"snapshot\":\"a.pds\",\"certificate\":\"b.pcert\",\"sources\":\"src\"}"
  let (pkg, cert, root) ← IO.ofExcept (Command.selection config)
  check (pkg.toString == "a.pds" && cert.toString == "b.pcert" && root.toString == "src")
    "sélection explicite"
  for bad in ["{}", config.replace "src" "..", config.replace "src" "",
      config.replace "b.pcert" "x.lean", config.replace "{" "{\"extra\":0,",
      config.replace "{" "{\"snapshot\":\"b.pds\","] do
    check (!(Command.selection bad).isOk) "configuration ambiguë acceptée"
  let (opts, paths) ← IO.ofExcept (Command.parseOptions ["a", "--verbose", "b", "--format", "json", "c", "--lang", "en"])
  check (opts.verbose && opts.json && opts.language == .en && paths == ["a","b","c"]) "options orthogonales"
  for bad in [["--lang"], ["--format","xml"], ["--verbose","--verbose"], ["--unknown"]] do
    check (!(Command.parseOptions bad).isOk) "option invalide acceptée"

private def testViews (tmp : System.FilePath) : IO Unit := do
  let f ← reopen (← capture "examples" tmp)
  let report ← obtain (replay f (← Search.generate f))
  let [finding] := report.findings | throw <| IO.userError "P1001 attendu seul"
  let some w := finding.witness | throw <| IO.userError "contre-exemple absent"
  check (w.allowed.length == 2 && w.inputs.length == 1) "témoin incomplet"
  let mut prior := none
  for language in [Language.fr, Language.en] do
    for verbose in [false,true] do
      let o : Options := {language, verbose}
      let text := reportText o report
      let json ← IO.ofExcept (Json.parse (reportJson o "verify" report).compress)
      let ds ← IO.ofExcept (json.getObjValAs? (Array Json) "diagnostics")
      let some item := ds[0]? | throw <| IO.userError "diagnostic JSON manquant"
      let facts := ["code", "location", "obligation", "function", "clause", "counterexample"].map
        (fun k => item.getObjValD k)
      if let some previous := prior then check (facts == previous) "le rendu a changé les faits"
      prior := some facts
      check (text.contains "P1001" && text.contains "Demo.pdl:18:11" &&
        item.getObjValD "clause" == toJson "monotone" &&
        item.getObjValD "obligation" == toJson "result_uniqueness") "localisation ou règle"
      check (text.contains (o.localize "plusieurs résultats" "several results") &&
        json.getObjValD "status" == toJson "REFUTED" && json.getObjValD "exitCode" == toJson 1)
        "traduction ou statut de rejeu"
      check (text.contains "forall" == verbose && json.compress.contains "\"statement\"" == verbose &&
        json.compress.contains "\"assumptions\"" == verbose) "niveau de détail"
      if verbose then
        check (json.getObjValD "toolchain" == toJson Lean.versionString &&
          json.getObjValD "snapshotProfile" == toJson f.package.profile)
          "version de Lean confondue avec le profil de capture"
  let pilot : Options := {verbose := true, pilot := some ⟨12345, 5000, 1000, 100⟩}
  let official := reportJson {verbose := true} "verify" report
  let experimental := reportJson pilot "verify" report
  let proofKeys := ["status", "exitCode", "snapshot", "subject", "coverage", "functions", "diagnostics"]
  check (proofKeys.all (fun k => official.getObjValD k == experimental.getObjValD k))
    "engine assumptions mixed with proof facts"
  let assumptions := (experimental.getObjValD "assumptions").compress
  check (assumptions.contains "Pilote expérimental" && !(assumptions.contains "noyau Lean"))
    "the pilot report credits Lean with its verdict"
  let limits := experimental.getObjValD "budgets"
  let leanLimits := official.getObjValD "budgets"
  check (limits.getObjValD "pilotVisits" == toJson (12345 : Nat) &&
    !(limits.getObjVal? "kernelSteps").isOk &&
    (leanLimits.getObjVal? "kernelSteps").isOk && !(leanLimits.getObjVal? "pilotVisits").isOk)
    "pilot limits mixed with the Lean kernel steps"
  let issue : Issue := {tag := "K2_PILOT_LIMIT", detail := "PILOT_STEPS"}
  let failure := failureJson pilot "verify" {issue, exitCode := 2}
  check (failure.getObjValD "status" == .str "INDETERMINATE" &&
    failure.getObjValD "budgets" == limits && !(failure.getObjVal? "functions").isOk)
    "exhaustion shown as a verdict, or with the limits of the wrong engine"
  let src : List Input := [⟨"é.pdl", "é\r\n  x"⟩]
  let atX := locationJson src ⟨"é.pdl", 2, 3, "x"⟩
  check (atX.getObjValD "rawByteStart" == toJson 6 &&
    atX.getObjValD "normalizedByteStart" == toJson 5) "coordonnées CRLF et UTF-8"

-- "Twice `x` is one of the first `k` odd numbers": no integer satisfies it, but each disjunct has a
-- rational solution, so a case split on one inequality at a time needs about 2k² nodes to refute it.
private def twiceIsOdd (x : String) (k : Nat) : String :=
  String.intercalate " or " ((List.range k).map fun i => s!"as_int({x})+as_int({x})=as_int({2*i+1})")

private def testComparisons (tmp : System.FilePath) : IO Unit := do
  let root := tmp / "src"
  IO.FS.createDir root
  let file := root / "Api.pdl"
  let source := "module Api; import Limit;
    fn f(x:I32) -> I32 requires range: x>=0 and x<Limit::N; ensures same: result=x; {x}"
  let setLimit := fun (n : Nat) => IO.FS.writeFile (root / "Limit.pdl") s!"module Limit; const N:I32={n};"
  IO.FS.writeFile file source
  setLimit 100
  let original ← capture root tmp
  let old ← reopen original
  setLimit 50
  let smaller ← capture root tmp
  let delta ← obtain (Comparison.compareFiles original smaller false)
  check (delta.verdict == .refuted && delta.findings.any (·.issue.tag == "COMP-1") &&
    delta.changes.any (·.name == "Limit::N")) "domaine réduit derrière un import"
  let a ← IO.ofExcept (obligations old)
  let b ← IO.ofExcept (obligations delta.current)
  let ([x], [y]) := (a,b) | throw <| IO.userError "deux opérations attendues"
  check ((Comparison.lostDomain x.model y.model).eval [2147483648 + 75]) "appel à 75 perdu"
  setLimit 200
  let bigger ← obtain (Comparison.compareFiles original (← capture root tmp) false)
  check (bigger.verdict == .proved) "élargissement compatible refusé"
  setLimit 100
  let mutation := fun (program : String) => do
    IO.FS.writeFile file program
    obtain (Comparison.compareFiles original root true)
  let relaxed ← mutation (source.replace "result=x" "result>=x")
  check (relaxed.findings.any (fun f => f.issue.tag == "COMP-2" &&
    f.witness.any (·.candidate.isSome))) "affaiblissement non identifié"
  let equivalent ← mutation (source.replace "{x}" "{x+0}")
  check (equivalent.verdict == .proved && equivalent.functions.any
    (·.classification == some "EQUIVALENT")) "équivalence non démontrée"
  let excluded ← mutation (source.replace "{x}" "{0}")
  check (excluded.functions.any (·.classification == some "DIFFERENT_EXCLUDED"))
    "variation exclue non classée"
  let failed := (reportJson {} "mutations" excluded).getObjValD "diagnostics"
  let errors ← IO.ofExcept (failed.getArr?)
  check (errors.any (fun e => e.getObjValD "kind" == toJson "POSTCONDITION" &&
      e.getObjValD "observedResult" == toJson 0) &&
    excluded.findings.all (fun f => f.issue.tag != "NOT_TOTAL" || f.issue.clause.isNone))
    "résultat fautif absent ou précondition accusée à tort"
  let changed ← mutation (source.replace "fn f" "fn g")
  check (changed.findings.any (·.issue.tag == "REMOVED") && changed.changes.any
    (·.kind == "added")) "racine supprimée ou ajoutée non signalée"
  let signature ← mutation "module Api; fn f(x:Bool) -> Bool ensures same: result=x; {x}"
  check (signature.findings.any (·.issue.tag == "SIGNATURE_CHANGED")) "signature modifiée ignorée"
  let undecided ← mutation (source.replace "x>=0 and x<Limit::N" "as_int(x)+as_int(x)=as_int(1)")
  check (undecided.verdict == .indeterminate &&
    undecided.functions.any (·.classification == some "PROOF_NOT_FOUND")) "absence de preuve confondue avec une différence"
  -- Over the branch limits, and over 8,192 nodes of case split.
  let many := twiceIsOdd "x" 70
  let limited ← mutation (source.replace "x>=0 and x<Limit::N" many)
  check (limited.verdict == .indeterminate && limited.functions.any (·.classification == some "LIMIT"))
    "limite confondue avec une équivalence"
  let heavy := "bind a=as_int(x); bind b=a+a; bind c=b+b; bind d=c+c; bind e=d+d;
    bind f2=e+e; bind g=f2+f2; bind h=g+g; bind i=h+h; x>0 and i<=as_int(0)"
  let capped ← mutation (source.replace "x>=0 and x<Limit::N" heavy)
  check (capped.verdict == .indeterminate && capped.functions.any (·.classification == some "LIMIT") &&
    capped.findings.any (·.reason == some "ELIMINATION_LIMIT"))
    "budget d'élimination confondu avec une recherche sans dérivation"
  IO.FS.writeFile file (source.replace "{x}" "{true}")
  let .error error ← (Comparison.compareFiles original root true).run
    | throw <| IO.userError "mutation mal typée acceptée"
  check (error.classification == some "COMPILE_ERROR" && error.exitCode != 0)
    "erreur de compilation comptée comme réfutation"
  let weak := source.replace "result=x" "result>=x"
  IO.FS.writeFile file weak
  let baseline ← capture root tmp
  IO.FS.writeFile file (weak.replace "{x}" "{x+1}")
  let survivor ← obtain (Comparison.compareFiles baseline root true)
  check (survivor.functions.any (·.classification == some "DIFFERENT_ALLOWED") &&
    survivor.findings.any (fun f => f.witness.any (fun w => w.before != w.after)))
    "variation survivante non observée"

private def testRecordChanges (tmp : System.FilePath) : IO Unit := do
  let root := tmp / "layout"
  IO.FS.createDir root
  let src := "module Layout;
    record Item { count:I32, active:Bool }
    record Box { id:I32, item:Item }
    fn keep(x:Box) -> Box ensures same: result = x; { x }"
  let version := fun (program : String) => do
    IO.FS.writeFile (root / "Layout.pdl") program
    reopen (← capture root tmp)
  let original ← version src
  let changed ← version (src.replace "active:Bool" "available:Bool")
  let delta ← obtain (Comparison.analyze original changed false)
  check (delta.verdict == .refuted &&
    delta.changes.any (fun c => c.kind == "record" && c.name == "Layout::Item") &&
    delta.findings.any (·.issue.tag == "SIGNATURE_CHANGED")) "schéma imbriqué modifié sans rupture"
  let partialSpec := src.replace "result = x" "result.id = x.id and result.item.count = x.item.count"
  let weak ← version partialSpec
  let relaxed ← obtain (Comparison.analyze original weak false)
  let json := reportJson {verbose := true} "diff" relaxed
  let errors ← IO.ofExcept (json.getObjValAs? (Array Json) "diagnostics")
  let some err := errors.find? (fun e => e.getObjValD "kind" == .str "COMP-2")
    | throw <| IO.userError "affaiblissement d'un champ non détecté"
  let w := err.getObjValD "counterexample"
  let active := fun (v : Json) =>
    (((v.getObjValD "fields").getObjValD "item").getObjValD "fields").getObjValD "active"
  let x := (w.getObjValD "inputs").getObjValD "x"
  let y := w.getObjValD "candidate"
  check (json.getObjValD "schemaVersion" == .str "1.1" &&
    err.getObjValD "sourceVersion" == .str "baseline" &&
    x.getObjValD "type" == .str "Layout::Box" && y.getObjValD "type" == .str "Layout::Box" &&
    (active x).getBool?.isOk && (active y).getBool?.isOk && active x != active y)
    "témoin JSON de comparaison incomplet"
  let flipped ← version (partialSpec.replace "{ x }"
    "{ Box { id:x.id, item:Item { count:x.item.count, active:not x.item.active } } }")
  let mutation ← obtain (Comparison.analyze weak flipped true)
  check (mutation.verdict == .refuted &&
    mutation.functions.any (·.classification == some "DIFFERENT_ALLOWED") &&
    mutation.findings.any (fun f => f.issue.tag == "BEHAVIOR" && f.witness.any (fun w => w.before != w.after)))
    "mutation autorisée d'un champ imbriqué non détectée"

private def testPrerequisites (tmp : System.FilePath) : IO Unit := do
  let root := tmp / "prerequisites"
  IO.FS.createDir root
  let version := fun (clauses body : String) => do
    IO.FS.writeFile (root / "M.pdl") ("module M;\nfn f(n:I32) -> I32\n" ++ clauses ++ "\n{" ++ body ++ "}")
    reopen (← capture root tmp)
  -- True for every `n`, but its proof is over the branch limits, and over 8,192 nodes of case split.
  let many := s!"ensures p: not ({twiceIsOdd "n" 66}) or result = 1;"
  let limited ← version many "0"
  let faulty ← version "ensures p: result = 0;" "1"
  for mutation in [false, true] do
    for reverse in [false, true] do
      let (a,b) := if reverse then (faulty, limited) else (limited, faulty)
      let report ← obtain (Comparison.analyze a b mutation)
      let [f] := report.functions | throw <| IO.userError "une fonction attendue"
      check (report.verdict == .refuted && f.classification == some "PREREQUISITE_REFUTED" &&
        f.baseline == reverse && f.goals.any (fun g => g.id == "execution" && g.status == "REFUTED"))
        "A-01 : une limite masque un prérequis réfuté"
      check (f.diagnostics.any (fun d => d.baseline != reverse && d.reason == some "BRANCH_LIMIT" &&
          d.obligation == some "execution") &&
        f.diagnostics.any (fun d => d.baseline == reverse && d.issue.tag == "POSTCONDITION" &&
          d.issue.clause.map (·.text) == some "p" && d.issue.observedResult == some (.num 1) &&
          d.witness.any (·.allowed == [.num 0])) &&
        f.diagnostics.all (·.obligation != some "unique"))
        "A-01 : motif, témoin ou version du diagnostic incorrect"
      let text := reportText {} report
      check (text.contains "Version de référence :" && text.contains "Version proposée :" &&
        text.contains "P1102" && text.contains "BRANCH_LIMIT")
        "A-01 : le rendu ne distingue pas les deux versions"
  let weak ← version "ensures p: result = 0 or result = 1;" "0"
  let pending ← obtain (Comparison.analyze limited weak false)
  check (pending.verdict == .indeterminate && pending.functions.any (·.classification == some "LIMIT"))
    "l'unicité n'est pas un prérequis de comparaison"

/-- A mistake in a program that uses vectors or `iterate` is not a failure of the tools. -/
private def testVectorMessages : IO Unit := do
  for (tag, code, detail) in [("VECTOR_INDEX", "P1801", "indice hors vecteur"),
      ("ITERATE_COUNT", "P1802", "nombre d'itérations négatif"), ("VECTOR_LIMIT", "P1803", "Vec[I32]"),
      ("VECTOR_SCOPE", "P1804", "égalité vectorielle non prise en charge"),
      ("ITERATE_SCOPE", "P1804", "iterate réservé au corps d'une fonction"),
      ("READER_VECTOR_UNSUPPORTED", "P1805", "vecteur expérimental"),
      ("READER_ITERATE_UNSUPPORTED", "P1805", "parcours expérimental")] do
    for language in [Language.fr, Language.en] do
      let m := message {language} tag
      check (m.code == code && m.category != "infrastructure") s!"{tag} sans entrée au catalogue"
    let json := failureJson {language := .en} "run" {issue := {tag, detail}, exitCode := 2}
    let ds ← IO.ofExcept (json.getObjValAs? (Array Json) "diagnostics")
    let some item := ds[0]? | throw <| IO.userError "diagnostic JSON manquant"
    check (item.getObjValD "detail" != toJson detail || detail == "Vec[I32]") s!"{tag} : détail resté en français"

/-- The error of a program that the compiler refuses, or of a call that `run` refuses. -/
private def refusal (body : String) (args : List String := []) : IO Issue := do
  let source := "module V; fn f(v: Vec[I32]) -> I32 { " ++ body ++ " }"
  let result := do (← build [← parseSource "V.pdl" source]).run "V::f" args
  let .error issue := result | throw <| IO.userError s!"accepté : {body}"
  return issue

private def testVectorRefusals : IO Unit := do
  for (body, tag, expected, actual) in [("vec_length[1]", "TYPE", "Vec[I32]", "I32"),
      ("vec_get[v]", "ARITY", "2", "1"), ("vec_get[v, true]", "TYPE", "I32", "Bool")] do
    let e ← refusal body
    check (e.tag == tag && e.expected == some expected && e.actual == some actual) s!"{body} : {e.tag}"
  check ((← refusal "if v < v then 1 else 0").tag == "TYPE") "ordre sur des vecteurs"
  check ((← refusal "if v = v then 1 else 0").tag == "VECTOR_SCOPE") "égalité de vecteurs"
  check ((← refusal "0" ["[1,2]"]).tag == "ARGUMENT") "argument vectoriel mal écrit"
  let long := "vec[" ++ String.intercalate "," (List.replicate (maxVectorItems + 1) "0") ++ "]"
  check ((← refusal "0" [long]).tag == "VECTOR_LIMIT") "argument vectoriel trop long"

/-- `prove` on a valid program that the official checker does not support yet. -/
private def testUnsupportedProof (tmp : System.FilePath) : IO Unit := do
  for (name, kind, body) in [("vector", "READER_VECTOR_UNSUPPORTED", "fn f(v: Vec[I32]) -> I32 { vec_length[v] }"),
      ("iterate", "READER_ITERATE_UNSUPPORTED", "fn f() -> I32 { iterate[2, 0, i, s, s + i] }")] do
    let root := tmp / name
    IO.FS.createDirAll (root / "sources")
    IO.FS.createDirAll (root / "out")
    IO.FS.writeFile (root / "sources" / "V.pdl") ("module V;\n" ++ body ++ "\n")
    let path ← capture (root / "sources") (root / "out")
    let output ← IO.mkRef ({} : IO.FS.Stream.Buffer)
    let previous ← IO.setStdout (IO.FS.Stream.ofBuffer output)
    let code ← try
        Command.run "prove" ["--format", "json", "--lang", "en"] fun _ => do
          discard <| Search.generate (← reopen path)
          return .plain "accepted"
      finally discard <| IO.setStdout previous
    let json ← IO.ofExcept (Json.parse (String.fromUTF8! (← output.get).data))
    let ds ← IO.ofExcept (json.getObjValAs? (Array Json) "diagnostics")
    let some item := ds[0]? | throw <| IO.userError "diagnostic JSON manquant"
    check (code == 2 && item.getObjValD "kind" == toJson kind && item.getObjValD "code" == toJson "P1805" &&
      item.getObjValD "category" == toJson "proof" && item.getObjValD "status" == toJson "INDETERMINATE" &&
      (item.getObjValD "detail").compress.contains "not supported") s!"{name} : {json.compress}"

def main : IO Unit := IO.FS.withTempDir fun tmp => do
  testVectorMessages
  testVectorRefusals
  testUnsupportedProof tmp
  testOptions
  testViews tmp
  testComparisons tmp
  testPrerequisites tmp
  testRecordChanges tmp
  IO.println "Pendula 1F : sélecteur, diagnostics, comparaison et mutations conformes"
