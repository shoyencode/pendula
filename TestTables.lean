import Pendula.Proof.Search
import Pendula.Proof.Replay
import Pendula.Proof.Comparison
import Pendula.Diagnostics
import Pendula.Approval

set_option autoImplicit false

open Pendula Pendula.Front Pendula.Proof Pendula.Snapshot

private def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw <| IO.userError s!"{System.Platform.target} 2E::{label}"

private def checked {α : Type} (action : Control α) : IO α := do
  match ← action.run with
  | .ok value => return value
  | .error failure => throw <| IO.userError s!"{System.Platform.target} 2E : {failure.issue}"

private def compile (text : String) : Except Issue UnitK := do
  build [← parseSource "Temoin.pdl" text]

private def run (unit : UnitK) (label name : String) (args : List String) (expected : Value) :
    IO Unit := do
  match unit.run s!"Temoin::{name}" args with
  | .error e => throw <| IO.userError s!"{System.Platform.target} 2E::{label} : {e}"
  | .ok actual =>
    check s!"{name}::{label} attendu {expected.render}, obtenu {actual.render}" (actual == expected)

private def reject {α : Type} (label : String) (out : Except Issue α) : IO Unit := do
  match out with
  | .ok _ => throw <| IO.userError s!"{System.Platform.target} 2E::{label} : acceptation inattendue"
  | .error e => check s!"{label} : diagnostic interne ou absent" (!e.tag.isEmpty && e.tag != "INTERNAL")

private def table (entries : List TableEntry) : Value := .table "Temoin::T" entries
private def pair (q h : Int) : Value :=
  .record "Temoin::Paire" [("quantite", .num q), ("titulaire", .num h)]

private def testExecution (u : UnitK) : IO Unit := do
  let empty := table []
  let one := table [⟨-1, 0, 0⟩]
  let full := table [⟨-1, 0, 0⟩, ⟨1, 2, 7⟩]
  let replaced := table [⟨0, 4, 9⟩, ⟨1, 2, 7⟩]
  run u "vide" "vide" [] empty
  run u "absence" "lire" [empty.render, "-1"] (.failure "Absent")
  run u "insertion-zero" "inserer" [empty.render, "-1", "0", "0"] (.success one)
  run u "presence-zero" "lire" [one.render, "-1"] (.success (pair 0 0))
  run u "derniere-place" "inserer" [one.render, "1", "2", "7"] (.success full)
  run u "pleine" "inserer" [full.render, "0", "4", "9"] (.failure "Pleine")
  run u "doublon-prioritaire" "inserer" [full.render, "1", "99", "99"] (.failure "Doublon")
  run u "conservation-apres-refus" "lire" [full.render, "1"] (.success (pair 2 7))
  run u "retrait-absent" "retirer" [full.render, "0"] (.failure "Absent")
  run u "conservation-retrait-absent" "lire" [full.render, "-1"] (.success (pair 0 0))
  let after := table [⟨1, 2, 7⟩]
  run u "retrait-present" "retirer" [full.render, "-1"] (.success after)
  run u "place-liberee" "inserer" [after.render, "0", "4", "9"] (.success replaced)
  let first ← IO.ofExcept (u.run "Temoin::inserer" [empty.render, "1", "2", "7"])
  let .success reverseOne := first | throw <| IO.userError "2E::ordre-inverse : premier ajout refusé"
  let second ← IO.ofExcept (u.run "Temoin::inserer" [reverseOne.render, "-1", "0", "0"])
  check "ordre-inverse-rendu-canonique" (second == .success full && second.render == (Value.success full).render)
  run u "egalite-ordre" "egale" [full.render, "Temoin::T[1:(2,7),-1:(0,0)]"] (.truth true)
  run u "egalite-titulaire" "egale" [full.render, "Temoin::T[-1:(0,0),1:(2,8)]"] (.truth false)
  let extremes := table [⟨-2147483648, -2147483648, 2147483647⟩,
    ⟨2147483647, 2147483647, -2147483648⟩]
  run u "ordre-signe-extremes" "inserer"
    ["Temoin::T[2147483647:(2147483647,-2147483648)]", "-2147483648", "-2147483648", "2147483647"]
    (.success extremes)
  run u "lecture-extremes" "lire" [extremes.render, "-2147483648"]
    (.success (pair (-2147483648) 2147483647))
  for bad in ["Autre::T[]", "Temoin::T[0:(0,0),0:(1,1)]",
      "Temoin::T[-1:(0,0),0:(0,0),1:(0,0)]", "Temoin::T[2147483648:(0,0)]",
      "Temoin::T[1:(0,0),]"] do
    reject s!"argument::{bad}" (u.run "Temoin::lire" [bad, "0"])

private def testFrontend (source : String) : IO Unit := do
  for cap in ["0", "1", "3", "02", "-2", "1+1"] do
    reject s!"capacite::{cap}" (compile (source.replace "T[2]" s!"T[{cap}]"))
  reject "table-en-champ" (compile
    "module Temoin; record Paire { quantite:I32, titulaire:I32 } record Box { t:T } table T[2] of Paire;")
  reject "charge-isomorphe-nominale" (compile
    "module Temoin; record Paire { quantite:I32, titulaire:I32 } record Autre { quantite:I32, titulaire:I32 }
     table T[2] of Paire; fn f(t:T,k:I32) -> Result<Autre,Absent> { table_get[t,k] }")
  reject "charge-malformee" (compile
    "module Temoin; record Paire { quantite:I32, titulaire:Bool } table T[2] of Paire;")

private def rejection (label reason : String) (result : Except Failure Report) : IO Unit := do
  match result with
  | .error failure =>
    check s!"{label} : {failure.issue}"
      (failure.exitCode == 3 && failure.issue.tag == "CERT_REJECTED" && failure.issue.detail == reason)
  | .ok _ => throw <| IO.userError s!"{System.Platform.target} 2E::{label} : certificat accepté"

private def testProfiles (tmp : System.FilePath) : IO Unit := do
  let tablePath ← capture "examples-tables" tmp
  let f ← reopen tablePath
  check "capture-2E.1" (f.package.profile == tableProfile)
  check "preuve-2.3" (formatFor f == tableFormatVersion)
  let cert : Certificate := ⟨tableFormatVersion, f.id, ← sha256 f.unit.render, []⟩
  check "certificat-2.3" (cert.format == tableFormatVersion)
  discard <| IO.ofExcept (Certificate.decode cert.encode (some tableFormatVersion))
  for old in [formatVersion, recordFormatVersion] do
    rejection s!"profil-croise::{old}" "SNAPSHOT_OR_PROFILE" (← (replay f {cert with format := old}).run)
    check s!"decode-profil-croise::{old}"
      (!(Certificate.decode {cert with format := old}.encode (some tableFormatVersion)).isOk)
  for old in [profile, recordProfile] do
    let bytes := (Lean.toJson {f.package with profile := old}).compress
    let wrong := tmp / s!"{← sha256 bytes}.pds"
    IO.FS.writeFile wrong bytes
    match ← (reopen wrong).toBaseIO with
    | .error e => check "capture-profil-croise" (e.toString.contains "PROFILE_CHANGED")
    | .ok _ => throw <| IO.userError "2E::capture-profil-croise : capture acceptée"
  let scalar ← reopen (← capture "examples-precise" tmp)
  let historic : Certificate := ⟨formatFor scalar, scalar.id, ← sha256 scalar.unit.render, []⟩
  rejection "etiquette-2.3-sur-scalaire" "SNAPSHOT_OR_PROFILE"
    (← (replay scalar {historic with format := tableFormatVersion}).run)
  rejection "scalaire-reetiquete-tables" "K_SUBJECT"
    (← (replay f {historic with format := tableFormatVersion, snapshot := f.id}).run)
  rejection "tables-reetiquete-scalaire" "K_SUBJECT"
    (← (replay scalar {cert with format := formatFor scalar, snapshot := scalar.id}).run)
  for mutation in [false, true] do
    for action in [Comparison.analyze f f mutation,
        Comparison.compareFiles tablePath (tmp / "absent") mutation] do
      match ← action.run with
      | .error failure =>
        check "comparaison-tables-hors-profil"
          (failure.exitCode == 2 && failure.issue.tag == "TABLE_COMPARISON_UNSUPPORTED" &&
            failure.tableUnit.any (fun unit => unit.render == f.unit.render))
      | .ok _ => throw <| IO.userError "2E::comparaison-tables : verdict interdit"
  match ← (Approval.reference f "test" 1).toBaseIO with
  | .error e => check "reference-hors-profil" (e.toString.contains tableUnsupported)
  | .ok _ => throw <| IO.userError "2E::reference-tables : proposition interdite"
  match ← (Approval.checkAt (tmp / "autorite-absente") tablePath "examples-tables").toBaseIO with
  | .error e => check "check-hors-profil" (e.toString.contains tableUnsupported)
  | .ok _ => throw <| IO.userError "2E::check-tables : approbation interdite"
  let goals ← IO.ofExcept (obligations f)
  let some goal := goals.find? (·.decl.name.text == "Temoin::lire")
    | throw <| IO.userError "2E::lire : obligation absente"
  let z := TableLayout.zeroI32
  let valid : List Nat := [0, z, z, z, z, z, z, z, z, z, 0, z, z, 0]
  let evidence : Record := {
    name := "Temoin::lire", domain := .witness valid, violation := .unknown,
    undefinedPost := .unknown, ambiguous := .unknown, alternative := none }
  let env ← Kernel.environment
  let result ← (Kernel.replay env goal evidence).run
  check "noyau-temoin-valide-ouvert" (match result with | .ok strict => !strict | .error _ => false)
  for (label, bad) in [
    ("trop-court", valid.drop 1),
    ("trop-long", valid ++ [0]),
    ("longueur", [3, z, z, z, z, z, z, z, z, z, 0, z, z, 0]),
    ("padding", [0, z+1, z, z, z, z, z, z, z, z, 0, z, z, 0]),
    ("tri", [2, z+1, z, z, z, z, z, z, z, z, 0, z, z, 0]),
    ("doublon", [2, z, z, z, z, z, z, z, z, z, 0, z, z, 0])
  ] do
    let result ← (Kernel.replay env goal {evidence with domain := .witness bad}).run
    check s!"noyau-temoin::{label}" (match result with
      | .error failure => failure.exitCode == 3
      | .ok _ => false)

private def testWitnesses (u : UnitK) : IO Unit := do
  let some d := u.program.find? (·.name.text == "Temoin::lire")
    | throw <| IO.userError "2E::lire : déclaration absente"
  let z := TableLayout.zeroI32
  let empty : List Nat := [0, z, z, z, z, z, z, z, z, z, 0, z, z, 0]
  let one : List Nat := [1, z, z, z, z, z, z, z, z, z, 0, z, z, 0]
  let w0 ← IO.ofExcept (inputs d empty)
  let w1 ← IO.ofExcept (inputs d one)
  check "temoin-vide" (w0.inputs == [("t", table []), ("k", .num 0)])
  check "temoin-zero-present" (w1.inputs == [("t", table [⟨0, 0, 0⟩]), ("k", .num 0)])
  for (label, bad) in [
    ("longueur", [3, z, z, z, z, z, z, z, z, z, 0, z, z, 0]),
    ("padding", [0, z+1, z, z, z, z, z, z, z, z, 0, z, z, 0]),
    ("tri", [2, z+1, z, z, z, z, z, z, z, z, 0, z, z, 0]),
    ("doublon", [2, z, z, z, z, z, z, z, z, z, 0, z, z, 0])
  ] do
    check s!"temoin::{label}" (!(inputs d bad).isOk)

private def widthDecl (source : String) (extra : Nat) : IO (Decl Ty) := do
  let bools := String.intercalate ", " ((List.range extra).map fun i => s!"b{i}: Bool")
  let extended := source.replace "h: I32) -> Result<T, Doublon, Pleine>"
    s!"h: I32, {bools}) -> Result<T, Doublon, Pleine>"
  let unit ← IO.ofExcept (compile extended)
  let some insert := unit.program.find? (·.name.text == "Temoin::inserer")
    | throw <| IO.userError "2E::inserer : déclaration absente"
  return insert

private def testWidth (source : String) : IO Unit := do
  let atLimit ← widthDecl source 6
  let over ← widthDecl source 7
  check "largeur-32" (atLimit.totalSlots == 32)
  check "largeur-33" (over.totalSlots == 33)
  let model : Model := {
    entry := .stop (.returned (.flag (.lit true)))
    checkedBody := .stop (.returned (.flag (.lit true)))
    left := .stop .outside
    right := .stop .outside }
  let obligation : Obligation := ⟨atLimit, model, #[], true⟩
  let answer : Record := {
    name := atLimit.name.text, domain := .unknown, violation := .closed [],
    undefinedPost := .unknown, ambiguous := .unknown, alternative := none }
  let env ← Kernel.environment
  let atResult ← (Kernel.replay env obligation answer).run
  check "fermeture-32-permise-sans-strict" (match atResult with
    | .ok strict => !strict
    | .error _ => false)
  let aboveResult ← (Kernel.replay env {obligation with decl := over} answer).run
  check "fermeture-33-refusee" (match aboveResult with
    | .error failure => failure.exitCode == 2 && failure.issue.tag == "INPUT_LIMIT"
    | .ok _ => false)

private def testJson : IO Unit := do
  let source := (System.FilePath.mk "examples-tables" / "Temoin.pdl").toString
  for (name, args, expected) in [
    ("vide", ([] : List String), "{\"kind\":\"table\",\"type\":\"Temoin::T\",\"entries\":[]}"),
    ("lire", ["Temoin::T[-1:(0,0)]", "-1"],
      "{\"kind\":\"ok\",\"value\":{\"kind\":\"record\",\"type\":\"Temoin::Paire\",\"fields\":{\"quantite\":0,\"titulaire\":0}}}"),
    ("inserer", ["Temoin::T[-1:(0,0),1:(2,7)]", "1", "99", "99"],
      "{\"kind\":\"error\",\"reason\":\"Doublon\"}")
  ] do
    let expected ← IO.ofExcept (Lean.Json.parse expected)
    let mut previous : Option (List Lean.Json) := none
    for language in ["fr", "en"] do
      let cmd := #["env", "lean", "--run", "Main.lean", "run", "--format", "json",
        "--lang", language, s!"Temoin::{name}", source, "--"] ++ args.toArray
      let output ← IO.Process.output {cmd := "lake", args := cmd}
      check s!"json::{name}::{language}::processus" (output.exitCode == 0)
      let json ← IO.ofExcept (Lean.Json.parse output.stdout)
      check s!"json::{name}::{language}::version" (json.getObjValD "schemaVersion" == .str "1.3")
      check s!"json::{name}::{language}::resultat" (json.getObjValD "result" == expected)
      let tables ← IO.ofExcept (Lean.Json.parse
        "[{\"name\":\"Temoin::T\",\"capacity\":2,\"payload\":\"Temoin::Paire\"}]")
      check s!"json::{name}::{language}::tables" (json.getObjValD "tables" == tables)
      let facts := ["schemaVersion", "command", "status", "exitCode", "result", "tables"].map json.getObjValD
      if let some prior := previous then check s!"json::{name}::parite" (facts == prior)
      previous := some facts

private def cli (entry : String) (args : List String) (code : UInt32) : IO Lean.Json := do
  let out ← IO.Process.output {cmd := "lake", args := #["env", "lean", "--run", entry] ++ args.toArray}
  check s!"{args} : code {out.exitCode}, attendu {code}\n{out.stdout}\n{out.stderr}" (out.exitCode == code)
  let json ← IO.ofExcept (Lean.Json.parse out.stdout)
  check s!"{args} : code JSON" (json.getObjValD "exitCode" == Lean.toJson code.toNat)
  return json

private def caseSource (tmp : System.FilePath) (name body : String) : IO System.FilePath := do
  let root := tmp / name
  IO.FS.createDir root
  IO.FS.writeFile (root / s!"{name}.pdl") body
  return root

private def tableHeader (name : String) : String :=
  s!"module {name};\nrecord Paire \{ quantite: I32, titulaire: I32 }\ntable T[2] of Paire;\n"

private def testProofLimit (tmp : System.FilePath) : IO Unit := do
  let root ← caseSource tmp "Limite" (tableHeader "Limite" ++ "
    fn ordre_egal() -> Bool
      ensures vrai: result = true;
      ensures w0: result implies result;
      ensures w1: result implies result;
      ensures w2: result implies result;
      ensures w3: result implies result;
      ensures w4: result implies result;
      ensures w5: result implies result;
      ensures w6: result implies result;
      ensures w7: result implies result;
    {
      case table_insert[table_empty[T], 1, 2, 3] {
        ok(bind a) => case table_insert[a, -1, 0, 0] {
          ok(bind x) => case table_insert[table_empty[T], -1, 0, 0] {
            ok(bind b) => case table_insert[b, 1, 2, 3] {
              ok(bind y) => x = y;
              error(Doublon) => false;
              error(Pleine) => false;
            };
            error(Doublon) => false;
            error(Pleine) => false;
          };
          error(Doublon) => false;
          error(Pleine) => false;
        };
        error(Doublon) => false;
        error(Pleine) => false;
      }
    }")
  let snapshot ← capture root tmp
  let cert := tmp / "limite.pcert"
  let prove := fun (pkg : System.FilePath) => cli "Main.lean"
    ["prove", "--format", "json", pkg.toString, cert.toString, root.toString] 2
  let expectedTables := Lean.Json.arr #[Lean.Json.mkObj [
    ("name", .str "Limite::T"), ("capacity", Lean.toJson (2 : Nat)), ("payload", .str "Limite::Paire")]]
  let assertFailure := fun (json : Lean.Json) (schema kind : String) => do
    check s!"Limite::ordre_egal::vrai::{kind} : enveloppe"
      (json.getObjValD "schemaVersion" == .str schema &&
        json.getObjValD "status" == .str "INDETERMINATE")
    let #[finding] ← IO.ofExcept ((json.getObjValD "diagnostics").getArr?)
      | throw <| IO.userError s!"{kind} : diagnostic unique attendu"
    check s!"{kind} : diagnostic" (finding.getObjValD "kind" == .str kind)
    if schema == "1.3" then
      check s!"{kind} : contexte tabulaire" (json.getObjValD "tables" == expectedTables &&
        json.getObjValD "snapshotProfile" == .str tableProfile)
    else
      check s!"{kind} : pas de profil identifié"
        (!(json.getObjVal? "tables").isOk && !(json.getObjVal? "snapshotProfile").isOk)
    check s!"{kind} : pas de certificat" (!(← cert.pathExists))
    return finding
  let finding ← assertFailure (← prove snapshot) "1.3" "SYMBOLIC_LIMIT"
  check "Limite::ordre_egal::vrai : raison" (finding.getObjValD "reason" == .str "SYMBOLIC_LIMIT")
  let invalid := tmp / "invalide.pds"
  IO.FS.writeFile invalid "{}"
  discard <| assertFailure (← prove invalid) "1.0" "IO"
  IO.FS.writeFile (root / "Limite.pdl") (tableHeader "Limite")
  discard <| assertFailure (← prove snapshot) "1.3" "STALE"
  let historic ← capture "examples-precise" tmp
  discard <| assertFailure (← prove historic) "1.0" "STALE"

private def testProofSemantics (tmp : System.FilePath) : IO Unit := do
  let strict ← caseSource tmp "Strict" (tableHeader "Strict" ++ "
    fn refus_sans_effet(t: T, k: I32, q: I32, h: I32) -> Bool
      ensures vrai: result = true;
    {
      case table_insert[t, k, q, h] {
        ok(bind n) => true;
        error(Doublon) => case table_get[t, k] {
          ok(bind p) => true;
          error(Absent) => false;
        };
        error(Pleine) => case table_get[t, k] {
          ok(bind p) => false;
          error(Absent) => true;
        };
      }
    }")
  let refuted ← caseSource tmp "Refute" (tableHeader "Refute" ++ "
    fn presente_faux(t: T, k: I32) -> Bool
      ensures faux: result = false;
    {
      case table_get[t, k] {
        ok(bind p) => true;
        error(Absent) => false;
      }
    }")
  for (root, name, fn, status, code) in [
    (strict, "Strict", "Strict::refus_sans_effet", "PROVED", (0 : UInt32)),
    (refuted, "Refute", "Refute::presente_faux", "REFUTED", 1)
  ] do
    let snapshot ← capture root tmp
    let cert := tmp / s!"{name}.pcert"
    let args := ["--format", "json", "--verbose", snapshot.toString, cert.toString, root.toString]
    let producer ← cli "Main.lean" ("prove" :: args) code
    let reader ← cli "Verify.lean" args code
    check s!"{fn} : verdict" (reader.getObjValD "status" == .str status)
    check s!"{fn} : profils" (reader.getObjValD "schemaVersion" == .str "1.3" &&
      reader.getObjValD "profile" == .str tableFormatVersion &&
      reader.getObjValD "snapshotProfile" == .str tableProfile)
    let fields := ["status", "exitCode", "snapshot", "subject", "profile", "snapshotProfile",
      "schemaVersion", "tables", "functions", "diagnostics"]
    check s!"{fn} : parité producteur/lecteur" (fields.map producer.getObjValD == fields.map reader.getObjValD)
    if code == 1 then
      let diagnostics ← IO.ofExcept ((reader.getObjValD "diagnostics").getArr?)
      check s!"{fn}::faux : violation concrète avec témoin"
        (diagnostics.any fun d => d.getObjValD "kind" == .str "POSTCONDITION" &&
          d.getObjValD "function" == .str fn && d.getObjValD "clause" == .str "faux" &&
          d.getObjValD "observedResult" == .bool true &&
          d.getObjValD "counterexample" != .null)
  let u ← IO.ofExcept (build [← IO.ofExcept
      (parseSource "Strict.pdl" (← IO.FS.readFile (strict / "Strict.pdl")))])
  for key in ["1", "0"] do
    let value ← IO.ofExcept (u.run "Strict::refus_sans_effet" ["Strict::T[-1:(0,0),1:(2,7)]", key, "99", "99"])
    check s!"Strict::refus_sans_effet::vrai : table pleine, clé {key}" (value == .truth true)

def main : IO Unit := IO.FS.withTempDir fun tmp => do
  let source ← IO.FS.readFile "examples-tables/Temoin.pdl"
  testFrontend source
  let unit ← IO.ofExcept (compile source)
  testExecution unit
  testWitnesses unit
  testWidth source
  testProfiles tmp
  testJson
  testProofLimit tmp
  testProofSemantics tmp
  IO.println s!"{System.Platform.target} 2E : tables, témoins, profils et preuves conformes"
