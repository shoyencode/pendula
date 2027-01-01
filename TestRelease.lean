import Pendula.Snapshot

set_option autoImplicit false

open System
open Lean (Json toJson)
open Pendula.Snapshot (readRegular sha256)

private def windows := "x86_64-w64-windows-gnu"
private def linux := "x86_64-unknown-linux-gnu"

structure Example where
  dir : String
  snapshot : String
  subject : String
  code : UInt32
  historicalCert : Option String

-- Pinned independently of the CLI and the incoming reports. No paths from
-- an exchanged report are used for file access.
private def weak : Example := ⟨"examples",
  "7b235ab6f6e1b8cc4ac8b21179637f070151583c84c2eb2eedf73a562ac7bd5e",
  "ac328eb0c88ecafb5b845ca0a13d8a979bb0ce0dce646fa7d4b5f8a2f4d0efe0", 1,
  some "f8f5a9f9c9ce5b5a87e69098ee78b13dc8eecc57831854f6850e655a41f32bfb"⟩
private def strict : Example := ⟨"examples-precise",
  "e61675db927c16c04e2e4ed1bd13e169f6a7e241f2e7a63fc4de62f2c772b340",
  "323588b8def1fdaf03deb9fd913f99644f5c5b8c1b7fb57998d20f125f7f2a8c", 0,
  some "f4e15903209c9b770450ad3184c82af2091735ed4f4dfb38201fc92e832aeba7"⟩
private def records : Example := ⟨"examples-records",
  "6f5ed690b12db97977ce2147897206b30a3ed2b2cd7faac206e4a5fe16ff7b1e",
  "8fddba158832703abc94e34f036b346f3f4a4e90adbe33c9edbd9436a77eb4f4", 0, none⟩

private def libraries := [strict, weak, records]

private def check (ok : Bool) (detail : String) : IO Unit :=
  unless ok do throw <| IO.userError detail

private def run (cmd : String) (args : Array String) (code : UInt32) : IO String := do
  let p ← IO.Process.output {cmd, args}
  check (p.exitCode == code && p.stderr.isEmpty)
    s!"{cmd} {args} : code {p.exitCode}, attendu {code}\n{p.stderr}\n{p.stdout.take 500}"
  return p.stdout

private def cli (cmd : String) (args : Array String) (code : UInt32) (schema := "1.0") : IO Json := do
  let flags := #[cmd, "--format", "json", "--verbose", "--lang", "en"] ++ args
  let text ← if Platform.isWindows then
      run "C:\\Windows\\System32\\WindowsPowerShell\\v1.0\\powershell.exe"
        (#["-NoProfile", "-NonInteractive", "-File", "pendula.ps1"] ++ flags) code
    else run "/usr/bin/bash" (#["pendula.sh"] ++ flags) code
  let j ← IO.ofExcept (Json.parse text)
  check (j.getObjValD "command" == toJson cmd && j.getObjValD "exitCode" == toJson code.toNat &&
    j.getObjValD "host" == toJson Platform.target && j.getObjValD "schemaVersion" == .str schema &&
    j.getObjValD "publication" == .bool false) s!"CLI_REPORT: {cmd}"
  return j

private def validate (j : Json) (e : Example) (host command : String) : IO Unit := do
  let verdict := if e.code == 0 then "PROVED" else "REFUTED"
  let structured := e.dir == records.dir
  let profile := if structured then "pendula-proof/2.2:library:strict:records:axioms=none"
    else "pendula-proof/2.1:library:strict:axioms=none"
  let get := j.getObjValD
  check (get "host" == toJson host && get "command" == toJson command &&
    get "status" == toJson verdict && get "exitCode" == toJson e.code.toNat &&
    get "subject" == toJson e.subject && get "snapshot" == toJson e.snapshot &&
    get "scope" == .str "library" && get "target" == .str "K/2" &&
    get "axioms" == .arr #[] && get "approval" == .str "unchecked" &&
    get "publication" == .bool false && get "toolchain" == .str "4.37.1" &&
    get "schemaVersion" == .str (if structured then "1.1" else "1.0") && get "profile" == .str profile)
    s!"IDENTITY_OR_VERDICT: {host} {e.dir}"
  let ds ← IO.ofExcept (j.getObjValAs? (Array Json) "diagnostics")
  let fs ← IO.ofExcept (j.getObjValAs? (Array Json) "functions")
  if structured then
    check (fs.map (·.getObjValD "name") == #[
      .str "Capteur::relever", .str "Capteur::extraire", .str "Capteur::lire"]) "RECORD_FUNCTIONS"
    let layouts ← IO.ofExcept (j.getObjValAs? (Array Json) "records")
    check (layouts.map (·.getObjValD "name") == #[.str "Mesures::Lecture", .str "Capteur::Releve"])
      "RECORD_LAYOUTS"
    for layout in layouts, expected in [
        [("valeur", "I32"), ("valide", "Bool")],
        [("numero", "I32"), ("lecture", "Mesures::Lecture")]] do
      let fields ← IO.ofExcept (layout.getObjValAs? (Array Json) "fields")
      check (fields.toList.map (fun f => (f.getObjValD "name", f.getObjValD "type")) ==
        expected.map (fun (k, t) => (Json.str k, Json.str t))) "RECORD_FIELDS"
    for f in fs, label in ["contenu", "exacte", "decision"] do
      let clauses ← IO.ofExcept (f.getObjValAs? (Array Json) "clauses")
      check (clauses.map (·.getObjValD "label") == #[.str label]) "RECORD_CLAUSE"
      let goals ← IO.ofExcept (f.getObjValAs? (Array Json) "obligations")
      check (goals.map (·.getObjValD "id") == #[
        .str "domain_inhabited", .str "total_correctness", .str "postconditions_defined",
        .str "result_uniqueness"] && goals.map (·.getObjValD "status") == #[
        .str "INHABITED", .str "PROVED", .str "PROVED", .str "PROVED"]) "RECORD_OBLIGATIONS"
  else
    check (fs.size == (if e.code == 0 then 2 else 4)) "FUNCTION_INVENTORY"
  if e.code == 0 then
    check (ds.isEmpty && fs.all (fun f => f.getObjValD "status" == .str "PROVED")) "STRICT"
  else
    let #[d] := ds | throw (IO.userError "P1001 attendu seul")
    let w := d.getObjValD "counterexample"
    let ys ← IO.ofExcept (w.getObjValAs? (List Int) "allowedResults")
    check (d.getObjValD "code" == .str "P1001" && d.getObjValD "clause" == .str "monotone" &&
      d.getObjValD "function" == .str "Demo::incrementOrKeep" &&
      (w.getObjValD "inputs").getObjValD "n" == toJson 0 && ys.mergeSort == [0,1]) "WITNESS"

private def readReport (dir : FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← readRegular (dir / "receipt.json")))

private def comparable (j : Json) : Json :=
  (j.setObjVal! "host" .null).setObjVal! "command" .null

private def suites := ["TestReplay", "TestCompiler", "TestIntegrity", "TestProof", "TestDiagnostics", "TestRecords"]

private def runCorpus (out : FilePath) : IO Unit := do
  for name in suites do
    let log ← run "lake" #["--no-cache", "env", (← IO.appPath).toString, "-DwarningAsError=true",
      "--run", name ++ ".lean"] 0
    check (!log.trimAscii.isEmpty) s!"EMPTY_OUTPUT: {name}"
    IO.FS.writeFile (out / (name ++ ".txt")) log
    IO.println s!"{name} OK"
  let path := (FilePath.mk "examples" / "Demo.pdl").toString
  let r ← cli "run" #["Demo::maximum", path, "--", "2", "3"] 0
  check (r.getObjValD "result" == .str "3" && r.getObjValD "proof" == .str "none") "RUN"
  let dir := FilePath.mk "examples-records"
  let files := #[(dir / "Mesures.pdl").toString, (dir / "Capteur.pdl").toString, "--"]
  let sample := "Capteur::Releve{numero:7,lecture:Mesures::Lecture{valeur:-2,valide:true}}"
  for (name, args, expected) in [
      ("relever", #["7", "-2", "true"], sample),
      ("extraire", #[sample], "-2"),
      ("lire", #[sample], "ok(Mesures::Lecture{valeur:-2,valide:true})"),
      ("lire", #[sample.replace "true" "false"], "error(Invalide)")] do
    let value ← cli "run" (#[s!"Capteur::{name}"] ++ files ++ args) 0
    check (value.getObjValD "result" == .str expected && value.getObjValD "proof" == .str "none")
      s!"RUN: {name}"

private def receive (out : FilePath) (peer : Option FilePath) : IO Unit := do
  let archive ← readRegular "package.sha256"
  check (archive.length == 64 && archive.toList.all Char.isHexDigit) "PACKAGE_ID"
  IO.FS.createDir out
  let start ← IO.monoMsNow
  let reader := peer.isSome
  for file in ["Main.lean", "Pendula/Proof/Search.lean", "Pendula/Proof/Comparison.lean",
      "Pendula/Proof/ComparisonCore.lean",
      ".lake/build/lib/lean/Pendula/Proof/Search.olean"] do
    check ((← FilePath.pathExists file) != reader) s!"INSTALL_ROLE: {file}"
  let doctor ← cli "doctor" #[] 0
  let startup := (← IO.monoMsNow) - start
  let prior ← match peer with
    | none => runCorpus out; pure Json.null
    | some dir => readReport dir
  let command := if reader then "verify" else "prove"
  let dir := peer.getD out
  let mut fields := [("package", toJson archive), ("doctor", doctor), ("doctorMs", toJson startup),
    ("publication", .bool false)]
  for e in libraries do
    let pkg := dir / (e.snapshot ++ ".pds")
    if !reader then
      let snapshot ← cli "snapshot" #[e.dir, out.toString] 0
      check (snapshot.getObjValD "result" == toJson pkg.toString) s!"SNAPSHOT: {pkg}"
    let cert := dir / (e.dir ++ ".pcert")
    let before ← IO.monoMsNow
    let j ← cli command #[pkg.toString, cert.toString, e.dir] e.code
      (if e.dir == records.dir then "1.1" else "1.0")
    let elapsed := (← IO.monoMsNow) - before
    validate j e Platform.target command
    let digest ← sha256 (← readRegular cert)
    if let some expected := e.historicalCert then
      check (digest == expected) s!"1G_A01_CERT_CHANGED: {e.dir}"
    fields := (e.dir ++ "Certificate", toJson digest) :: fields
    if reader then
      let previous := prior.getObjValD e.dir
      validate previous e (if Platform.isWindows then linux else windows) "prove"
      check (comparable previous == comparable j &&
        prior.getObjValD (e.dir ++ "Certificate") == toJson digest) s!"DIVERGENCE: {e.dir}"
    fields := (e.dir, j) :: (e.dir ++ "Ms", toJson elapsed) :: fields
  let pkg := (dir / (strict.snapshot ++ ".pds")).toString
  for (cert, sources, code, tag) in [
      ("examples-precise.pcert", "examples", 2, "STALE"),
      ("examples.pcert", "examples-precise", 3, "CERT_REJECTED")] do
    let j ← cli "verify" #[pkg, (dir / cert).toString, sources] code
    let ds ← IO.ofExcept (j.getObjValAs? (Array Json) "diagnostics")
    check (ds.any (fun d => d.getObjValD "kind" == .str tag)) tag
    fields := (tag, j) :: fields
  let result := Json.mkObj (("elapsedMs", toJson ((← IO.monoMsNow) - start)) :: fields)
  IO.FS.writeBinFile (out / "receipt.json") result.compress.toUTF8
  IO.println s!"2A {Platform.target} {command} OK publication=NO"

private def compareReports (win linuxDir winReplay linuxReplay : FilePath) : IO Unit := do
  let reference ← readReport win
  for (producer, reader, host) in [(win, winReplay, windows), (linuxDir, linuxReplay, linux)] do
    for name in suites do
      check (!(← readRegular (producer / (name ++ ".txt"))).trimAscii.isEmpty) s!"MISSING: {name}"
    let full ← readReport producer
    let archive ← IO.ofExcept (full.getObjValAs? String "package")
    check (archive.length == 64 && archive.toList.all Char.isHexDigit) "PACKAGE_ID"
    for (report, cmd) in [(full, "prove"), (← readReport reader, "verify")] do
      let doctor := report.getObjValD "doctor"
      check (report.getObjValD "package" == toJson archive && doctor.getObjValD "host" == .str host &&
        doctor.getObjValD "status" == .str "OK" && report.getObjValD "publication" == .bool false)
        s!"INCOMPLETE: {host}"
      for (tag, code, status) in [("STALE", 2, "INDETERMINATE"), ("CERT_REJECTED", 3, "CERT_REJECTED")] do
        let failure := report.getObjValD tag
        let ds ← IO.ofExcept (failure.getObjValAs? (Array Json) "diagnostics")
        check (failure.getObjValD "host" == .str host && failure.getObjValD "exitCode" == toJson code &&
          failure.getObjValD "status" == .str status && ds.any (fun d => d.getObjValD "kind" == .str tag))
          s!"NEGATIVE_CONTROL: {tag}"
      for e in libraries do
        let j := report.getObjValD e.dir
        validate j e host cmd
        let key := e.dir ++ "Certificate"
        check (comparable j == comparable (reference.getObjValD e.dir) &&
          report.getObjValD key == reference.getObjValD key) "DIVERGENCE"
    for e in libraries do
      let snapshot ← sha256 (← readRegular (producer / (e.snapshot ++ ".pds")))
      let cert ← sha256 (← readRegular (producer / (e.dir ++ ".pcert")))
      check (snapshot == e.snapshot && !e.historicalCert.any (· != cert) &&
        full.getObjValD (e.dir ++ "Certificate") == .str cert)
        s!"ARTIFACT_MISMATCH: {e.dir}"
  IO.println "2A Windows + Ubuntu: LOCAL_REPORTS_MATCH K/2 approval=unchecked publication=NO"

def main : List String → IO Unit
  | ["produce", out] => do
    -- `scripts/check.sh` runs these tests in the repository: the package must carry them too.
    for test in ["TestCertificateNumbers.lean", "TestClearMessages.lean"] do
      unless ← System.FilePath.pathExists test do throw <| IO.userError s!"package: {test} is missing"
    receive out none
  | ["replay", peer, out] => receive out (some peer)
  | ["compare", w, l, wr, lr] => compareReports w l wr lr
  | _ => throw <| IO.userError "produce OUT | replay PEER OUT | compare WIN LINUX WIN_REPLAY LINUX_REPLAY"
