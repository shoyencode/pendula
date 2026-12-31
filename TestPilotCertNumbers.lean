import Pendula.PilotCommand

/-!
K/2 reads a certificate with the same `Certificate.decode` as the official checker,
which refuses very long numbers and exponents before parsing them
(`TestCertificateNumbers.lean` has every form). This runs K/2's command on
certificates that are short to write and costly to read.
-/

private def command : IO Unit := do
  IO.FS.withTempDir fun dir => do
    let sources := dir / "sources"
    IO.FS.createDir sources
    IO.FS.writeFile (sources / "Demo.pdl") (← IO.FS.readFile "examples/Demo.pdl")
    let pkg ← Pendula.Snapshot.capture sources dir
    for (label, value, count) in [("5,000 exponents", "1e100000", 5000),
        ("400,000 digits", String.ofList (List.replicate 400000 '9'), 1)] do
      let record : Pendula.Proof.Record := {
        name := "f", domain := .witness (List.replicate count 7), violation := .unknown,
        undefinedPost := .unknown, ambiguous := .unknown, alternative := none }
      let shape : Pendula.Proof.Certificate := {
        format := Pendula.Proof.formatVersion, snapshot := "", subject := "", records := [record] }
      let cert := dir / "costly.pcert"
      IO.FS.writeFile cert (shape.encode.replace (",".intercalate (List.replicate count "7"))
        (",".intercalate (List.replicate count value)))
      let out ← IO.mkRef ({} : IO.FS.Stream.Buffer)
      let previous ← IO.setStdout (IO.FS.Stream.ofBuffer out)
      let started ← IO.monoMsNow
      let code ← try
          Pendula.PilotCommand.run "verify" [pkg.toString, cert.toString, sources.toString]
        finally discard <| IO.setStdout previous
      let elapsed := (← IO.monoMsNow) - started
      let printed := String.fromUTF8! (← out.get).data
      unless code == 3 && (printed.splitOn "\"FORMAT\"").length > 1 do
        throw <| IO.userError s!"{label}: expected FORMAT, got {code}: {printed.take 600}"
      unless elapsed < 30000 do throw <| IO.userError s!"{label}: refused after {elapsed} ms"

/-- A string that ends in a backslash still ends: the number after it is seen. -/
private def afterBackslash : IO Unit := do
  let text := s!"\{\"name\":\"a\\\\\",\"n\":{String.ofList (List.replicate 64 '1')}}"
  match Pendula.Proof.Certificate.decode text with
  | .error "CERT_NUMBER" => pure ()
  | .error other => throw <| IO.userError s!"{text}: expected CERT_NUMBER, got {other}"
  | .ok _ => throw <| IO.userError s!"{text}: accepted"

#eval command
#eval afterBackslash
