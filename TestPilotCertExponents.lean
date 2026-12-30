import Pendula.PilotCommand

/-!
K/2's command refuses at once a certificate that holds a number written with an
exponent: `1e100000` is 8 characters long, and parsing it takes seconds, so a few
thousand of them in one certificate would block the command for hours. The tool
never writes a number that way.
-/

open Pendula.PilotCommand

private def expect (text : String) (refused : Bool) : IO Unit :=
  unless longNumber text == refused do
    throw <| IO.userError s!"CERT_NUMBER {text.take 80}: expected {refused}"

#eval do
  for number in ["1e100000", "1E100000", "-1e5", "1e+5", "1E-5", "1.5e5", "0e999999999", "1e"] do
    expect s!"[{number}]" true
    expect s!"\{\"values\":[1,{number}]}" true
    expect number true
  -- The letter in a word or in a string is not an exponent.
  expect "[true,false,null,1,true]" false
  expect "{\"name\":\"a1e5\",\"e\":1,\"values\":[2]}" false
  expect "{\"witness\":{\"values\":[0]},\"else\":true}" false

/-- The command itself, on a certificate with thousands of such numbers. -/
private def refusedByCommand : IO Unit := do
  IO.FS.withTempDir fun dir => do
    let sources := dir / "sources"
    IO.FS.createDir sources
    IO.FS.writeFile (sources / "Demo.pdl") (← IO.FS.readFile "examples/Demo.pdl")
    let pkg ← Pendula.Snapshot.capture sources dir
    -- A well-formed certificate, so that the parsed numbers would be written again:
    -- 5,000 witness values, each replaced by `1e100000`.
    let record : Pendula.Proof.Record := {
      name := "f", domain := .witness (List.replicate 5000 7), violation := .unknown,
      undefinedPost := .unknown, ambiguous := .unknown, alternative := none }
    let shape : Pendula.Proof.Certificate := {
      format := Pendula.Proof.formatVersion, snapshot := "", subject := "", records := [record] }
    let text := shape.encode.replace (",".intercalate (List.replicate 5000 "7"))
      (",".intercalate (List.replicate 5000 "1e100000"))
    unless (text.splitOn "1e100000").length == 5001 do throw <| IO.userError "no numbers"
    let cert := dir / "exponents.pcert"
    IO.FS.writeFile cert text
    let out ← IO.mkRef ({} : IO.FS.Stream.Buffer)
    let previous ← IO.setStdout (IO.FS.Stream.ofBuffer out)
    let started ← IO.monoMsNow
    let code ← try run "verify" [pkg.toString, cert.toString, sources.toString]
      finally discard <| IO.setStdout previous
    let elapsed := (← IO.monoMsNow) - started
    let printed := String.fromUTF8! (← out.get).data
    unless code == 3 && (printed.splitOn "CERT_NUMBER").length > 1 do
      throw <| IO.userError s!"expected CERT_NUMBER, got {code}: {printed.take 300}"
    unless elapsed < 10000 do throw <| IO.userError s!"refused after {elapsed} ms"

#eval refusedByCommand
