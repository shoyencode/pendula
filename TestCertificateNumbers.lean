import Pendula.Command

/-!
The official checker refuses a certificate that holds a very long number, or a
number with an exponent, before parsing it. Parsing 400,000 digits takes about a
minute, and writing `1e100000` back, 8 characters, takes seconds. The largest
number that a certificate can use has 10 digits.
-/

open Pendula.Proof

private def many (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

/-- A well-formed certificate whose witness holds `values`, as written. -/
private def certificate (values : List String) : String :=
  let record : Record := {
    name := "f", domain := .witness (List.replicate values.length 7), violation := .unknown,
    undefinedPost := .unknown, ambiguous := .unknown, alternative := none }
  let shape : Certificate := {
    format := formatVersion, snapshot := "", subject := "", records := [record] }
  shape.encode.replace ("[" ++ ",".intercalate (List.replicate values.length "7") ++ "]")
    ("[" ++ ",".intercalate values ++ "]")

private def expect (text : String) (answer : String) : IO Unit := do
  let actual := match Certificate.decode text with
    | .ok _ => "accepted"
    | .error e => e
  unless actual == answer do
    throw <| IO.userError s!"{text.take 120}: expected {answer}, got {actual.take 80}"

/-- What the reader answers, form by form. -/
private def reader : IO Unit := do
  for number in ["1e100000", "1E100000", "1e+5", "1e-5", "1.5e5", "0e100000", "1e",
      many 21 '9', "-" ++ many 21 '9', "1." ++ many 20 '0'] do
    expect (certificate [number]) "CERT_NUMBER"
    expect (certificate ["1", number]) "CERT_NUMBER"
  -- Twenty characters are still read, and a canonical certificate keeps its answer.
  expect (certificate [many 20 '9']) "accepted"
  expect (certificate ["4294967295", "0"]) "accepted"
  -- Digits and exponents inside strings are not numbers; an escaped quote does not end a string.
  for name in ["a1e5", many 64 '1', "a\"" ++ many 64 '1', "a\\", "1e100000"] do
    let c : Certificate := { format := formatVersion, snapshot := name, subject := name, records := [] }
    expect c.encode "accepted"

/-- The official command, on certificates that are short to write and costly to read. -/
private def command : IO Unit := do
  IO.FS.withTempDir fun dir => do
    let sources := dir / "sources"
    IO.FS.createDir sources
    IO.FS.writeFile (sources / "Demo.pdl") (← IO.FS.readFile "examples/Demo.pdl")
    let pkg ← Pendula.Snapshot.capture sources dir
    for (label, values) in [("40 exponents", List.replicate 40 "1e100000"),
        ("400,000 digits", [many 400000 '9']),
        ("400,000 decimals", ["1." ++ many 400000 '9'])] do
      let cert := dir / "costly.pcert"
      IO.FS.writeFile cert (certificate values)
      let out ← IO.mkRef ({} : IO.FS.Stream.Buffer)
      let previous ← IO.setStdout (IO.FS.Stream.ofBuffer out)
      let started ← IO.monoMsNow
      let code ← try
          Pendula.Command.run "verify"
            ["--format", "json", pkg.toString, cert.toString, sources.toString]
            Pendula.Command.verifyArgs
        finally discard <| IO.setStdout previous
      let elapsed := (← IO.monoMsNow) - started
      let printed := String.fromUTF8! (← out.get).data
      -- The same answer as for any certificate that cannot be read.
      unless code == 3 && (printed.splitOn "\"FORMAT\"").length > 1 do
        throw <| IO.userError s!"{label}: expected FORMAT, got {code}: {printed.take 600}"
      -- Room for a slow machine: reading these numbers takes minutes.
      unless elapsed < 30000 do throw <| IO.userError s!"{label}: refused after {elapsed} ms"
      IO.println s!"{label}: refused in {elapsed} ms"

def main : IO Unit := do
  command
  reader
  IO.println "Certificate numbers: refused before parsing."
