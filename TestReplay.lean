import Init

set_option autoImplicit false

private def runCase (label : String) (path : Option String) (failure : Option String) : IO Unit := do
  let output ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["-DElab.async=false", "-DwarningAsError=true", "Replay.lean"]
    env := #[("PENDULA_CERT", path)]
  }
  let messages := output.stdout ++ output.stderr
  let accepted := match failure with
    | none => output.exitCode == 0 && output.stderr.isEmpty &&
        output.stdout.trimAscii.toString ==
          "PENDULA J1a K/1 max-i32 if-ge a b MAX-1 MAX-2 CHECKED axioms=#[] lean=4.37.1 publication=NO"
    | some reason => output.exitCode != 0 && messages.contains reason &&
        !messages.contains "CHECKED"
  unless accepted do
    throw <| IO.userError s!"{label}: exit {output.exitCode}, expected {failure}\n{messages}"
  IO.println s!"ok: {label}"

def main : IO Unit := do
  let sample := "certificates/maximum.pcert"
  runCase "reference" (some sample) none
  runCase "no certificate" none (some "INDETERMINATE_NO_CERT")
  let text := (← IO.FS.readFile sample).replace "\r\n" "\n"
  IO.FS.withTempDir fun dir => do
    let path := dir / "preuve candidate.pcert"
    runCase "unreadable file" (some path.toString) (some "INDETERMINATE_IO")
    let check := fun label bytes failure => do
      IO.FS.writeBinFile path bytes
      runCase label (some path.toString) failure
    check "LF" text.toUTF8 none
    check "CRLF" (text.replace "\n" "\r\n").toUTF8 none
    let cases := [
      ("different subject", "if-ge a b", "if-ge b a", "KERNEL_BRANCH"),
      ("weakened reference", "MAX-1 MAX-2", "MAX-1", "CONTRACT_MISMATCH"),
      ("wrong bound", "refl-a guard", "refl-a refl-a", "KERNEL_BRANCH"),
      ("wrong membership", "second", "first", "KERNEL_BRANCH"),
      ("hole", "guard", "?", "INDETERMINATE_OPEN_GOAL"),
      ("axiom", "reverse", "axiom", "PROOF_RULE"),
      ("solver only", "proof/1 split-ge", "solver/1 success", "INDETERMINATE_NO_TERM"),
      ("missing branch", "\nelse reverse refl-b second", "", "CERT_FORMAT")
    ]
    for (label, fromToken, toToken, reason) in cases do
      let mutant := text.replace fromToken toToken
      if mutant == text then throw <| IO.userError s!"unchanged mutant: {label}"
      check label mutant.toUTF8 (some reason)
    check "extra declaration" (text ++ "\naxiom").toUTF8 (some "CERT_FORMAT")
    check "invalid UTF-8" (ByteArray.mk #[255]) (some "CERT_ENCODING")
    check "oversized" (ByteArray.mk (Array.replicate 1025 65)) (some "CERT_SIZE")
