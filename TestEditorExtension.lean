/-- The editor extension is JavaScript: its test runs under Node. -/
def main : IO Unit := do
  let out ← IO.Process.output {cmd := "node", args := #["tools/editor/test_extension.js"]}
  IO.println (out.stdout ++ out.stderr)
  unless out.exitCode == 0 do throw <| IO.userError "TestEditorExtension FAIL"
