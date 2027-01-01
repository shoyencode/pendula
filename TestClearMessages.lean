import Pendula.Command

-- Issue #56: a function too large for the symbolic reading is named, with its file and line.
open Lean (Json toJson)

private def check (ok : Bool) (detail : String) : IO Unit :=
  unless ok do throw <| IO.userError detail

private def cli (args : List String) (code : UInt32) : IO String := do
  let out ← IO.Process.output {cmd := "lake", args := #["env", "lean", "--run", "Main.lean"] ++ args.toArray}
  check (out.exitCode == code) s!"{args}: exit {out.exitCode}, expected {code}\n{out.stdout}\n{out.stderr}"
  return out.stdout ++ out.stderr

-- One small function before the large one: the message must name the large one only.
-- `large` has enough clauses to stay over the reading limit at 65 536 steps too (issues 61 and 68).
private def source : String := "module Big;
fn small(x:I32) -> I32 ensures same: result=x; {x}
fn large(x:I32) -> I32
  ensures base: result=x;
" ++ String.join ((List.range 12).map fun i => s!"  ensures c{i}: x={i} implies result=x;\n") ++ "{x}\n"

def main : IO Unit := do
  IO.FS.withTempDir fun tmp => do
    let root := tmp / "src"
    IO.FS.createDir root
    IO.FS.writeFile (root / "Big.pdl") source
    let snapshot := (← cli ["snapshot", root.toString, tmp.toString] 0).trimAscii.toString
    let cert := tmp / "big.pcert"
    for (lang, next) in [("fr", "Simplifiez la fonction nommée ou son contrat"),
        ("en", "Simplify the named function or its contract")] do
      let prove := ["prove", snapshot, cert.toString, root.toString, "--lang", lang]
      -- diff and mutations read the libraries in the same way.
      for args in [prove, ["diff", snapshot, snapshot, "--lang", lang], ["mutations", snapshot, root.toString, "--lang", lang]] do
        let text ← cli args 2
        check (["P1201", "(SYMBOLIC_LIMIT)", "Big.pdl:3:4", "Big::large", next].all (text.contains ·))
          s!"{args}: text\n{text}"
        check (!text.contains "Big::small") s!"{args}: wrong function\n{text}"
        let json ← IO.ofExcept (Json.parse (← cli (args ++ ["--format", "json"]) 2))
        let #[finding] ← IO.ofExcept ((json.getObjValD "diagnostics").getArr?)
          | throw <| IO.userError s!"{args}: one diagnostic expected"
        let place := finding.getObjValD "location"
        check (finding.getObjValD "code" == toJson "P1201" &&
          finding.getObjValD "kind" == toJson "SYMBOLIC_LIMIT" &&
          finding.getObjValD "function" == toJson "Big::large" &&
          finding.getObjValD "owner" == toJson "Big::large" &&
          place.getObjValD "file" == toJson "Big.pdl" && place.getObjValD "line" == toJson 3 &&
          place.getObjValD "column" == toJson 4 && place.getObjValD "endColumn" == toJson 9)
          s!"{args}: JSON {json.compress}"
      check (!(← cert.pathExists)) "no certificate expected"
  IO.println "clear messages: OK"
