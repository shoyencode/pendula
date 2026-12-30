import Pendula.Eval
import Pendula.Proof.Reader

set_option autoImplicit false

open Pendula.Front Pendula.Snapshot

private def source := "module Walk;
  record Pair { total: I32, previous: I32 }
  fn triangular(n: I32) -> Pair {
    iterate[n, Pair { total: 0, previous: -1 }, i, acc,
      Pair { total: acc.total + i, previous: i }]
  }
  fn skip() -> I32 { iterate[0, 7, i, acc, acc + 2147483647] }
  fn nested(n: I32) -> I32 {
    iterate[n, 0, i, acc, iterate[n, acc, j, inner, inner + 1]]
  }
  fn count(n: I32) -> I32 { iterate[n, 0, i, acc, acc] }
  fn initial() -> I32 { iterate[0, 2147483647 + 1, i, acc, 0] }"

private def require (ok : Bool) (context : String) : IO Unit :=
  unless ok do throw <| IO.userError context

private def verifyError (actual : Except Issue Value) (tag : String) : IO Unit := do
  match actual with
  | .error issue => require (issue.tag == tag) s!"{tag}: {issue}"
  | .ok v => throw <| IO.userError s!"Expected {tag}, got {v.render}"

def main : IO Unit := do
  let program ← IO.ofExcept (parseSource "Walk.pdl" source)
  let unit ← IO.ofExcept (build [program])
  let pair := fun a b => Value.record "Walk::Pair" [("total", .num a), ("previous", .num b)]
  for (n, a, b) in [("0", 0, -1), ("1", 0, 0), ("5", 10, 4)] do
    require ((← IO.ofExcept (unit.run "Walk::triangular" [n])) == pair a b)
      s!"Order or accumulator mismatch: {n}"
  require ((← IO.ofExcept (unit.run "Walk::skip" [])) == .num 7) "Zero evaluated the step"
  verifyError (unit.run "Walk::initial" []) "OVERFLOW"
  verifyError (unit.run "Walk::triangular" ["-1"]) "ITERATE_COUNT"
  verifyError (unit.run "Walk::count" ["2147483647"]) "EVAL_LIMIT"
  verifyError (unit.run "Walk::nested" ["1000"]) "EVAL_LIMIT"
  for (decl, tag) in [
    ("const C: I32 = iterate[1, 0, i, s, s];", "ITERATE_SCOPE"),
    ("fn f() -> I32 ensures x: iterate[1, true, i, s, s]; { 0 }", "ITERATE_SCOPE"),
    ("fn f() -> I32 { iterate[true, 0, i, s, s] }", "TYPE"),
    ("fn f() -> I32 { iterate[1, 0, i, s, false] }", "TYPE"),
    ("fn f() -> I32 { iterate[1, 0, i, i, i] }", "SHADOW"),
    ("fn f() -> I32 { iterate[1, i, i, s, s] }", "UNKNOWN_NAME")] do
    let parsed ← IO.ofExcept (parseSource "Bad.pdl" ("module Bad;\n" ++ decl))
    match build [parsed] with
    | .error issue => require (issue.tag == tag) s!"{tag}: {issue}"
    | .ok _ => throw <| IO.userError s!"Unexpected acceptance: {decl}"
  IO.FS.withTempDir fun tmp => do
    let src := tmp / "source"
    IO.FS.createDir src
    IO.FS.writeFile (src / "Walk.pdl") source
    let snapshot ← reopen (← capture src tmp)
    match Pendula.Proof.Reader.validate snapshot with
    | .error error => require (error.contains "READER_ITERATE_UNSUPPORTED") error
    | .ok _ => throw <| IO.userError "Historical proof profile accepted iterate"
  IO.println "iterate: order, immutable state, scoped bindings, shared budget and profile rejection"
