import Pendula.Eval

open Pendula.Front

set_option autoImplicit false

private def fromText (texts : List String) : Except Issue UnitK := do
  build (← texts.mapM (parseSource "test.pdl"))

private def reject {α : Type} (reason : String) (out : Except Issue α) : IO Unit := do
  match out with
  | .ok _ => throw <| IO.userError s!"acceptation inattendue : {reason}"
  | .error msg =>
    unless (toString msg).contains reason do throw <| IO.userError s!"{reason} attendu, obtenu : {msg}"

private def checkRun (unit : UnitK) (name : String) (args : List String) (expected : String) :
    IO Unit := do
  let actual ← IO.ofExcept (unit.run name args)
  unless actual.render == expected do
    throw <| IO.userError s!"{name} {args}: {expected} attendu, obtenu : {actual.render}"

private def checkRecords : IO Unit := do
  let types := "module Data; record Row { n: I32, active: Bool }"
  let client := "module M; import Data;
    record Box { row: Data::Row }
    fn pack(record: I32) -> Box
      ensures same: result = Box { row: Data::Row { n: record, active: true } };
    { Box { row: Data::Row { active: true, n: record } } }
    fn checked(x: Box) -> Result<Box, Inactive>
      ensures same: x.row.active implies result = ok(x);
    { if not x.row.active then error(Inactive) else ok(x) }
    fn get(x: Box) -> I32 {
      bind r = checked(x);
      case r { ok(bind b) => b.row.n; error(Inactive) => 0; }
    }
    fn blocked() -> Bool requires never: false; { true }
    fn strict() -> I32 { Data::Row { active: blocked(), n: 2147483647 + 1 }.n }"
  let unit ← IO.ofExcept (fromText [client, types])
  let box ← IO.ofExcept (unit.run "M::pack" ["-2147483648"])
  unless box.render == "M::Box{row:Data::Row{n:-2147483648,active:true}}" &&
      unit.records.map (·.name.text) == ["Data::Row", "M::Box"] &&
      unit.render.contains "record Data::Row active,n" do
    throw <| IO.userError "ordre des champs ou des enregistrements incorrect"
  checkRun unit "M::get" [box.render] "-2147483648"
  checkRun unit "M::get" ["Box { row: Row { active: false, n: 5 } }"] "0"
  reject "PRECONDITION: M::blocked::never" (unit.run "M::strict" [])
  let some d := unit.program.find? (·.name.text == "M::checked")
    | throw <| IO.userError "M::checked absent"
  IO.ofExcept (unit.checkCandidate d [box.render] (some (.success box)))
  let wrong := Value.record "M::Box" [("row", .record "Data::Row" [("active", .truth true), ("n", .num 5)])]
  reject "CANDIDATE_TYPE" (unit.checkPost d [box.render] (.success wrong))
  for arg in ["Box{row:Row{n:1+2,active:true}}", "Box{row:Other::Row{n:1,active:true}}",
      "Box{row:Row{n:1,n:2}}", "Box{row:Row{n:2147483648,active:true}}", box.render ++ ".row"] do
    reject "ARGUMENT" (unit.run "M::get" [arg])
  reject "IMPORT_REQUIRED" (fromText [types, client, "module N; import M; record R { x: Data::Row }"])
  let pairs := (List.range 31).map fun i => s!"p{i}:R"
  let schema := "module M; record R { n:I32 } record Wide {" ++ String.intercalate "," pairs
  discard <| IO.ofExcept (fromText [schema ++ ",last:Bool}"])
  reject "RECORD_LIMIT" (fromText [schema ++ ",last:R}"])

def main : IO Unit := do
  let demo ← IO.FS.readFile "examples/Demo.pdl"
  let policy ← IO.FS.readFile "examples/Policy.pdl"
  let stock ← IO.FS.readFile "examples/Stock.pdl"
  let unit ← IO.ofExcept (fromText [demo, stock, policy])
  let other ← IO.ofExcept (fromText [policy, stock,
    ((demo.replace "\r\n" "\n").replace "\n" "\r\n").replace "a >= b" "a/* é */>=b"])
  unless unit.render == other.render && unit.render.contains "ref Policy::Limit" &&
      unit.render.contains "value Policy::Limit = 100" do
    throw <| IO.userError "résolution ou vue K non canonique"
  checkRun unit "Demo::maximum" ["2","3"] "3"
  checkRun unit "Demo::maximum" ["-3","-3"] "-3"
  checkRun unit "Demo::maximum" ["-2147483648","2147483647"] "2147483647"
  checkRun unit "Demo::successor" ["2147483647"] "error(Limit)"
  checkRun unit "Demo::incrementOrKeep" ["2147483647"] "2147483647"
  checkRun unit "Demo::incrementOrKeep" ["2147483646"] "2147483647"
  checkRun unit "Stock::reserve" ["10","3"] "ok(7)"
  checkRun unit "Stock::reserve" ["10","11"] "error(Insufficient)"
  checkRun unit "Stock::reserve" ["75","1"] "ok(74)"
  let narrower ← IO.ofExcept (fromText [policy.replace "100" "50", stock])
  reject "PRECONDITION: Stock::reserve::available" (narrower.run "Stock::reserve" ["75","1"])
  reject "ARGUMENT" (unit.run "Demo::maximum" ["2147483648","0"])
  reject "ARITY" (unit.run "Demo::maximum" ["1"])
  let bad ← IO.ofExcept (fromText [demo.replace "if a >= b then a else b" "99"])
  reject "POSTCONDITION: Demo::maximum::member" (bad.run "Demo::maximum" ["2","3"])
  let math ← IO.ofExcept (fromText ["module M;
    fn f(n: I32) -> Bool
      ensures widened: as_int(n) + as_int(1) > as_int(n);
    { bind v = n - 1; v < n }
    fn bad(n: I32) -> I32 { n + 1 - 1 }
    fn nonnegative(x: I32) -> I32 requires domain: x >= 0; { x }
    fn caller(x: I32) -> I32 { nonnegative(x) }
    fn choose(flag: Bool) -> I32 { if flag then 1 else 2147483647 + 1 }"])
  checkRun math "M::f" ["2147483647"] "true"
  checkRun math "M::choose" ["true"] "1"
  reject "OVERFLOW" (math.run "M::f" ["-2147483648"])
  reject "OVERFLOW" (math.run "M::bad" ["2147483647"])
  reject "PRECONDITION: M::nonnegative::domain" (math.run "M::caller" ["-1"])
  reject "MISSING_MODULE" (fromText [stock])
  reject "IMPORT_REQUIRED" (fromText [stock.replace "import Policy;" "", policy])
  reject "IMPORT_CYCLE" (fromText [stock, policy.replace "module Policy;" "module Policy; import Stock;"])
  reject "DUPLICATE_MODULE" (fromText [policy, policy.replace "Policy" "policy"])
  reject "CASE_MISSING" (fromText [demo.replace "error(Limit) => n;" ""])
  reject "UNKNOWN_ERROR" (fromText [demo.replace "error(Limit)" "error(Other)"])
  reject "test.pdl:2:1: LEX_COMMENT" (fromText ["module M;\r\n/*"])
  reject "LEX_CONTROL" (fromText ["module M;\rconst a: I32 = 1;"])
  checkRecords
  for (reason, declaration) in [
    ("EMPTY_RECORD", "record R {}"),
    ("UNKNOWN_RECORD", "record R { a:S } record S { n:I32 }"),
    ("DUPLICATE", "record R { a:I32 } fn R() -> Bool { true }"),
    ("DUPLICATE_FIELD", "record R { a:I32, a:Bool }"),
    ("DUPLICATE_FIELD", "record R { a:I32 } fn f() -> R { R { a:1, a:2 } }"),
    ("SHADOW", "record R { a:I32 } fn f(R:I32) -> I32 { R }"),
    ("MISSING_FIELD", "record R { a:I32 } fn f() -> R { R {} }"),
    ("UNKNOWN_FIELD", "record R { a:I32 } fn f(x:R) -> I32 { x.b }"),
    ("NOT_RECORD", "fn f(x:I32) -> I32 { x.b }"),
    ("TYPE", "record R { a:I32 } record S { a:I32 } fn f(x:R, y:S) -> Bool { x != y }"),
    ("TYPE", "record R { a:I32 } const a:R = R { a:1 };"),
    ("SYNTAX", "const a:I32 = 1; record R { a:I32 }"),
    ("SYNTAX", "const a: I32 = 2147483648;"),
    ("SYNTAX", "const a: Bool = 1 < 2 < 3;"),
    ("SYNTAX", "const a: Bool = true and false or true;"),
    ("SYNTAX", "const a: I32 = 1/* gap */2;"),
    ("TYPE", "fn f() -> I32 { if true then 1 else false }"),
    ("TYPE", "fn f() -> I32 ensures wrong: 42; { 42 }"),
    ("SHADOW", "fn f(x: I32) -> I32 { bind x = 1; x }"),
    ("RESULT_SCOPE", "fn f() -> Bool requires bad: result; { true }"),
    ("UNKNOWN_NAME", "fn f() -> I32 { f() }"),
    ("LOGIC_ONLY", "fn f() -> I32 { as_int(0) }"),
    ("OVERFLOW", "const a: I32 = -2147483648 - 1;")
  ] do
    reject reason (fromText ["module M; " ++ declaration])
  IO.println "Pendula 1C/2A: examples, contracts, I32, modules, records and diagnostics OK"
