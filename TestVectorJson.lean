import Lean.Data.Json

/-!
A failed `run` of a function that returns a vector reports it in `observedResult`:
`diagnostics.schema.json` has to accept what is printed there, alone and inside a
record.
-/

open Lean (Json)

/-- Whether `value` fits `rule`, for the keywords that the definitions of values use. -/
private partial def fits (schema rule value : Json) : Bool :=
  let has := fun key => (rule.getObjVal? key).toOption
  if let some (.str ref) := has "$ref" then
    fits schema ((schema.getObjValD "$defs").getObjValD (ref.drop "#/$defs/".length).toString) value
  else if let some (.arr choices) := has "oneOf" then
    (choices.filter (fits schema · value)).size == 1
  else if let some expected := has "const" then value == expected
  else match has "type", value with
    | some (.str "integer"), .num n =>
      n.exponent == 0 &&
        (has "minimum").all (fun low => low.getInt?.toOption.all (· ≤ n.mantissa)) &&
        (has "maximum").all (fun high => high.getInt?.toOption.all (n.mantissa ≤ ·))
    | some (.str "boolean"), .bool _ => true
    | some (.str "string"), .str _ => true
    | some (.str "array"), .arr items => items.all (fits schema (rule.getObjValD "items"))
    | some (.str "object"), .obj fields =>
      let properties := rule.getObjValD "properties"
      let rest := rule.getObjValD "additionalProperties"
      fields.toList.all fun (key, field) =>
        match (properties.getObjVal? key).toOption with
        | some known => fits schema known field
        | none => rest == .null || fits schema rest field
    | _, _ => false

def main : IO Unit := do
  let schema ← IO.ofExcept (Json.parse (← IO.FS.readFile "diagnostics.schema.json"))
  IO.FS.withTempDir fun dir => do
    for (label, types, result, body, expected) in [
        ("a vector", "", "Vec[I32]", "vec[n, -2]", "[1,-2]"),
        ("a record with a vector", "record R { v: Vec[I32] }\n", "R", "R { v: vec[n] }",
          "{\"fields\":{\"v\":[1]},\"kind\":\"record\",\"type\":\"M::R\"}")] do
      let source := dir / "M.pdl"
      IO.FS.writeFile source
        s!"module M;\n{types}fn f(n: I32) -> {result}\n  ensures e: n = 0;\n\{ {body} }\n"
      let out ← IO.Process.output {
        cmd := "lake"
        args := #["env", "lean", "--run", "Main.lean", "run", "M::f", source.toString,
          "--format", "json", "--", "1"] }
      let printed ← IO.ofExcept (Json.parse out.stdout)
      let observed := ((printed.getObjValD "diagnostics").getArrVal? 0).toOption.getD .null
        |>.getObjValD "observedResult"
      unless observed.compress == expected do
        throw <| IO.userError s!"{label}: expected {expected}, got {out.stdout}{out.stderr}"
      for definition in ["value", "value13"] do
        let rule := (schema.getObjValD "$defs").getObjValD definition
        unless fits schema rule observed do
          throw <| IO.userError s!"{label}: `{definition}` of the schema refuses {observed.compress}"
      IO.println s!"{label}: accepted by the schema"
