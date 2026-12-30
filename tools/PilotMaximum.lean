import Pendula.Eval
import Lean.Data.Json

set_option autoImplicit false

namespace Pendula.PilotMaximum
open Front Lean

private inductive Entry where
  | maximum | successor | incrementOrKeep
  deriving BEq

private def Entry.name : Entry → String
  | .maximum => "Demo::maximum"
  | .successor => "Precise::successor"
  | .incrementOrKeep => "Precise::incrementOrKeep"

private def Entry.arity (entry : Entry) : Nat := if entry == .maximum then 2 else 1

private def observation (e : Issue) (detail : Bool := false) : Json :=
  Json.mkObj <| [("tag", toJson e.tag)] ++
    (e.owner.toList.map fun owner => ("owner", toJson owner)) ++
    (e.clause.toList.map fun clause => ("clause", toJson clause.text)) ++
    (e.location.toList.flatMap fun t =>
      [("file", toJson t.file), ("line", toJson t.line), ("column", toJson t.column)]) ++
    (if detail && !e.detail.isEmpty then [("detail", toJson e.detail)] else [])

private def cString (s : String) : String :=
  (s.toUTF8.foldl (init := "\"") fun acc byte =>
    let n := byte.toNat
    if 32 ≤ n && n < 127 then
      let c := Char.ofNat n
      (if c == '"' || c == '\\' || c == '?' then acc.push '\\' else acc).push c
    else
      let digit := fun i => Char.ofNat (48 + i % 8)
      (((acc.push '\\').push (digit (n / 64))).push (digit (n / 8))).push (digit n)) ++ "\""

private def refusal (owner : String) (t : Token) (detail : String)
    (clause : Option Token := none) : Issue :=
  {t.issue "PILOT_UNSUPPORTED" detail with owner := some owner, clause}

private def resultReason : Ty → Option String
  | .outcome .i32 [reason] => some reason
  | _ => none

private def cType (precise : Bool) (ty : Ty) : Option String :=
  match ty with
  | .i32 => some "int32_t"
  | .bool => some "bool"
  | _ => if precise && (resultReason ty).isSome then some "struct result" else none

private structure Scope where
  owner : String
  precise : Bool
  callee : Option (Decl Ty)

private structure Code where
  lines : Array String := #[]
  next : Nat := 0
  usesCallee : Bool := false

private abbrev Emit := StateT Code (Except Issue)

private def line (indent text : String) : Emit Unit :=
  modify fun s => {s with lines := s.lines.push (indent ++ text)}

private def temp (indent ty init : String) : Emit String := do
  let s ← get
  let name := s!"t{s.next}"
  set {s with next := s.next + 1}
  line indent (s!"{ty} {name}" ++ (if init.isEmpty then "" else s!" = {init}") ++ ";")
  return name

private def failure (e : Issue) : String :=
  s!"return fail(issue, {cString (observation e).compress});"

private def binaryOperator : String → Option String
  | ">=" => some ">="
  | "=" => some "=="
  | "and" => some "&"
  | "or" => some "|"
  | _ => none

private partial def emitExpr (scope : Scope) (locals : List (String × String)) (clause : Option Token)
    (indent : String) (expr : K) : Emit String := do
  let .node t ty op args := expr
  let unsupported := refusal scope.owner t s!"{op.render} : {ty.render}" clause
  let some cTy := cType scope.precise ty | throw unsupported
  -- The interpreter charges each visited node, including references and literals.
  line indent s!"if (*fuel == 0) {failure (t.issue "EVAL_LIMIT" "")}"
  line indent "--*fuel;"
  let go := emitExpr scope locals clause indent
  let inner := indent ++ "  "
  let branch := fun condition yesLocals yes no => do
    let result ← temp indent cTy ""
    line indent ("if (" ++ condition ++ ") {")
    let thenValue ← emitExpr scope yesLocals clause inner yes
    line inner s!"{result} = {thenValue};"
    line indent "} else {"
    let elseValue ← emitExpr scope locals clause inner no
    line inner s!"{result} = {elseValue};"
    line indent "}"
    return result
  match op, args with
  | .ref name, [] =>
    let some value := locals.lookup name | throw unsupported
    temp indent cTy value
  | .number n, [] =>
    unless fitsI32 n do throw unsupported
    temp indent cTy s!"((int32_t)({n}LL))"
  | .boolean b, [] => temp indent cTy (toString b)
  | .binary "implies", [a, b] =>
    unless scope.precise do throw unsupported
    let left ← go a
    let result ← temp indent "bool" "true"
    line indent ("if (" ++ left ++ ") {")
    let right ← emitExpr scope locals clause inner b
    line inner s!"{result} = {right};"
    line indent "}"
    return result
  | .binary "+", [a, b] =>
    unless scope.precise do throw unsupported
    let left ← go a
    let right ← go b
    let wide ← temp indent "int64_t" s!"(int64_t){left} + (int64_t){right}"
    line indent s!"if ({wide} < INT32_MIN || {wide} > INT32_MAX) {failure (t.issue "OVERFLOW" "")}"
    temp indent cTy s!"(int32_t){wide}"
  | .binary op, [a, b] =>
    let some symbol := (if scope.precise && op == "<" then some "<" else binaryOperator op)
      | throw unsupported
    let left ← go a
    let right ← go b
    if op == "=" && (resultReason a.ty).isSome then
      temp indent cTy (s!"{left}.tag == {right}.tag && " ++
        s!"({left}.tag != result_ok || {left}.payload == {right}.payload)")
    else
      temp indent cTy s!"{left} {symbol} {right}"
  | .branch, [guard, yes, no] =>
    let condition ← go guard
    branch condition locals yes no
  | .success, [arg] =>
    let value ← go arg
    temp indent cTy ("(struct result){.tag = result_ok, .payload = " ++ value ++ "}")
  | .failure reason, [] =>
    unless resultReason ty == some reason do throw unsupported
    temp indent cTy "(struct result){.tag = result_error_0}"
  | .cases name [reason], [subject, success, error] =>
    unless scope.precise && resultReason subject.ty == some reason do throw unsupported
    let value ← go subject
    branch s!"{value}.tag == result_ok" ((name, value ++ ".payload") :: locals) success error
  | .call name, [arg] =>
    let some callee := scope.callee | throw unsupported
    unless clause.isNone && name == callee.name.text do throw unsupported
    unless (callee.params.map (·.2)) == [.i32] && (resultReason callee.output).isSome do
      throw (refusal name callee.name "I32 -> Result<I32, one reason>")
    modify fun s => {s with usesCallee := true}
    let actual ← go arg
    let result ← temp indent cTy ""
    let pre := (callee.clauses.filter (·.pre)).map fun c =>
      cString (observation (Issue.breach t true name c.label)).compress
    let sites := if pre.isEmpty then "" else
      ", (const char *const[]){" ++ String.intercalate ", " pre ++ "}"
    line indent s!"if (callee({actual}, &{result}, issue, fuel{sites}) != 0) return 1;"
    return result
  | _, _ => throw unsupported

private def failDecl := r#"static int fail(const char **issue, const char *json) {
  *issue = json;
  return 1;
}

"#

private def resultDecl := r#"enum result_tag { result_ok, result_error_0 };
struct result {
  enum result_tag tag;
  int32_t payload;
};

"#

private def emitFunction (scope : Scope) (d : Decl Ty) (internal : Bool) :
    Except Issue (String × Bool) := do
  let some output := cType scope.precise d.output
    | throw (refusal scope.owner d.name d.output.render)
  let args := d.params.zipIdx.map fun ((p, _), i) => (p.text, s!"arg{i}")
  let params := String.intercalate ", " (args.map (fun (_, a) => "int32_t " ++ a) ++
    [output ++ " *value", "const char **issue", "uint32_t *fuel"])
  let pre := d.clauses.filter (·.pre)
  let sites := if internal && !pre.isEmpty then ", const char *const *pre_issues" else ""
  let symbol := if internal then "callee" else "run"
  let (_, code) ← (do
    line "" ("static int " ++ symbol ++ "(" ++ params ++ sites ++ ") {")
    for (_, arg) in args do line "  " s!"(void){arg};"
    for (c, i) in pre.zipIdx do
      let actual ← emitExpr scope args (some c.label) "  " c.expr
      let stop := if internal then s!"return fail(issue, pre_issues[{i}]);"
        else failure (Issue.breach c.label true scope.owner c.label)
      line "  " s!"if (!{actual}) {stop}"
    let result ← emitExpr scope args none "  " d.body
    for c in d.clauses.filter (fun (c : Clause Ty) => !c.pre) do
      let actual ← emitExpr scope (("result", result) :: args) (some c.label) "  " c.expr
      line "  " s!"if (!{actual}) {failure (Issue.breach c.label false scope.owner c.label)}"
    line "  " s!"*value = {result};"
    line "  " "return 0;"
    line "" "}\n\n").run {}
  return (String.intercalate "\n" code.lines.toList, code.usesCallee)

-- Private C boundary: one or two I32 arguments, then value, issue and fuel pointers.
-- `run` returns status separately; only status zero makes `value` usable.
private structure Lowered where
  name : String
  arity : Nat
  resultReason : Option String
  definitions : String

private def lower (entry : Entry) (u : UnitK) : Except Issue Lowered := do
  let earlier := u.program.takeWhile (·.name.text != entry.name)
  let d :: _ := u.program.drop earlier.length | throw {tag := "ENTRY", detail := entry.name}
  let reject := refusal entry.name
  if d.constant then throw {tag := "ENTRY", detail := entry.name}
  if let r :: _ := u.records then throw (reject r.name "record")
  if let t :: _ := u.tables then throw (reject t.name "table")
  let reason := resultReason d.output
  unless d.params.length == entry.arity && d.params.all (·.2 == .i32) &&
      (if entry == .successor then reason.isSome else d.output == .i32) do
    throw (reject d.name (if entry == .maximum then "I32, I32 -> I32"
      else if entry == .successor then "I32 -> Result<I32, one reason>" else "I32 -> I32"))
  if entry == .maximum then
    if let some c := d.clauses.find? (·.pre) then
      throw (refusal entry.name c.label "requires" (some c.label))
    unless d.clauses.length == 2 do throw (reject d.name "two postconditions required")
  -- The only admitted edge is to the preceding, non-recursive witness.
  let callee := if entry == .incrementOrKeep then
    earlier.find? (fun decl => !decl.constant && decl.name.text == Entry.successor.name)
    else none
  let precise := entry != .maximum
  let (root, usesCallee) ← emitFunction ⟨entry.name, precise, callee⟩ d false
  let mut called := ""
  if usesCallee then
    let some target := callee | throw (reject d.name "missing pilot callee")
    called := (← emitFunction ⟨target.name.text, true, none⟩ target true).1
  return {
    name := entry.name
    arity := d.params.length
    resultReason := reason
    definitions := failDecl ++ (if precise then resultDecl else "") ++ called ++ root
  }

private def linuxPreamble := r#"#if !defined(__linux__) || !defined(__x86_64__)
#error "Pendula pilot: Linux x86-64 only"
#endif
#include <errno.h>
#include <inttypes.h>
#include <signal.h>
#include <stdbool.h>
#include <stdio.h>

"#

private def linuxDriver (program : Lowered) : String :=
  let twoInputs := program.arity == 2
  r#"static bool read_i32(const char *text, int32_t *value) {
  const char *digits = *text == '-' ? text + 1 : text;
  if (*digits == '\0') return false;
  for (const char *p = digits; *p != '\0'; ++p) {
    if (*p < '0' || *p > '9') return false;
  }
  errno = 0;
  intmax_t n = strtoimax(text, NULL, 10);
  if (errno == ERANGE || n < INT32_MIN || n > INT32_MAX) return false;
  *value = (int32_t)n;
  return true;
}

int main(int argc, char **argv) {
  /* Let a closed stdout pipe report EPIPE through stdio. */
  if (signal(SIGPIPE, SIG_IGN) == SIG_ERR) {
    fputs("pilot: SIGPIPE\n", stderr);
    return 2;
  }
"# ++
  (if twoInputs then "  int32_t a, b;\n" else "  int32_t a;\n") ++
  "  " ++ (if program.resultReason.isSome then "struct result" else "int32_t") ++ r#" value;
  const char *issue;
  uint32_t fuel = 100000;
  int status;
  if (argc != "# ++ toString (program.arity + 1) ++ ") {\n" ++
  s!"    status = fail(&issue, {cString (observation {tag := "ARITY", owner := some program.name}).compress});\n" ++
  "  } else if (!read_i32(argv[1], &a)" ++
  (if twoInputs then " || !read_i32(argv[2], &b)" else "") ++ ") {\n" ++
  s!"    status = fail(&issue, {cString (observation {tag := "ARGUMENT"}).compress});" ++ r#"
  } else {
    status = run(a, "# ++ (if twoInputs then "b, " else "") ++ r#"&value, &issue, &fuel);
  }
  int written;
  if (status != 0) written = puts(issue);
"# ++ (match program.resultReason with
    | none => "  else written = printf(\"{\\\"value\\\":%\" PRId32 \"}\\n\", value);\n"
    | some label =>
      "  else if (value.tag == result_ok)\n" ++
      "    written = printf(\"{\\\"kind\\\":\\\"ok\\\",\\\"value\\\":%\" PRId32 \"}\\n\", value.payload);\n" ++
      "  else written = puts(" ++ cString (Json.mkObj
        [("kind", toJson "error"), ("reason", toJson label)]).compress ++ ");\n") ++ r#"
  if (written < 0 || fflush(stdout) == EOF) {
    fputs("pilot: stdout\n", stderr);
    return 2;
  }
  return status;
}
"#

private def assembleLinux (program : Lowered) : String :=
  linuxPreamble ++ program.definitions ++ linuxDriver program

private def load (file : String) : IO (Except Issue UnitK) := do
  unless file.endsWith ".pdl" do return .error {tag := "SOURCE", detail := file}
  let bytes ← IO.FS.readBinFile file
  let some text := String.fromUTF8? bytes | return .error {tag := "UTF8", detail := file}
  return do build [← parseSource file text]

private def report (result : Except Issue Json) : IO UInt32 := do
  match result with
  | .ok value =>
    IO.println value.compress
    return 0
  | .error e =>
    IO.println (observation e).compress
    return 1

private def emitFile (entry : Entry) (file : String) : IO UInt32 := do
  match (← load file).bind (lower entry) with
  | .ok program =>
    IO.print (assembleLinux program)
    return 0
  | .error e =>
    IO.eprintln (observation e true).compress
    return 1

private def oracle (entry : Entry) (file : String) (inputs : List String) : IO UInt32 := do
  let built ← load file
  report <| do
    let u ← built
    match entry, ← u.run entry.name inputs with
    | .maximum, .num n | .incrementOrKeep, .num n => return Json.mkObj [("value", toJson n)]
    | .successor, .success (.num n) => return Json.mkObj [("kind", toJson "ok"), ("value", toJson n)]
    | .successor, .failure reason => return Json.mkObj [("kind", toJson "error"), ("reason", toJson reason)]
    | .maximum, _ => throw {tag := "PILOT_UNSUPPORTED", detail := "I32 result required"}
    | _, _ => throw {tag := "PILOT_UNSUPPORTED", detail := "I32 or Result<I32, one reason> required"}

private def usage : IO UInt32 := do
  IO.eprintln "pilot: emit [ENTRY] FILE.pdl | oracle [ENTRY] FILE.pdl -- I32..."
  IO.eprintln "pilot: ENTRY defaults to Demo::maximum; also Precise::successor or Precise::incrementOrKeep"
  return 2

private def selectEntry (name : String) : Option Entry :=
  [Entry.maximum, .successor, .incrementOrKeep].find? (·.name == name)

def runTool (args : List String) : IO UInt32 := do
  unless System.Platform.isLinux do
    IO.eprintln "pilot: Ubuntu x86-64 only"
    return 2
  match args with
  | ["emit", file] => emitFile .maximum file
  | ["emit", name, file] =>
    let some entry := selectEntry name | usage
    emitFile entry file
  | "oracle" :: file :: "--" :: inputs => oracle .maximum file inputs
  | "oracle" :: name :: file :: "--" :: inputs =>
    let some entry := selectEntry name | usage
    oracle entry file inputs
  | _ =>
    usage

end Pendula.PilotMaximum

def main := Pendula.PilotMaximum.runTool
