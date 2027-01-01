import Pendula.Render
import Pendula.Proof.Replay

set_option autoImplicit false

namespace Pendula.Command

open System Pendula.Diagnostics Pendula.Proof Pendula.Snapshot

inductive Output where
  | report (facts : Report)
  | plain (value : String)
  | tableText (unit : Front.UnitK) (value : String)
  | tableValue (unit : Front.UnitK) (value : Front.Value)

def Output.forUnit (unit : Front.UnitK) (text : String) : Output :=
  if unit.tables.isEmpty then .plain text else .tableText unit text

def parseOptions (args : List String) : Except String (Options × List String) := do
  let mut o : Options := {}
  let mut seen := []
  let mut positional := #[]
  let mut pending : Option String := none
  let mut tail := false
  for arg in args do
    if tail then positional := positional.push arg
    else if let some key := pending then
      match key, arg with
      | "--lang", "fr" => o := {o with language := .fr}
      | "--lang", "en" => o := {o with language := .en}
      | "--format", "text" => o := {o with json := false}
      | "--format", "json" => o := {o with json := true}
      | _, _ => throw s!"{key} {arg}"
      pending := none
    else if arg == "--" then
      tail := true
      positional := positional.push arg
    else if arg.startsWith "--" then
      if seen.contains arg then throw arg
      seen := arg :: seen
      match arg with
      | "--verbose" => o := {o with verbose := true}
      | "--format" | "--lang" => pending := some arg
      | _ => throw arg
    else positional := positional.push arg
  if let some key := pending then throw key
  return (o, positional.toList)

private def configFile : FilePath := "pendula.verify.json"

def selection (text : String) : Except String (FilePath × FilePath × FilePath) := do
  let json ← Lean.Json.parse text
  unless (← json.getObj?).size == 3 do throw "snapshot, certificate, sources"
  let getPath := fun (key : String) => do
    let raw ← json.getObjValAs? String key
    let path := FilePath.mk raw
    unless !raw.trimAscii.isEmpty && path.isRelative && !path.components.contains ".." &&
        !raw.toList.any (fun c => c.toNat < 32 || c == ':') do throw key
    return path
  let pkg ← getPath "snapshot"
  let cert ← getPath "certificate"
  unless pkg.extension == some "pds" && cert.extension == some "pcert" do throw ".pds / .pcert"
  return (pkg, cert, ← getPath "sources")

def verifyArgs : List String → Control Output
  | [pkg, cert, root] => do return .report (← verify pkg cert root)
  | [] => do
    let .ok data ← (readRegular configFile).toBaseIO | block "CONFIG" configFile.toString
    let (pkg, cert, root) ← match selection data with
      | .ok paths => pure paths
      | .error detail => block "CONFIG" detail
    let report ← verify pkg cert root
    unless (← readRegular configFile) == data do block "CONFIG_CHANGED"
    return .report report
  | _ => block "USAGE" "verify [SNAPSHOT.pds EVIDENCE.pcert SOURCE_DIR]"

def fromFront {α : Type} (r : Except Front.Issue α) : Control α :=
  match r with
  | .ok value => pure value
  | .error issue => throw {issue, exitCode := 1}

-- "file:line:column: SYMBOLIC_LIMIT: Module::name", as `obligations` writes it.
private def tooLarge (detail : String) : Option Front.Issue := do
  let [place, name] := detail.splitOn ": SYMBOLIC_LIMIT: " | none
  let column :: line :: file := (place.splitOn ":").reverse | none
  let short := (name.splitOn "::").getLast?.getD name
  let path := String.intercalate ":" file.reverse
  let at_ : Front.Token := ⟨path, ← line.toNat?, ← column.toNat?, short⟩
  some { tag := "SYMBOLIC_LIMIT", location := some at_, detail := "SYMBOLIC_LIMIT", owner := some name }

-- "file:line:column: TAG: text", as the reader writes what it does not support yet.
private def unsupported (detail : String) : Option Front.Issue :=
  ["READER_VECTOR_UNSUPPORTED", "READER_ITERATE_UNSUPPORTED"].findSome? fun tag => do
    let [place, text] := detail.splitOn (": " ++ tag ++ ": ") | none
    let column :: line :: file := (place.splitOn ":").reverse | none
    let at_ : Front.Token := ⟨String.intercalate ":" file.reverse, ← line.toNat?, ← column.toNat?, ""⟩
    some { tag, location := some at_, detail := text }

private def externalError (command : String) (e : IO.Error) : Failure :=
  let detail := e.toString
  let key := (detail.takeWhile (fun c => c.isUpper || c == '_')).toString
  let known := ["STALE", "SNAPSHOT_CHANGED", "SNAPSHOT_ID", "SNAPSHOT_CONFLICT",
    "SNAPSHOT_NONCANONICAL", "PROFILE_CHANGED", "AUTHORITY_UNAVAILABLE", "AUTHORITY_EXPIRED",
    "AUTHORITY_CHANGED", "REFERENCE_MISMATCH", "SIGNATURE_REJECTED", "INDETERMINATE",
    "SOURCE_NAME", "SOURCE_ROOT", "NOT_REGULAR", "UTF8", "TOOLCHAIN_UNAVAILABLE", "SYMBOLIC_LIMIT",
    "INPUT_LIMIT", "READER_VECTOR_UNSUPPORTED", "READER_ITERATE_UNSUPPORTED"]
  let tag := if known.contains key then key else "IO"
  let code := if ["prove","verify","diff","mutations"].contains command then 2 else 1
  {issue := (tooLarge detail <|> unsupported detail).getD {tag, detail}, exitCode := code}

def withProofUnit {α : Type} (unit : Front.UnitK) (action : Control α) : Control α :=
  if unit.tables.isEmpty then action else ExceptT.mk do
    let result ← try action.run catch e => pure (.error (externalError "prove" e))
    return result.mapError (·.inUnit unit)

private def emitError (o : Options) (cmd : String) (f : Failure) : IO UInt32 := do
  let limit := ["KERNEL_STEPS", "KERNEL_MEMORY", "KERNEL_DEPTH", "BRANCH_LIMIT", "SYMBOLIC_LIMIT"].contains f.issue.tag
  let f := if cmd == "mutations" && limit then {f with classification := some "LIMIT"} else f
  if o.json then IO.println (failureJson o cmd f f.tableUnit).compress
  else
    IO.eprintln (findingText o [] {issue := f.issue})
    if let some kind := f.classification then IO.eprintln kind
  return f.exitCode

def run (cmd : String) (args : List String) (execute : List String → Control Output) : IO UInt32 := do
  let (o, rest) ← match parseOptions args with
    | .ok parsed => pure parsed
    | .error detail =>
      let flags := args.takeWhile (· != "--")
      let pairs := flags.zip flags.tail
      let opts : Options := {
        json := pairs.contains ("--format", "json"), verbose := flags.contains "--verbose"
        language := if pairs.contains ("--lang", "en") then .en else .fr }
      return ← emitError opts cmd {issue := {tag := "USAGE", detail}}
  let result ← try (execute rest).run catch e => pure (.error (externalError cmd e))
  match result with
  | .error failure => emitError o cmd failure
  | .ok (.plain value) =>
    if o.json then IO.println (outputJson o cmd value).compress else IO.println value
    return 0
  | .ok (.tableText unit value) =>
    if o.json then IO.println (tableOutputJson o cmd unit (.str value)).compress else IO.println value
    return 0
  | .ok (.tableValue unit value) =>
    if o.json then IO.println (tableOutputJson o cmd unit (valueJson value)).compress else IO.println value.render
    return 0
  | .ok (.report facts) =>
    if o.json then IO.println (reportJson o cmd facts).compress else IO.println (reportText o facts)
    return facts.verdict.code

end Pendula.Command
