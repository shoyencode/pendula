import Pendula.Approval
import Pendula.Proof.Comparison
import Pendula.Command

open Pendula.Front
open Pendula.Snapshot
open Pendula.Proof (Control Failure block)
open Pendula.Command (Output fromFront)

private def usage := String.intercalate "\n" [
  "pendula compile FILE.pdl ...",
  "pendula run Module::fn FILE.pdl ... -- ARG ...",
  "pendula snapshot SOURCE_DIR OUTPUT_DIR",
  "pendula rebuild SNAPSHOT.pds",
  "pendula compare SNAPSHOT.pds SOURCE_DIR",
  "pendula reference SNAPSHOT.pds PROJECT GENERATION OUTPUT.pdr",
  "pendula check SNAPSHOT.pds SOURCE_DIR",
  "pendula prove SNAPSHOT.pds NEW.pcert SOURCE_DIR",
  "pendula verify [SNAPSHOT.pds EVIDENCE.pcert SOURCE_DIR]",
  "pendula diff OLD.pds NEW.pds",
  "pendula mutations OLD.pds MUTANT_DIR",
  "  --verbose   --format text|json   --lang fr|en"]

private def prove (pkg output root : System.FilePath) : Control Output := do
  unless output.extension == some "pcert" do block "USAGE" "NEW.pcert"
  if (← IO.FS.realPath root) == (← IO.FS.realPath (output.parent.getD ".")) then
    block "USAGE" "OUTPUT_IN_SOURCES"
  let f ← reopen pkg
  Pendula.Command.withProofUnit f.unit do
    requireCurrent f root
    let (c, untried) ← Pendula.Proof.generateNoting f
    let text := c.encode
    if text.utf8ByteSize > Pendula.Proof.maxCertificateBytes then
      block "INDETERMINATE" "CERT_SIZE"
    requireUnchanged f pkg root
    publishNew output text
    return .report (Pendula.Proof.nameUntried untried (← Pendula.Proof.verify pkg output root))

private def unsupportedApproval (unit : UnitK) (command : String) : Failure :=
  ({issue := {tag := tableUnsupported, detail := command}} : Failure).inUnit unit

private def load (file : String) : Control Source := do
  unless file.endsWith ".pdl" do throw {issue := {tag := "SOURCE", detail := file}, exitCode := 1}
  let bytes ← IO.FS.readBinFile file
  let some text := String.fromUTF8? bytes | throw {issue := {tag := "UTF8", detail := file}, exitCode := 1}
  fromFront (parseSource file text)

private def execute (cmd : String) (args : List String) : Control Output := do
  match cmd, args with
  | "verify", paths => Pendula.Command.verifyArgs paths
  | "prove", [path, cert, root] => prove path cert root
  | "diff", [old, current] => return .report (← Pendula.Proof.Comparison.compareFiles old current false)
  | "mutations", [old, root] => return .report (← Pendula.Proof.Comparison.compareFiles old root true)
  | "snapshot", [root, output] =>
    let (path, f) ← fromFront (← captureFrozen root output)
    return .forUnit f.unit path.toString
  | "rebuild", [path] =>
    let f ← reopen path
    let keys ← f.moduleKeys
    let lines := keys.map fun (name, key) => s!"module {name} key={key}"
    return .forUnit f.unit (String.intercalate "\n" ((← f.report) :: lines ++ [f.unit.render]))
  | "compare", [path, root] =>
    let f ← reopen path
    let report ← f.report
    requireUnchanged f path root
    return .forUnit f.unit s!"SOURCES_MATCH approval=unchecked {report}"
  | "reference", [path, project, serial, output] =>
    let some generation := serial.toNat? | block "USAGE" "GENERATION"
    let f ← reopen path
    unless f.unit.tables.isEmpty do throw (unsupportedApproval f.unit cmd)
    let text ← Pendula.Approval.reference f project generation
    publishNew output text
    return .forUnit f.unit s!"PROPOSAL {output} approval=unchecked proof=none publication=NO"
  | "check", [path, root] =>
    match ← Pendula.Approval.checkSnapshot Pendula.Approval.authority path root with
    | .ok report => return .plain report
    | .error unit => throw (unsupportedApproval unit cmd)
  | "compile", files =>
    let unit ← fromFront (build (← files.mapM load))
    return .forUnit unit unit.render
  | "run", name :: rest =>
    let files := rest.takeWhile (· != "--")
    let "--" :: inputs := rest.drop files.length | block "USAGE" usage
    let unit ← fromFront (build (← files.mapM load))
    if unit.tables.isEmpty then return .plain (← fromFront (unit.run name inputs)).render
    match unit.run name inputs with
    | .ok value => return .tableValue unit value
    | .error issue =>
      throw <| ({issue, exitCode := if issue.tag == "EVAL_LIMIT" then 2 else 1} : Failure).inUnit unit
  | "--help", [] | "help", [] => return .plain usage
  | _, _ => block "USAGE" usage

def main (args : List String) : IO UInt32 := do
  let cmd :: rest := args | do IO.eprintln usage; return 1
  Pendula.Command.run cmd rest (execute cmd)
