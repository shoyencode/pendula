import Pendula.Proof.Certificate

set_option autoImplicit false

namespace Pendula.Proof

open Pendula.Front

def functionToken (d : Decl Ty) : Token :=
  {d.name with text := (d.name.text.splitOn "::").getLast?.getD d.name.text}

inductive Verdict where
  | proved | refuted | indeterminate
  deriving BEq, Inhabited

def Verdict.code : Verdict → UInt32
  | .proved => 0
  | .refuted => 1
  | .indeterminate => 2

def Verdict.label : Verdict → String
  | .proved => "PROVED"
  | .refuted => "REFUTED"
  | .indeterminate => "INDETERMINATE"

def Verdict.combine (a b : Verdict) : Verdict :=
  if a == .refuted || b == .refuted then .refuted
  else if a == .indeterminate || b == .indeterminate then .indeterminate
  else .proved

structure Failure where
  issue : Issue
  exitCode : UInt32 := 2
  classification : Option String := none
  tableUnit : Option UnitK := none
  /-- Only the function being checked is concerned: it stays open and the run goes on. Only K/2
  says so, about its own limits. -/
  oneFunction : Bool := false
  /-- When one of K/2's limits ends the run: each function that met one, with which, the one where
  the run ran out first. -/
  limited : List (String × String) := []

def Failure.inUnit (failure : Failure) (unit : UnitK) : Failure :=
  if unit.tables.isEmpty then failure else {failure with tableUnit := some unit}

abbrev Control := ExceptT Failure IO

def block {α : Type} (tag : String) (detail := "") : Control α :=
  throw {issue := {tag, detail}}

def rejectCertificate {α : Type} (reason : String) : Control α :=
  throw {issue := {tag := "CERT_REJECTED", detail := reason}, exitCode := 3}

structure Witness where
  inputs : List (String × Value)
  allowed : List Value := []
  candidate : Option Value := none
  before : Option Value := none
  after : Option Value := none

structure Finding where
  issue : Issue
  operation : Option String := none
  obligation : Option String := none
  clauses : List Token := []
  witness : Option Witness := none
  reason : Option String := none
  baseline : Bool := false

structure Goal where
  id : String
  status : String
  formula : Formula
  existential : Bool := false
  witness : Option Witness := none

structure Change where
  kind : String
  name : String
  oldValue : Option String
  newValue : Option String
  deriving Lean.ToJson

structure FunctionReport where
  decl : Decl Ty
  verdict : Verdict
  goals : List Goal
  diagnostics : List Finding
  changes : List Change := []
  classification : Option String := none
  baseline : Bool := false

structure Report where
  current : Snapshot.Frozen
  subject : String
  functions : List FunctionReport
  baseline : Option Snapshot.Frozen := none
  changes : List Change := []

def Report.verdict (report : Report) : Verdict :=
  if report.functions.isEmpty then .indeterminate
  else report.functions.foldl (fun acc r => acc.combine r.verdict) .proved

def Report.findings (report : Report) : List Finding :=
  report.functions.flatMap (·.diagnostics)

end Pendula.Proof
