"""Changes a COPY of the repository so that its official checker reads split certificates.

    python3 -I limits/split/apply.py COPY [--steps N] [--tree-nodes N] [--formula-size N] [--restart]

--restart checks each function on a new thread, so the kernel's step counter starts again.
(IO.setNumHeartbeats 0 did not do that: the same three functions still ran out of steps.)
--quiet leaves the measure lines out, for the existing tests.
The measures print on stderr: `SEARCH`, `SIZE` and `GOAL` lines."""
import argparse, pathlib, shutil

p = argparse.ArgumentParser()
p.add_argument("copy", type=pathlib.Path)
p.add_argument("--steps", type=int, default=65536)
p.add_argument("--tree-nodes", type=int, default=8192)
p.add_argument("--formula-size", type=int, default=5_000_000)
p.add_argument("--restart", action="store_true")
p.add_argument("--quiet", action="store_true")
a = p.parse_args()
here = pathlib.Path(__file__).resolve().parent
root = a.copy
proof = root / "Pendula/Proof"
for src in (here.parent / "Tree.lean", here.parent / "review/Auto.lean", here.parent / "review/Leaves.lean", here / "Split.lean"):
    shutil.copy(src, proof / src.name)


def sub(file, old, new, count=1):
    path = root / file
    s = path.read_bytes().decode()
    if "\r\n" in s:
        old, new = old.replace("\n", "\r\n"), new.replace("\n", "\r\n")
    assert s.count(old) == count, (file, old, s.count(old))
    path.write_bytes(s.replace(old, new).encode())


c = "Pendula/Proof/Certificate.lean"
sub(c, "import Pendula.Proof.Semantics\n", "import Pendula.Proof.Semantics\nimport Pendula.Proof.Split\n")
sub(c, "  | closed (weights : Formula.Weights)\n",
    "  | closed (weights : Formula.Weights)\n  | split (shape : String) (weights : Formula.Weights)\n")
sub(c, "def maxCertificateBytes := 1048576\n", f"""def maxCertificateBytes := 1048576
def maxTreeNodes := {a.tree_nodes}

def Evidence.isClosed : Evidence → Bool
  | .closed _ | .split .. => true
  | .witness _ | .unknown => false

def Evidence.isSplit : Evidence → Bool
  | .split .. => true
  | .closed _ | .witness _ | .unknown => false

def Record.hasSplit (r : Record) : Bool :=
  ([r.domain, r.violation, r.undefinedPost, r.ambiguous] ++ r.alternative.toList).any (·.isSplit)

-- A certificate with a split has its own format; the others are unchanged.
def splitSuffix := ":split"
""")
sub(c, """  unless [formatVersion, recordFormatVersion, tableFormatVersion].contains c.format &&
      expected.all (· == c.format) do throw "CERT_PROFILE"
""", """  let split := c.records.any (·.hasSplit)
  unless [formatVersion, recordFormatVersion, tableFormatVersion].any (fun base =>
      c.format == (if split then base ++ splitSuffix else base) &&
      expected.all (· == base)) do throw "CERT_PROFILE"
""")

k = "Pendula/Proof/Kernel.lean"
sub(k, "#[{module := `Pendula.Proof.Model}]", "#[{module := `Pendula.Proof.Split}]")
sub(k, "  | .closed ws =>\n    unless formula.bounded", """  | .split text ws =>
    let some shape := Shape.decode maxTreeNodes text | rejectCertificate "TREE_SHAPE"
    let some paths := Shape.leaves [] formula shape | rejectCertificate "TREE_SHAPE"
    unless admissibleWeights paths ws do rejectCertificate "WEIGHTS_SHAPE"
    let proof := mkApp4 (mkConst ``Shape.closedSplit) goal (toExpr shape) (toExpr ws) trueRefl
    submit env name (mkApp (mkConst ``Formula.Empty) goal) proof
  | .closed ws =>
    unless formula.bounded""")
sub(k, "    if let .closed _ := answer then\n", "    if answer.isClosed then\n")

r = "Pendula/Proof/Replay.lean"
sub(r, """  | .closed _ => match domain with
    | .witness _ => "PROVED"
    | .closed _ => "VACUOUS"
""", """  | .closed _ | .split .. => match domain with
    | .witness _ => "PROVED"
    | .closed _ | .split .. => "VACUOUS"
""")
sub(r, "  | .closed _ =>\n    verdict := .refuted\n", "  | .closed _ | .split .. =>\n    verdict := .refuted\n")
sub(r, """    | some (.closed _) =>
      let tag := match r.undefinedPost with | .closed _ => "CONTRADICTORY_POST" | _ => "NO_RESULT"
""", """    | some (.closed _) | some (.split ..) =>
      let tag := if r.undefinedPost.isClosed then "CONTRADICTORY_POST" else "NO_RESULT"
""")
sub(r, """      | some (.closed _) => "IMPOSSIBLE\"""", """      | some (.closed _) | some (.split ..) => "IMPOSSIBLE\"""")
sub(r, "  unless cert.format == formatFor f && cert.snapshot == f.id do", """  let base := formatFor f
  let split := cert.records.any (·.hasSplit)
  unless cert.format == (if split then base ++ splitSuffix else base) && cert.snapshot == f.id do""")
if a.restart:
    sub(r, "    functions := functions.push (← confirm env f.unit o r)\n",
        "    let task ← IO.asTask (prio := .dedicated) (confirm env f.unit o r).run\n"
        "    let result ← IO.ofExcept task.get\n    functions := functions.push result\n")

m = "Pendula/Proof/Comparison.lean"
sub(m, """  | .closed _, _, _ | _, .witness _, _ | _, _, .witness _ => .refuted
  | .witness _, .closed _, .closed _ => .proved
  | _, _, _ => .indeterminate
""", """  | d, v, u =>
    match d, v, u with
    | .closed _, _, _ | .split .., _, _ | _, .witness _, _ | _, _, .witness _ => .refuted
    | .witness _, v, u => if v.isClosed && u.isClosed then .proved else .indeterminate
    | _, _, _ => .indeterminate
""")
sub(m, "  let (answer, reason) := Search.search a.slots q\n", """  let t0 ← IO.monoMsNow
  let (answer, reason) := Search.search a.slots q
  let nodes := match answer with | .split s _ => s.length | _ => 0
  let t1 ← IO.monoMsNow
""")
sub(m, """  if let .unknown := answer then
    let finding""", """  if let .unknown := answer then
    IO.eprintln s!"GOAL {b.decl.name.text} {id} unknown nodes={nodes} search={t1 - t0}ms reason={reason.getD ""}"
    let finding""")
sub(m, "  Kernel.compareEvidence env a.slots q answer\n", """  Kernel.compareEvidence env a.slots q answer
  let kind := match answer with | .witness _ => "witness" | .split .. => "split" | _ => "closed"
  IO.eprintln s!"GOAL {b.decl.name.text} {id} {kind} nodes={nodes} search={t1 - t0}ms kernel={(← IO.monoMsNow) - t1}ms"
""")

s = "Pendula/Proof/Search.lean"
sub(s, "def search (width : Nat) (goal : Formula) : Evidence × Option String := Id.run do\n", """-- The split search. It is not trusted: the kernel rechecks the shape and every leaf.
private structure Walk where
  nodes : Nat := 0
  shape : String := ""
  weights : Array (List Nat) := #[]
  found : Option Assignment := none
  stopped : Bool := false
  pending : Bool := false
  limited : Bool := false

private partial def walk (width : Nat) (goal : Formula) (path : List Row) (f : Formula) :
    StateM Walk Unit := do
  if (← get).stopped || (← get).found.isSome then return
  modify fun w => {w with nodes := w.nodes + 1}
  if (← get).nodes > maxTreeNodes then
    modify fun w => {w with stopped := true}
    return
  let lit := Tree.lit? f
  if lit == some false then
    modify fun w => {w with shape := w.shape.push '0'}
    return
  let leaf := fun (w : Walk) => {w with shape := w.shape.push '0'}
  let constraints := path.mapIdx (constraint width path.length)
  let solved := solveBranch constraints width
  match solved with
  | .clash ns =>
    if ns.sum > maxCopies then modify fun w => leaf {w with limited := true}
    else if !Formula.check [path] [ns] then modify fun w => leaf {w with pending := true}
    else modify fun w => leaf {w with weights := w.weights.push ns}
    return
  | .solution v =>
    if goal.eval v then
      modify fun w => {w with found := some v}
      return
  | _ => pure ()
  match Auto.first f with
  | none =>
    match solved with
    | .limit => modify fun w => leaf {w with limited := true}
    | _ => modify fun w => leaf {w with pending := true}
  | some r =>
    modify fun w => {w with shape := w.shape.push '1'}
    walk width goal (r :: path) (Tree.subst r true f)
    walk width goal (r.flip :: path) (Tree.subst r false f)

private def splitSearch (width : Nat) (goal : Formula) : Evidence × Option String :=
  let (_, w) := (walk width goal [] goal).run {}
  dbg_trace s!"SEARCH split nodes={w.nodes} leaves={w.weights.size} stopped={w.stopped}"
  match w.found with
  | some v => (.witness v, none)
  | none =>
    if w.stopped then (.unknown, some "TREE_LIMIT")
    else if w.limited then (.unknown, some "ELIMINATION_LIMIT")
    else if w.pending then (.unknown, some "NO_DERIVATION")
    else (.split w.shape w.weights.toList, none)

def search (width : Nat) (goal : Formula) : Evidence × Option String := Id.run do
""")
sub(s, """  if !goal.bounded then return (.unknown, some "BRANCH_LIMIT")\n""",
    "  if !goal.bounded then return splitSearch width goal\n")
sub(s, "  return ⟨formatFor f, f.id, ← Snapshot.sha256 f.unit.render, tasks.map record⟩\n",
    """  let records := tasks.map record
  let format := if records.any (·.hasSplit) then formatFor f ++ splitSuffix else formatFor f
  return ⟨format, f.id, ← Snapshot.sha256 f.unit.render, records⟩
""")

# Sizes of the formulas, counted on the flows before any formula is built.
s = "Pendula/Proof/Semantics.lean"
sub(s, "def maxSymbolicSteps := 4096\n", f"""def maxSymbolicSteps := {a.steps}
def maxFormulaSize := {a.formula_size}

private def formulaSize : Formula → Nat
  | .lit _ | .test _ => 1
  | .neg a => 1 + formulaSize a
  | .both a b | .either a b => 1 + formulaSize a + formulaSize b

-- An upper bound of the size of `t.query q`, given up as soon as it passes `cap`.
private def querySize (cap : Nat) (q : Exit → Option Nat) : Flow → Option Nat
  | .stop out => q out
  | .branch g y n => do
    let a ← querySize cap q y
    let b ← querySize cap q n
    let total := 4 + 2 * formulaSize g + a + b
    guard (total ≤ cap); return total
  | .restrict g y => do
    let a ← querySize cap q y
    let b ← q .outside
    let total := 4 + 2 * formulaSize g + a + b
    guard (total ≤ cap); return total

private def modelSize (cap : Nat) (m : Model) : Option (Nat × Nat × Nat × Nat) := do
  let one := fun (_ : Exit) => some 1
  let domain ← querySize cap one m.entry
  let body ← querySize cap one m.checkedBody
  let post ← querySize cap one m.left
  let pair ← querySize cap (fun x => querySize cap (fun y => some (formulaSize (x.different y))) m.right) m.left
  let violation := 2 + domain + domain + body
  let undefinedPost := 1 + domain + post
  let ambiguous := 1 + domain + pair
  guard (violation ≤ cap && undefinedPost ≤ cap && ambiguous ≤ cap)
  return (domain, violation, undefinedPost, ambiguous)
""")
sub(s, "      let (model, work) ← named ((describe ctx).run {})\n", """      let (model, work) ← named ((describe ctx).run {})
      let some (x, y, z, w) := modelSize maxFormulaSize model
        | throw (d.name.message "FORMULA_LIMIT" d.name.text)
      dbg_trace s!"SIZE {d.name.text} steps={maxSymbolicSteps - work.fuel} domain={x} violation={y} defined={z} unique={w}"
""")

if a.quiet:
    for f in ("Search", "Semantics", "Comparison"):
        path = proof / f"{f}.lean"
        lines = path.read_bytes().decode().split("\n")
        path.write_bytes("\n".join(l for l in lines if "dbg_trace s!" not in l and 'IO.eprintln s!"GOAL' not in l).encode())
