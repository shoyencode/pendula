import re, sys, pathlib
root, kind = pathlib.Path(sys.argv[1]), sys.argv[2]
def sub(file, old, new):
    p = root / file
    s = p.read_bytes().decode()
    if "\r\n" in s:
        old, new = old.replace("\n", "\r\n"), new.replace("\n", "\r\n")
    assert old in s, (file, old)
    p.write_bytes(s.replace(old, new, 1).encode())
c = "Pendula/Proof/Certificate.lean"
for name, old, new in [("maxCertificateBytes", 1048576, 200000000), ("maxCopies", 256, 100000), ("maxBranches", 256, 1000000),
        ("maxRows", 96, 100000), ("maxFormulaNodes", 8192, 100000000), ("maxBoundPairs", 1024, 1000000),
        ("maxKernelSteps", 20000000, 4000000000), ("maxKernelDepth", 4096, 100000)]:
    sub(c, f"def {name} := {old}", f"def {name} := {new}")
s = "Pendula/Proof/Semantics.lean"
sub(s, "def maxSymbolicSteps := 4096", "def maxSymbolicSteps := 20000000")
sub(s, "  for flow in [entry, m.checkedBody, m.left, m.right] do countFlow flow\n",
  "  let read := maxSymbolicSteps - (← get).fuel\n  for flow in [entry, m.checkedBody, m.left, m.right] do countFlow flow\n"
  "  dbg_trace s!\"STEPS {ctx.decl.name.text} read={read} total={maxSymbolicSteps - (← get).fuel}\"\n")
if kind == "join":
    sub(s, "-- Sequencing extends only successful paths",
"""private def pureFlag : Flow → Option Formula
  | .stop (.returned (.flag f)) => some f
  | .branch g y n => do
    let a ← pureFlag y
    let b ← pureFlag n
    some (.either (.both g a) (.both (.neg g) b))
  | _ => none

-- Sequencing extends only successful paths""")
    sub(s, "  step\n  match t with\n  | .stop (.returned v) => k v\n",
           "  step\n  if let .branch .. := t then\n    if let some f := pureFlag t then return ← k (.flag f)\n  match t with\n  | .stop (.returned v) => k v\n")
