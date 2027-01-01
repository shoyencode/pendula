"""Builds the prototype reading from Pendula/Proof/Semantics.lean (issue 69). Study only.

python3 -I variant.py module ROOT        writes ROOT/Study/Reading.lean, the new reading in the
                                         namespace Pendula.Study, beside the untouched old one
python3 -I variant.py copy ROOT MODE     rewrites a throwaway copy of the repository;
                                         MODE is join (Booleans only), named (numbers too, large merged Booleans named)
                                         or nums (numbers named, Booleans never)
"""
import pathlib, sys

command, root = sys.argv[1], pathlib.Path(sys.argv[2])
source = (root / "Pendula/Proof/Semantics.lean").read_text()


def sub(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


JOIN = r'''
deriving instance BEq for Formula

-- Whether a formula has at most `room` nodes. Formulas are shared in memory: walking one in
-- full, or comparing two, can take exponential time.
private def within : Formula → Nat → Option Nat
  | _, 0 => none
  | .lit _, r + 1 | .test _, r + 1 => some r
  | .neg a, r + 1 => within a r
  | .both a b, r + 1 | .either a b, r + 1 => (within a r).bind (within b)

private def and' (a b : Formula) : Formula :=
  match a, b with
  | .lit true, x => x
  | x, .lit true => x
  | .lit false, _ => .lit false
  | _, .lit false => .lit false
  | x, y => .both x y

private def or' (a b : Formula) : Formula :=
  match a, b with
  | .lit false, x => x
  | x, .lit false => x
  | .lit true, _ => .lit true
  | _, .lit true => .lit true
  | x, y => .either x y

private def sameNumber (a b : Number) : Bool :=
  a.pos.bias == b.pos.bias && a.pos.coeff == b.pos.coeff &&
  a.neg.bias == b.neg.bias && a.neg.coeff == b.neg.coeff

-- Whether two values of the two sides of an `if` can be made one.
private partial def mergeable (names : Bool) : Sym → Sym → Bool
  | .flag _, .flag _ => true
  | .num a, .num b => names || sameNumber a b
  | .record n xs, .record m ys =>
    n == m && xs.length == ys.length &&
      (xs.zip ys).all fun (x, y) => x.1 == y.1 && mergeable names x.2 y.2
  | .success a, .success b => mergeable names a b
  | .failure a, .failure b => a == b
  | _, _ => false

private def returned : Flow → Option (List Sym)
  | .stop (.returned v) => some [v]
  | .stop _ => some []
  | .branch _ y n => do return (← returned y) ++ (← returned n)
  | .restrict .. => none

-- Every slot that is not a named one holds an encoded I32, a tag or a length.
private def upper (w : Work) (i : Nat) : Int :=
  if i < w.base then 4294967295 else w.uppers[i - w.base]?.getD 0

private def span (w : Work) (x : Lin) : Int :=
  x.coeff.zipIdx.foldl (fun t (c, i) => t + Int.ofNat c * upper w i) (Int.ofNat x.bias)

private def lowest (w : Work) (n : Number) : Int := Int.ofNat n.pos.bias - span w n.neg
private def highest (w : Work) (n : Number) : Int := span w n.pos - Int.ofNat n.neg.bias

-- A named value is a new slot `x`, read as `x - offset`, with one definition.
private def nameNumber (g : Formula) (a b : Number) : Build Number := do
  if sameNumber a b then return a
  let w ← get
  let slot := w.base + w.uppers.size
  let offset := (-(min (lowest w a) (lowest w b))).toNat
  let top := (max (highest w a) (highest w b) + Int.ofNat offset).toNat
  let x : Number := ⟨.var slot, .const offset⟩
  set {w with uppers := w.uppers.push (Int.ofNat top), defs := w.defs.push (.number slot offset g a b)}
  return x

private def nameFlag (f : Formula) : Build Formula := do
  let w ← get
  if !w.names || (within f 7).isSome then return f
  let slot := w.base + w.uppers.size
  set {w with uppers := w.uppers.push 1, defs := w.defs.push (.flag slot f)}
  return .test ⟨.const 1, .var slot⟩

private partial def choose (g : Formula) : Sym → Sym → Build Sym
  | .flag a, .flag b => do
    if (within a 64).isSome && a == b then return .flag a
    return .flag (← nameFlag (or' (and' g a) (and' (.neg g) b)))
  | .num a, .num b => do return .num (← nameNumber g a b)
  | .record n xs, .record _ ys => do
    let fields ← (xs.zip ys).mapM fun (x, y) => do return (x.1, ← choose g x.2 y.2)
    return .record n fields
  | .success a, .success b => do return .success (← choose g a b)
  | a, _ => return a

-- One value for all the sides that return, and for each other exit the condition to reach it.
private def merge : Flow → Build (Option Sym × List (Exit × Formula))
  | .stop (.returned v) => return (some v, [])
  | .stop e => return (none, [(e, .lit true)])
  | .restrict .. => throw "STUDY_RESTRICT"
  | .branch g y n => do
    let (a, fa) ← merge y
    let (b, fb) ← merge n
    let value ← match a, b with
      | some a, some b => do pure (some (← choose g a b))
      | some a, none => pure (some a)
      | none, x => pure x
    let exits := fa.map (fun (e, c) => (e, and' g c)) ++ fb.map (fun (e, c) => (e, and' (.neg g) c))
    return (value, exits)

private def joinable (t : Flow) : Build Bool := do
  let w ← get
  if !w.joins then return false
  let .branch .. := t | return false
  let some (first :: second :: rest) := returned t | return false
  return (second :: rest).all (mergeable w.names first)

-- Sequencing extends only successful paths'''

# The reading: merge before the rest of the program is copied under each branch.
text = sub(source, "  sites : Array Issue := #[]\n\nprivate abbrev",
           "  sites : Array Issue := #[]\n  joins : Bool := false\n  names : Bool := false\n"
           "  base : Nat := 0\n  uppers : Array Int := #[]\n  defs : Array Def := #[]\n\nprivate abbrev")
text = sub(text, "private structure Work where", '''inductive Def where
  | number (slot offset : Nat) (guard : Formula) (yes no : Number)
  | flag (slot : Nat) (value : Formula)

def Def.formula : Def → Formula
  | .number slot offset g a b =>
    let x : Number := ⟨.var slot, .const offset⟩
    .either (.both g (x.same a)) (.both (.neg g) (x.same b))
  | .flag slot f =>
    let x : Formula := .test ⟨.const 1, .var slot⟩
    .either (.both f (.both x (.test ⟨.var slot, .const 1⟩))) (.both (.neg f) (.test ⟨.var slot, .const 0⟩))

def Def.all (ds : List Def) : Formula :=
  ds.foldr (fun d rest => match rest with | .lit true => d.formula | r => .both d.formula r) (.lit true)

private structure Work where''')
text = sub(text, "-- Sequencing extends only successful paths", JOIN.lstrip("\n"))
text = sub(text, "private def next (t : Flow) (k : Sym → Build Flow) : Build Flow := do\n  step\n",
           "private partial def next (t : Flow) (k : Sym → Build Flow) : Build Flow := do\n  step\n"
           "  if ← joinable t then\n"
           "    let (some value, exits) ← merge t | throw \"STUDY_NO_VALUE\"\n"
           "    let rest ← k value\n"
           "    return exits.foldr (fun (e, c) after => .branch c (.stop e) after) rest\n")

# The definitions are assumed at every exit of the entry that is not `outside`, so that no
# theorem has to change for the prototype.
text = sub(text, "private def describe (ctx : Context) : Build Model := do", '''private def assume (a : Formula) : Flow → Flow
  | .stop .outside => .stop .outside
  | .stop e => .restrict a (.stop e)
  | .branch g y n => .branch g (assume a y) (assume a n)
  | .restrict g y => .restrict g (assume a y)

private def describe (ctx : Context) : Build Model := do''')
text = sub(text, "  for flow in [entry, m.checkedBody, m.left, m.right] do countFlow flow\n  return m\n",
           "  let defs := (← get).defs.toList\n"
           "  let m := if defs.isEmpty then m else {m with entry := assume (Def.all defs) m.entry}\n"
           "  for flow in [m.entry, m.checkedBody, m.left, m.right] do countFlow flow\n  return m\n")

if command == "module":
    start = text.index("private def step : Build Unit")
    public = text.index("-- The size of a formula is counted on the flows")
    helpers_start = text.index("-- Symbolic variables and concrete witnesses")
    helpers_end = text.index("private def scalar (ty : Ty)")
    head = text[text.index("inductive Def where"):start]
    body = text[start:helpers_start] + text[helpers_end:public] + \
        text[text.index("private def assume (a : Formula)"):text.index("def obligations (f : Snapshot.Frozen)")]
    out = ("import Pendula.Proof.Semantics\nimport Pendula.Proof.Split\n\nset_option autoImplicit false\n\n"
           "namespace Pendula.Study\n\nopen Pendula.Front Pendula.Proof\n\n" + head + body + r'''
structure Read where
  name : String
  model : Model
  sites : Array Issue
  defs : List Def
  extra : Nat
  steps : Nat

def read (joins names : Bool) (f : Snapshot.Frozen) : Except String (List Read) := do
  Reader.validate f
  let tableProfile := !f.unit.tables.isEmpty
  let mut constants := []
  let mut out := #[]
  for d in f.unit.program do
    let ctx : Context := {program := f.unit.program, constants, decl := d, locals := [], tableProfile}
    let start : Work := {joins, names, base := d.totalSlots}
    if d.constant then
      let (trace, _) ← (evaluate ctx d.body).run start
      let .returned value := trace.run [] | throw "READER_CONSTANT"
      constants := (d.name.text, value) :: constants
    else
      let (model, work) ← (describe ctx).run start
      out := out.push ⟨d.name.text, model, work.sites, work.defs.toList, work.uppers.size,
        maxSymbolicSteps - work.fuel⟩
  return out.toList

end Pendula.Study
''')
    (root / "Study").mkdir(exist_ok=True)
    (root / "Study/Reading.lean").write_text(out)
else:
    mode = sys.argv[3]
    assert mode in ("join", "named", "nums", "fallback")
    names = "true" if mode in ("named", "nums") else "false"
    if mode == "nums":
        text = sub(text, "if !w.names || (within f 7).isSome then return f", "if true then return f")
    # Only named values add slots: `join` and `fallback` leave the rest of the checker as it is.
    names_slots = mode in ("named", "nums")
    if names_slots:
        text = sub(text, "  tableProfile : Bool := false\n\n-- The mark", "  tableProfile : Bool := false\n  extra : Nat := 0\n\n-- The mark")
        text = sub(text, "goals := goals.push {decl := d, model := model.budgeted, sites, tableProfile}",
                   "goals := goals.push {decl := d, model := model.budgeted, sites, tableProfile, extra := work.uppers.size}")
    text = sub(text, "      let (model, work) ← named ((describe ctx).run {})\n",
               f"      let (model, work) ← named ((describe ctx).run {{joins := true, names := {names}, base := d.totalSlots}})\n"
               "      dbg_trace s!\"READ {d.name.text} steps={maxSymbolicSteps - work.fuel} named={work.uppers.size}\"\n")
    if mode == "fallback":
        # The current reading first: the new one only where the current one stops.
        old = text[text.index("      let (model, work) ← named ((describe ctx).run {joins"):]
        old = old[:old.index("\n") + 1]
        text = sub(text, old, """      let (model, work) ← named (match (describe ctx).run {} with
        | .error e => if e == "SYMBOLIC_LIMIT" then (describe ctx).run {joins := true, base := d.totalSlots} else .error e
        | x => x)
""")
    text = sub(text, "import Pendula.Proof.Reader\n", "import Pendula.Proof.Reader\nimport Pendula.Proof.Split\n")
    (root / "Pendula/Proof/Semantics.lean").write_text(text)

    def patch(file, old, new):
        p = root / file
        s = p.read_bytes().decode()
        if "\r\n" in s:
            old, new = old.replace("\n", "\r\n"), new.replace("\n", "\r\n")
        assert s.count(old) == 1, (file, old)
        p.write_bytes(s.replace(old, new).encode())

    if names_slots:
        patch("Pendula/Proof/Certificate.lean", "def Obligation.slots (o : Obligation) := o.decl.totalSlots",
              "def Obligation.slots (o : Obligation) := o.decl.totalSlots + o.extra")
        patch("Pendula/Proof/Certificate.lean", "def maxSlots := 32", "def maxSlots := 512")
