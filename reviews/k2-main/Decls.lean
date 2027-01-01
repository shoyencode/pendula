import Lean
open Lean
/-- Every constant of `Pendula.*` and `VerifyPendula`: kind, type hash, value hash, after a renaming read from a JSON file. -/
def word (m : Std.HashMap String String) (s : String) : String := Id.run do
  let mut out := ""; let mut cur := ""
  for c in s.toList do
    if c.isAlphanum || c == '_' || c == '\'' || c.toNat > 127 then cur := cur.push c
    else out := out ++ (m.getD cur cur) ++ c.toString; cur := ""
  return out ++ m.getD cur cur
partial def ren (m : Std.HashMap String String) : Name → Name
  | .str p s => .str (ren m p) (word m s)
  | .num p n => .num (ren m p) n
  | .anonymous => .anonymous
def conv (m : Std.HashMap String String) (e : Expr) : Expr := e.replace fun
  | .const n us => some (.const (ren m n) us)
  | .lit (.strVal s) => some (.lit (.strVal (word m s)))
  | .proj n i b => some (.proj (ren m n) i (b.replace fun | .const n us => some (.const (ren m n) us) | .lit (.strVal s) => some (.lit (.strVal (word m s))) | _ => none))
  | _ => none
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile args[0]!))
  let m : Std.HashMap String String := Std.HashMap.ofList ((← IO.ofExcept j.getObj?).toList.map fun (k, v) => (k, (v.getStr?).toOption.getD ""))
  let env ← importModules (args.drop 1 |>.toArray.map fun s => {module := s.toName}) {}
  for (n, c) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let md := env.header.moduleNames[i]!
    unless md.getRoot == `Pendula || md == `VerifyPendula do continue
    let kind := match c with | .thmInfo _ => "thm" | .defnInfo d => s!"def-{repr d.safety}" | .axiomInfo _ => "AXIOM" | .opaqueInfo _ => "opaque" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .quotInfo _ => "quot"
    let v := match c with | .defnInfo d => toString (conv m d.value).hash | .opaqueInfo d => toString (conv m d.value).hash | _ => "-"
    IO.println s!"{md}\t{ren m n}\t{kind}\t{(conv m c.type).hash}\t{v}"
