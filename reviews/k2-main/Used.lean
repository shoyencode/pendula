import Lean
open Lean
/-- for each guard list: which entries nothing in the build needs, on this tree -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  let env ← importModules (mods.toArray.map ({module := ·})) {} (loadExts := false)
  let text ← IO.FS.readFile "TestGuardCode.lean"
  let text := text.replace "\r" ""
  let sect (n : String) : List String :=
    let body := ((text.splitOn s!"private def {n} : List String :=")[1]!.splitOn "]")[0]!
    ((body.splitOn "\"").zipIdx.filter (·.2 % 2 == 1)).map (·.1)
  let mut exts : Array String := #[]
  let mut names : Array Name := #[]
  let mut parts : Array String := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless (`Pendula).isPrefixOf m || m == `VerifyPendula do continue
    let d := env.header.moduleData[i]!
    for (e, xs) in d.entries do unless xs.isEmpty do unless exts.contains e.toString do exts := exts.push e.toString
    for n in d.constNames do
      names := names.push n
      for p in n.components do if let .str _ s := p then if s.startsWith "_" && !parts.contains s then parts := parts.push s
  let ns := names.map (·.toString)
  IO.println s!"plainExtensions unused: {(sect "plainExtensions").filter (!exts.contains ·)}"
  IO.println s!"opaques absent: {(sect "opaques").filter (!ns.contains ·)}"
  IO.println s!"opaques not opaque: {(sect "opaques").filter fun s => (names.find? (·.toString == s)).any fun n => !((env.find? n) matches some (.opaqueInfo _))}"
  IO.println s!"indexed without _impl: {(sect "indexedTypes").filter (fun s => !ns.contains (s ++ ".ctorIdx._impl"))}"
  IO.println s!"indexed missing: {ns.filter (fun s => s.endsWith ".ctorIdx._impl" && !(sect "indexedTypes").contains (s.dropEnd 14).toString)}"
  IO.println s!"syntaxKinds absent: {(sect "syntaxKinds").filter (!ns.contains ·)}"
  IO.println s!"_ parts: {parts.filter fun p => !["_proof_","_simp_","_sizeOf_","_sparseCasesOn_","_aux_"].any (p.startsWith ·)}"
