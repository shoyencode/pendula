import Pendula.Approval

open System Pendula.Snapshot Pendula.Approval

set_option autoImplicit false

private def reject {α : Type} (code : String) (action : IO α) : IO Unit := do
  match ← action.toBaseIO with
  | .error err =>
    unless err.toString.contains code do
      throw <| IO.userError s!"{code} attendu, obtenu : {err}"
  | .ok _ => throw <| IO.userError s!"acceptation inattendue : {code}"

private def write (path : FilePath) (text : String) : IO Unit :=
  IO.FS.writeBinFile path text.toUTF8

private def ssh (args : Array String) : IO Unit := do
  let cmd := if System.Platform.isWindows then "C:\\Windows\\System32\\OpenSSH\\ssh-keygen.exe"
             else "/usr/bin/ssh-keygen"
  let result ← IO.Process.output {cmd, args, env := #[("SSH_AUTH_SOCK", none)]}
  if result.exitCode != 0 then throw <| IO.userError s!"OpenSSH: {result.stderr}"

private def policy (generation expires : Nat) : String :=
  (Lean.Json.mkObj [("project", Lean.toJson "fixture"), ("generation", Lean.toJson generation),
    ("expires", Lean.toJson expires)]).compress

private def fixture (dir : FilePath) (refText : String) : IO Unit := do
  IO.FS.createDir dir
  write (dir / "policy.json") (policy 1 4102444800)
  let file := dir / "reference.pdr"
  write file refText
  -- No agent, personal key, network access or installed authority is needed.
  IO.FS.withTempDir fun keys => do
    let key := keys / "fixture"
    ssh #["-q", "-t", "ed25519", "-N", "", "-C", "fixture", "-f", key.toString]
    let pub ← IO.FS.readFile (keys / "fixture.pub")
    write (dir / "allowed_signers") ("pendula-reviewer " ++ pub)
    ssh #["-Y", "sign", "-f", key.toString, "-n", "pendula-k2-reference-v1", file.toString]

private def testRedirect (tmp : FilePath) : IO Unit := do
  let link := tmp / "redirect"
  let target := tmp / "ordinary"
  IO.FS.createDir target
  IO.FS.createDir (target / "nested")
  write (target / "nested" / "Test.pdl") "module Test; const N:I32=1;"
  let create : IO.Process.SpawnArgs := if Platform.isWindows then
    { cmd := "C:\\Windows\\System32\\WindowsPowerShell\\v1.0\\powershell.exe"
      args := #["-NoProfile", "-NonInteractive", "-Command",
        "New-Item -ItemType Junction -Path $env:PD_LINK -Target $env:PD_DIR -ErrorAction Stop | Out-Null"]
      env := #[("PD_LINK", some link.toString), ("PD_DIR", some target.toString)] }
    else {cmd := "/usr/bin/ln", args := #["-s", target.toString, link.toString]}
  discard <| IO.Process.run create
  try
    reject "SOURCE_ROOT" (capture link tmp)
    reject "SOURCE_ROOT" (capture (link / "nested") tmp)
  finally
    if Platform.isWindows then IO.FS.removeDir link else IO.FS.removeFile link

def main : IO Unit := IO.FS.withTempDir fun tmp => do
  testRedirect tmp
  let src := tmp / "sources locales"
  let trusted := tmp / "operator"
  IO.FS.createDir src
  let limits := "module Limits; const Bound: I32 = 100;\n"
  let mainText := "module App; import Rules; fn f(x: I32) -> I32 requires dom: x < Rules::N; { x }"
  write (src / "Limits.pdl") limits
  write (src / "Rules.pdl") "module Rules; import Limits; const N: I32 = Limits::Bound;"
  write (src / "App.pdl") mainText
  write (src / "Other.pdl") "module Other; fn g() -> Bool { true }"
  let a ← capture src tmp
  let old ← reopen a
  let original ← readRegular a
  let refA ← reference old "fixture" 1
  reject "AUTHORITY_UNAVAILABLE" (checkAt trusted a src)
  fixture trusted refA
  let report ← checkAt trusted a src
  unless report.contains s!"snapshot={old.id}" && report.contains "proof=none publication=NO" do
    throw <| IO.userError "provenance ou portée absente"
  unless (← capture src tmp) == a do throw <| IO.userError "capture instable"

  write (src / "Limits.pdl") (limits.replace "100" "50")
  reject "Limits -> Rules -> App" (requireCurrent old src)
  reject "STALE" (checkAt trusted a src)
  let b ← capture src tmp
  reject "REFERENCE_MISMATCH" (checkAt trusted b src)
  let fresh ← reopen b
  let before ← old.moduleKeys
  let after ← fresh.moduleKeys
  for name in ["Limits", "Rules", "App", "Other"] do
    let some x := before.lookup name | throw <| IO.userError name
    let some y := after.lookup name | throw <| IO.userError name
    unless (x == y) == (name == "Other") do throw <| IO.userError s!"invalidation : {name}"
  unless (← reopen a).unit.render.contains "value Rules::N = 100" &&
      fresh.unit.render.contains "value Rules::N = 50" do
    throw <| IO.userError "dépendances mélangées lors de la reconstruction"

  write (src / "Limits.pdl") (limits.replace "\n" "\r\n")
  let crlf ← reopen (← capture src tmp)
  unless crlf.id != old.id && crlf.unit.render == old.unit.render do
    throw <| IO.userError "identités brute et logique confondues"
  write (src / "Limits.pdl") limits
  write (src / "App.pdl") (mainText.replace "{ x }" "{ 42 }")
  let body ← capture src tmp
  unless body != a do throw <| IO.userError "changement de corps ignoré"
  discard <| checkAt trusted body src
  write (src / "App.pdl") (mainText.replace "x <" "x <=")
  reject "REFERENCE_MISMATCH" (checkAt trusted (← capture src tmp) src)
  write (src / "App.pdl") mainText
  write (src / "New.pdl") "module New; const X: Bool = true;"
  reject "added New.pdl" (requireCurrent old src)
  IO.FS.removeFile (src / "New.pdl")
  IO.FS.removeFile (src / "Limits.pdl")
  reject "removed Limits.pdl" (requireCurrent old src)
  IO.FS.hardLink (src / "App.pdl") (src / "Limits.pdl")
  reject "NOT_REGULAR" (capture src tmp)
  IO.FS.removeFile (src / "Limits.pdl")
  write (src / "Limits.pdl") limits

  write a (original.replace "100" "50")
  reject "SNAPSHOT_CHANGED" (requireUnchanged old a src)
  reject "SNAPSHOT_ID" (reopen a)
  reject "SNAPSHOT_CONFLICT" (capture src tmp)
  write a (original.replace "target=K/2" "target=ELF")
  reject "PROFILE_CHANGED" (reopen a)
  write a (original ++ "\n")
  reject "SNAPSHOT_NONCANONICAL" (reopen a)
  write a original

  write (trusted / "policy.json") (policy 1 1)
  reject "AUTHORITY_EXPIRED" (checkAt trusted a src)
  write (trusted / "policy.json") (policy 2 4102444800)
  reject "REFERENCE_MISMATCH" (checkAt trusted a src)
  write (trusted / "policy.json") (policy 1 4102444800)
  write (trusted / "reference.pdr") (refA ++ "extra")
  reject "SIGNATURE_REJECTED" (checkAt trusted a src)
  write (trusted / "reference.pdr") refA
  let signers ← readRegular (trusted / "allowed_signers")
  write (trusted / "allowed_signers") (signers.replace "pendula-reviewer" "other")
  reject "SIGNATURE_REJECTED" (checkAt trusted a src)
  let types := tmp / "types"
  IO.FS.createDir types
  let schema := "module Types; record Reading { level:I32, enabled:Bool }"
  write (types / "Types.pdl") schema
  write (types / "Use.pdl") "module Use; import Types; fn id(x:Types::Reading) -> Types::Reading {x}"
  let path ← capture types tmp
  let first ← reopen path
  let firstRef ← reference first "fixture" 1
  write (types / "Types.pdl") (schema.replace "enabled" "active")
  let second ← reopen (← capture types tmp)
  unless first.unit.render != second.unit.render && firstRef != (← reference second "fixture" 1) &&
      (← first.moduleKeys).lookup "Use" != (← second.moduleKeys).lookup "Use" do
    throw <| IO.userError "modification du type importé invisible"
  reject "STALE" (requireCurrent first types)
  let bytes ← readRegular path
  write path (bytes.replace recordProfile profile)
  reject "PROFILE_CHANGED" (reopen path)
  IO.println "Pendula 1D: instantanés, fermeture, fraîcheur et signatures de test OK"
