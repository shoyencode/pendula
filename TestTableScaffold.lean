import Pendula.Proof.Certificate

set_option autoImplicit false

open Pendula Pendula.Front Pendula.Proof

private def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"{System.Platform.target} 2E::{label}")

private def token (text : String) : Token := ⟨"Temoin.pdl", 1, 1, text⟩

private def table : TableDecl :=
  ⟨token "Temoin::T", TableLayout.capacity, token "Temoin::Paire"⟩

private def signature (inputs : List Ty) (output : Ty) : Decl Ty :=
  ⟨token "temoin", false, inputs.map (fun ty => (token "arg", ty)), output,
    [], .node (token "true") .bool (.boolean true) []⟩

def main : IO Unit := do
  let t := table.ty
  let pair := Ty.record "Temoin::Paire" [("quantite", .i32), ("titulaire", .i32)]
  let ins := Ty.outcome t ["Doublon", "Pleine"]
  let insArgs := [t, .i32, .i32, .i32]
  check "layout" (t.width == 7 && t.nodes == 8 && TableLayout.entryOffset 1 == 4)
  let widths := [(signature [] t).totalSlots,
    (signature [t, .i32] (.outcome pair ["Absent"])).totalSlots,
    (signature insArgs ins).totalSlots,
    (signature [t, .i32] (.outcome t ["Absent"])).totalSlots,
    (signature [t, .i32] .bool).totalSlots, (signature [t, t] .bool).totalSlots]
  check "signatures" (widths == [14, 14, 26, 24, 12, 18])
  let atLimit := (signature (insArgs ++ List.replicate 6 .bool) ins).totalSlots
  let above := (signature (insArgs ++ List.replicate 7 .bool) ins).totalSlots
  check "slots-32-33" (atLimit == 32 && atLimit <= maxSlots && above == 33 && above > maxSlots)
  let source ← IO.ofExcept (parseSource "Temoin.pdl"
    "module Temoin; record Paire { quantite: I32, titulaire: I32 }
     table T[2] of Paire;
     fn f() -> T ensures exacte: result = table_empty[T]; { table_empty[T] }")
  check "syntaxe-table" (source.tables.map (fun d => (d.name.text, d.capacity)) == [("T", 2)])
  let unit ← IO.ofExcept (build [source])
  check "frontal-table" (unit.tables.map (fun d => (d.name.text, d.payload.text)) ==
    [("Temoin::T", "Temoin::Paire")])
  check "rendu-K" (("\n" ++ unit.render ++ "\n").contains
    "\ntable Temoin::T[2](Temoin::Paire)\nfn Temoin::f(")
  check "execution-table" ((← IO.ofExcept (unit.run "Temoin::f" [])) == .table "Temoin::T" [])
  let frozen : Snapshot.Frozen := ⟨"", ⟨Snapshot.tableProfile, []⟩, [source], unit⟩
  let tasks ← IO.ofExcept (obligations frozen)
  check "preuve-table" (tasks.map (fun o => (o.decl.name.text, o.slots, o.tableProfile)) ==
    [("Temoin::f", 14, true)])
  IO.println "2E scaffold: layouts and active profile OK"
