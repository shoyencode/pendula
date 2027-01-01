import Pendula.Eval
import Lean.Elab.Term
import Lean.Elab.Deriving.ToExpr

/-!
The program of the K/2 pilot, as one value: `pilotUnit`.

It is compiled from the nine modules of `examples-noyau/` while this file is
elaborated, and is what the pilot runs. So a theorem about `pilotUnit` is a
theorem about the program that runs, and nothing about the parser or the compiler
is needed to state it. The hashes of the modules are here too: changing one
rebuilds the program.
-/

set_option autoImplicit false

namespace Pendula.Proof.Pilot

open Lean Elab Term Pendula.Front

def pilotModules : List (String × String) := [
  ("Naturals.pdl", "f6273be21081db16a7544c5ace136a03e9156d249ce9a781fc11ea215f1582eb"),
  ("Decision.pdl", "412ce18e9a9a951d5aa75a632822371b663ca647a475bde0df9732ff03b33906"),
  ("Scaling.pdl", "6abb9b0f68d4eafb8b7d383c68a6f568cd21bfb9c4a203787af05a613a92e46d"),
  ("Sum.pdl", "c1290b920a6fb7dc54f80fa5a5ec28dadea0855e078d654880d47dc39b0ce331"),
  ("Opcodes.pdl", "95d7b3ea84d10efb34a6f286c631193d68eb8920909648e262f2944406f75d0f"),
  ("Circuit.pdl", "fda3c2680720d33b52fe71bb1931c2bee2a354e88d2f56715724b64b383d0f35"),
  ("Blocks.pdl", "3832681452af876d1b69968898726ff17982c3966eaa00ebf4fffa911df1c571"),
  ("Columns.pdl", "540757237fab3795cfaa1c658296cf72276c820c0aa8c24e8277a450b936b7d7"),
  ("Witness.pdl", "d5cd966a8cdf3fe751c45680c0fc1d3c0ba2caad056802ad6b84eee622d11e9d")]

deriving instance ToExpr for Token
deriving instance ToExpr for TableEntry
deriving instance ToExpr for Value
deriving instance ToExpr for Ty
deriving instance ToExpr for Op
deriving instance ToExpr for Tree
deriving instance ToExpr for Clause
deriving instance ToExpr for Decl
deriving instance ToExpr for RecordDecl
deriving instance ToExpr for TableDecl
deriving instance ToExpr for UnitK

/-- The nine modules, compiled during elaboration and written as a literal. -/
elab "compiled_pilot%" : term => do
  let some root := (System.FilePath.mk (← getFileName)).parent.bind (·.parent)
    | throwError "no project folder above {← getFileName}"
  let sources ← pilotModules.mapM fun (name, _) => do
    let path := "examples-noyau/" ++ name
    match parseSource path (← IO.FS.readFile (root / path)) with
    | .ok source => pure source
    | .error issue => throwError "{issue}"
  match build sources with
  | .ok unit => return toExpr unit
  | .error issue => throwError "{issue}"

set_option maxRecDepth 100000 in
def pilotUnit : UnitK := compiled_pilot%

end Pendula.Proof.Pilot
