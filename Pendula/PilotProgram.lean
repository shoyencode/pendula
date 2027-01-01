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
  ("Naturels.pdl", "87a30f914e2dbc582360ecff756028cf95cd32569c699f6f3c0d1270f6ea088c"),
  ("Decision.pdl", "c2a12a604656a870af92158e17487da41bc4bcfc8aa48e0d88dc7ba7ed341ee4"),
  ("Ponderation.pdl", "5660d2e379257d6ef905b3c3e7b208cfa080e52d73c7a52265b0011449e3f105"),
  ("Somme.pdl", "3be709fc46d41a33076ec4128849e3fd079fe743412a25d5eb7349642187199a"),
  ("Opcodes.pdl", "180970d23cda8497dca9d6b26b5c8df628d5187621dba823b9280352f1d87300"),
  ("Circuit.pdl", "dcb15faf2f99ed36490f7623242f65bfec660ef13dab6505fcfa68203ff7390b"),
  ("Blocs.pdl", "7a4f457d56d835352acdfbb20dd77f250d90d4567d508f4429264614686360fc"),
  ("Colonnes.pdl", "cfa15ff6dc1543a49735478c067e66733a552a16f8e3d101b0c969373a8bf1ee"),
  ("Temoin.pdl", "a967724d1bc97a315c7907c5ce8c7baafc14db3d50f761ff1a3a68199c87f7bd")]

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
