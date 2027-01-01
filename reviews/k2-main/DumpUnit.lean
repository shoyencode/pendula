import Pendula.PilotProgram
open Lean Pendula.Proof.Pilot
#eval show IO Unit from IO.println (toString (toExpr pilotUnit))
