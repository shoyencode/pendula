import Pendula.Command

def main (args : List String) : IO UInt32 :=
  Pendula.Command.run "verify" args Pendula.Command.verifyArgs
