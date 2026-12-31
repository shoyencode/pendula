import Pendula.PilotCommand

def main : List String → IO UInt32
  | command :: args => Pendula.PilotCommand.run command args
  | [] => Pendula.PilotCommand.run "" []
