import Decoupling.LOCC.BellTransfer

open QIT
namespace Decoupling.LOCC

example : BellRealizable 2 (Channel.reindex (moveMessage (BellHalf 2) (Fin 3) (Fin 5))) :=
  BellRealizable.transfer _ _ _

#print axioms BellRealizable.transfer
#print axioms BellRealizable.decodeTransfer

end Decoupling.LOCC
