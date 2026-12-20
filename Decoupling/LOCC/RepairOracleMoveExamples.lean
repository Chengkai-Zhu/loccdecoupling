import Decoupling.LOCC.RepairOracleMove

open QIT Decoupling.LOCC

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

example (x : X) (y : Y) (z : Fin 3) : repairMoveLeftEquiv X Y (Fin 3) (x,y,z) = ((x,z),y) := rfl

example : BellRealizable (ceilLog2 3) (Channel.reindex (repairMoveLeftEquiv X Y (Fin 3))) := by
  simpa only [Fintype.card_fin] using repairMoveLeft X Y (Fin 3)

example : BellRealizable (ceilLog2 3)
    (Channel.reindex (repairMoveLeftEquiv X Y (Fin 3)).symm) := by
  simpa only [Fintype.card_fin] using repairMoveRight X Y (Fin 3)

#print axioms Decoupling.LOCC.BellRealizable.exchange
#print axioms Decoupling.LOCC.repairMoveLeft
#print axioms Decoupling.LOCC.repairMoveRight
