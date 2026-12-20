import Decoupling.LOCC.ReliabilityBlocks

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ : State (a × b)) (k : ℕ) :
    ConversionStep 0 0 (ρ.tensorPowerBipartite k) (ρ.tensorPowerBipartite 0) :=
  reliabilityTrim ρ (Nat.zero_le _)

#print axioms Decoupling.LOCC.reliabilitySplit
#print axioms Decoupling.LOCC.reliabilityDiscard
#print axioms Decoupling.LOCC.reliabilityTrim
#print axioms Decoupling.LOCC.reliabilityGroup
#print axioms Decoupling.LOCC.reliabilityUngroup
