import Decoupling.LOCC.ReliabilityRouting

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ρ σ : State (a × b))

example (n : ℕ) (x : Fin n → Fin 2) :
    ConversionStep 0 0 (bipartiteProd (ρ.tensorPowerBipartite n) (σ.tensorPowerBipartite n))
      (reliabilityString ρ σ n x) :=
  reliabilityRoute ρ σ n x n n (Nat.sub_le _ _) (bellFlagCount_le n x)

#print axioms Decoupling.LOCC.reliabilityRoute
#print axioms Decoupling.LOCC.reliabilityString_average
