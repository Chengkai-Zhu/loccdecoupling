import Decoupling.LOCC.ReliabilityConvexProtocol

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ σ : State (a × b)) (p : unitInterval) (n : ℕ) :
    ConversionStep 0 0 (bipartiteProd (ρ.tensorPowerBipartite n) (σ.tensorPowerBipartite n))
      ((convexMix p p.2.1 p.2.2 ρ σ).tensorPowerBipartite n) := by
  simpa [flaggedTailWeight_eq_zero_of_budget_ge_n _ _ _ le_rfl] using
    reliabilityMixRoute ρ σ p n n n

#print axioms Decoupling.LOCC.reliabilityMixRoute
#print axioms Decoupling.LOCC.reliabilityPrepare_of_product
#print axioms Decoupling.LOCC.reliabilityMixPrepare
