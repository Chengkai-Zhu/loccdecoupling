import Decoupling.LOCC.MixedEnvelope

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (σ : State (a × b)) (h : LowerSemicontinuousAt entanglementCost σ) :
    marginalPreparationCost σ = entanglementCost σ :=
  (marginalPreparationCost_eq_iff_lsc σ).mpr h
#print axioms MixedMarginalBlock.exists_nearby_cost
#print axioms exists_nearby_cost_of_marginal
#print axioms marginalPreparationCost_eq_liminf
#print axioms marginalPreparationCost_eq_iff_lsc
end
end Decoupling.LOCC
