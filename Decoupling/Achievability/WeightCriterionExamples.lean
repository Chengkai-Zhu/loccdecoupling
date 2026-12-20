import Decoupling.Achievability.WeightCriterion

open QIT Decoupling.LOCC
namespace Decoupling.Achievability

example (σ : State (Fin 2)) (C : PolarControl 2)
    (hw : ∀ s h : ℕ, 1 ≤ s → 1 ≤ h → s+h < h^2 →
      BadBlockWeights (by decide) s h (psdSqrt σ.matrix) C) :
    HasTailBlocks (by decide) σ C :=
  hasTailBlocks_of_weights _ σ C hw

#print axioms OccupiedWeightData.witness
#print axioms OccupiedWeightData.witness_eq
#print axioms hasTailBlocks_of_weights
#print axioms eqFree_of_badBlockWeights

end Decoupling.Achievability
