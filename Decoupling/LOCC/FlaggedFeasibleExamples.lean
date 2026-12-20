import Decoupling.LOCC.FlaggedFeasible

/-! Tests of the scalar feasible region for the balanced reference. -/

open QIT Decoupling.LOCC

example (γ : ℝ) :
    (∃ ξ : State (Fin 3 × Fin 3),
      ξ.relativeEntropy (flaggedQutritState flaggedHalfParameter) ≤ (γ : EReal) ∧
        (entanglementCost ξ).toReal ≤ 0) ↔ 1 ≤ γ := by
  rw [flaggedFeasible_iff]
  constructor
  · rintro ⟨q,hq,h⟩
    rw [le_antisymm h q.2.1] at hq
    simpa [Decoupling.Probability.binaryEntropy2_zero] using hq
  intro h
  refine ⟨0, ?_, le_rfl⟩
  simpa [Decoupling.Probability.binaryEntropy2_zero] using h

#print axioms flaggedFeasible
#print axioms flaggedFeasible_iff
