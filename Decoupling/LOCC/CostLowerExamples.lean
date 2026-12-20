import Decoupling.LOCC.CostLower

/-! Consequences of the orthogonal mixture lower bound. -/

open QIT Decoupling.LOCC
open scoped ComplexOrder MatrixOrder

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (h : ∀ σ χ : State (a × b), ∀ P : CMatrix (a × b),
    P.IsHermitian → P * P = P → P * σ.matrix = σ.matrix → P * χ.matrix = 0 →
      ∀ ε : ℝ, 0 < ε → ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < ε ∧
        (entanglementCost σ).toReal ≤
          (entanglementCost (convexMix p p.2.1 p.2.2 σ χ)).toReal + ε)
    (ρ : State (a × b)) :
    marginalPreparationCost ρ = entanglementCost ρ ∧ FeasibleCostAttainmentHypothesis ρ := by
  have hc := entanglementCost_continuous_of_toReal_lower
    (entanglementCost_lower_of_orthogonal h)
  exact ⟨(entanglementCost_continuousAt_iff_marginal_eq ρ).mp hc.continuousAt,
    reliabilityFeasibleAttainment_of_lsc ρ hc.lowerSemicontinuous⟩

#print axioms repairSupport_mul_eq_zero
#print axioms entanglementCost_lower_of_orthogonal
#print axioms entanglementCost_continuous_of_toReal_lower
