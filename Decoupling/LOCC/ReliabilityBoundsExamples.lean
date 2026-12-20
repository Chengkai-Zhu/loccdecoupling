import Decoupling.LOCC.ReliabilityBounds

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ χ : State (a × b)) (hs : QIT.IsSeparable.{0, 0, 0} χ)
    (hec : ECConvexityHypothesis ρ χ) (γ : ℝ) (hγ : χ.relativeEntropy ρ ≤ (γ : EReal)) :
    (entanglementCost ρ).toReal ≤ converseCost ρ γ := by
  simpa using reliabilityCost_interpolation ρ χ hs hec 1 zero_le_one le_rfl γ
    (by simpa using hγ)

#print axioms Decoupling.LOCC.reliabilityRate_ge_root_of_costProperties
#print axioms Decoupling.LOCC.reliabilityCost_interpolation
#print axioms Decoupling.LOCC.reliabilityRate_ge_reverse_of_costProperties
