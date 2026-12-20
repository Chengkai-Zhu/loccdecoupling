import Decoupling.LOCC.ReliabilityAttainment

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ρ : State (a × b))

example (γ : ℝ) : IsCompact {ξ : State (a × b) | ξ.relativeEntropy ρ ≤ (γ : EReal)} :=
  reliabilityFeasible_compact ρ γ

example (hf : reverseRelativeEntropy ρ ≠ ⊤) :
    ReverseEntropyAttainmentHypothesis ρ := reliabilityReverseAttainment ρ hf

example (h : ReliabilityCostProperties a b) :
    FeasibleCostAttainmentHypothesis ρ := reliabilityFeasibleAttainment ρ h

#print axioms Decoupling.LOCC.reliabilityFeasible_compact
#print axioms Decoupling.LOCC.reliabilityReverseAttainment
#print axioms Decoupling.LOCC.reliabilityReverse_zero_iff
#print axioms Decoupling.LOCC.reliabilityCost_continuous
#print axioms Decoupling.LOCC.reliabilityFeasibleAttainment
#print axioms Decoupling.LOCC.reliabilityMinimum
