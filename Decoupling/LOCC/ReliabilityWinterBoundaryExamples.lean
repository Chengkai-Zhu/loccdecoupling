import Decoupling.LOCC.ReliabilityWinterBoundary

open scoped ENNReal
open Filter QIT
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {ρ : State (a × b)} {s : ℕ → ℕ}

example (h : ∀ ξ, ECConvexityHypothesis ξ ρ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) :=
  reliabilityConverseCost_of_convex ρ h γ hγ

#print axioms reliabilityBoundary_of_convex
#print axioms OneBitProtocolAdmissible.cost_limsup_of_convex
#print axioms reliabilityConverseCost_of_convex

end Decoupling.LOCC
