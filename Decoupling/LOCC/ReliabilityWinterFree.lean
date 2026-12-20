import Decoupling.LOCC.ReliabilityWinterBoundary
import Decoupling.LOCC.ReliabilityConvex

/-!
# Operational reliability converse without Winter continuity

These theorems concern the rate (a limsup of budgets, followed by an infimum
over protocols). The stronger statement about a liminf for each sequence
is a separate question.
-/

open scoped ENNReal
open Filter QIT

namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem reliabilityConverseCost (ρ : State (a × b)) : ConverseCostHypothesis ρ :=
  reliabilityConverseCost_of_convex ρ (fun ξ ↦ entanglementCost_convex ξ ρ)

/-- The unconditional rate statement in bits, with the error exponent in nats. -/
theorem reliabilityRate_ge_operational (ρ : State (a × b)) {γ : ℝ} (hγ : 0 ≤ γ) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) :=
  reliabilityConverseCost ρ γ hγ

/-- The same budget lower bound holds if only the errors for a binary
reference obey the required exponent. -/
theorem reliabilityConverse_oneBit_limsup (ρ : State (a × b)) {γ : ℝ} (hγ : 0 < γ)
    {s : ℕ → ℕ} (P : ProtocolSequence (a := a) (b := b) s)
    (hP : OneBitProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) s P) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ limsup (budgetRate s) atTop :=
  hP.cost_limsup_of_convex hγ (fun ξ ↦ entanglementCost_convex ξ ρ)

end Decoupling.LOCC
