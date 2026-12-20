import Decoupling.LOCC.ReliabilityWinterJoint

open scoped ENNReal
open Filter QIT
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ρ : State (a × b)) {s : ℕ → ℕ}

example {γ : ℝ} (hγ : 0 ≤ γ) (P : ProtocolSequence (a := a) (b := b) s)
    (hP : ProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) s P) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ liminf (budgetRate s) atTop := by
  rcases hγ.eq_or_lt with rfl | hp
  · simp [reliabilityCost_zero ρ (fun ξ ↦ reliabilityRelativeEntropy_nonneg ξ ρ)
      (fun ξ ↦ reliabilityRelativeEntropy_faithful ξ ρ)]
  exact reliabilityConverse_liminf ρ hp P hP

#print axioms entanglementCost_le_liminf
#print axioms reliabilityCostAccounting_liminf
#print axioms reliabilityConverse_oneBit_liminf
#print axioms reliabilityConverse_liminf

end Decoupling.LOCC
