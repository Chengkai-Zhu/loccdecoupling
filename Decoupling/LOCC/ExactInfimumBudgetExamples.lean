import Decoupling.LOCC.ExactInfimumBudget

open QIT Decoupling.Converse
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ : State (a × b)) (h : HasProductVectorInSupport ρ) (n k : ℕ) :
    thresholdMinBudget ρ n 0 ≤ (k : ℝ) ↔ ZeroErrorBudget ρ n k := by
  rw [thresholdMinBudget_le_nat_iff ρ n k le_rfl,
    ← iidOperationalError_eq_zero_iff_zeroErrorBudget ρ h]
  exact ⟨fun he ↦ le_antisymm he (iidOperationalError_nonneg n k ρ), fun he ↦ he.le⟩

#print axioms exists_isLeast_thresholdMinBudget
#print axioms thresholdMinBudget_le_nat_iff
#print axioms thresholdMinBudget_eq_exactBellBudget_near_zero
#print axioms thresholdMinBudget_zero_eq_ceilLog2
#print axioms n_mul_entanglementCost_le_thresholdMinBudget_zero

end Decoupling.LOCC
