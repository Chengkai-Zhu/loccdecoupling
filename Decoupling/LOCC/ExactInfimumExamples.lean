import Decoupling.LOCC.ExactInfimum

open QIT
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ρ : State (a × b)) (hprod : HasProductVectorInSupport ρ)

include hprod in
example (n budget : ℕ) :
    iidOperationalError n budget ρ = 0 ↔
      schmidtNumber (ρ.tensorPowerBipartite n) ≤ 2 ^ budget := by
  rw [iidOperationalError_eq_zero_iff_exactBellBudget_le ρ hprod,
    exactBellBudget_eq_ceilLog2_schmidtNumber ρ n hprod, ceilLog2_le_iff]

include hprod in
example (n : ℕ) :
    IsLeast {budget | iidOperationalError n budget ρ = 0} (exactBellBudget ρ n) := by
  refine ⟨(iidOperationalError_eq_zero_iff_exactBellBudget_le ρ hprod _ _).mpr le_rfl, ?_⟩
  exact fun _ h ↦ (iidOperationalError_eq_zero_iff_exactBellBudget_le ρ hprod _ _).mp h

#print axioms exists_binary_schmidtNumber_gap
#print axioms exists_weighted_iidOperationalError_lower
#print axioms iidOperationalError_pos_of_lt_exactBellBudget
#print axioms iidOperationalError_eq_zero_iff_exactBellBudget_le
#print axioms iidOperationalError_eq_zero_iff_zeroErrorBudget

end Decoupling.LOCC
