import Decoupling.LOCC.CostGeneral
import Decoupling.LOCC.MixedRepairDiagonal

/-!
# Unconditional reciprocal conversion rates for a Bell source

A joint preparation sequence supplies the direct coding inequality for every
positive rate below the reciprocal cost. The marginal converse and equality
of the two costs give the other inequality, including the zero-cost case.
-/

open QIT Filter
open scoped Topology ENNReal

namespace Decoupling.LOCC
noncomputable section

variable {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  {σ : State (c × d)}

/-- Use a worst-case preparation protocol on locally prepared data.
The input length tends to infinity even for bounded preparation budgets. -/
theorem achievable_joint_of_cost_lt_inv {r : ℝ} (hr : 0 < r)
    (hc : entanglementCost σ < (ENNReal.ofReal r)⁻¹) :
    achievableConversionRate phi2State σ (ENNReal.ofReal r) := by
  obtain ⟨u, hu, hur⟩ := sInf_lt_iff.mp hc
  obtain ⟨B, P, he, hb⟩ := (show achievablePrepRate σ u from hu)
  let m (n : ℕ) := ⌊r⁻¹ * (n : ℝ)⌋₊
  choose τ hτ using fun n ↦ exists_mixedBell_conversion (σ.tensorPowerBipartite n) (P n)
  choose T _ hT using fun n ↦ (hτ n).fitSource (ρ := phi2State) (m := B n) (n := m n)
  refine ⟨m, id, T, tendsto_nat_floor_mul_atTop _ (inv_pos.mpr hr), ?_, ?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ jointError_nonneg _ _) ?_ he
    filter_upwards [hb] with n hn
    have hfit : B n ≤ m n := by
      apply Nat.le_floor
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ENNReal.ofReal_mul (inv_pos.mpr hr).le, ENNReal.ofReal_inv_of_pos hr,
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      exact hn.trans (mul_le_mul_of_nonneg_right hur.le zero_le)
    have hzero := hT n hfit
    unfold State.traceNormDistance QIT.traceNormDistance at hzero
    have heq := State.ext (sub_eq_zero.mp ((traceNorm_eq_zero_iff _).mp
      (le_antisymm hzero (traceNorm_nonneg _))))
    unfold conversionJointError
    rw [heq]
    exact preparationErrorAt_le_preparationError (B n) (P n) (σ.tensorPowerBipartite n) (τ n)
  filter_upwards with n
  have hm : (m n : ℝ) ≤ r⁻¹ * (n : ℝ) := Nat.floor_le (by positivity)
  have h := ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left hm hr.le).trans_eq (mul_inv_cancel_left₀ hr.ne' _))
  rw [ENNReal.ofReal_mul hr.le, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at h
  exact h

theorem inv_entanglementCost_le_rate (σ : State (c × d)) :
    (entanglementCost σ)⁻¹ ≤ conversionRate phi2State σ := by
  by_contra! hlt
  obtain ⟨r, _, hr, hs⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have h := achievable_joint_of_cost_lt_inv (ENNReal.ofReal_pos.mp (zero_le.trans_lt hr))
    (ENNReal.lt_inv_iff_lt_inv.mp hs)
  exact hr.not_ge (le_sSup h)

theorem conversionRate_phi2_eq_inv (σ : State (c × d)) :
    conversionRate phi2State σ = (entanglementCost σ)⁻¹ := by
  refine le_antisymm ((conversionRate_le_conversionRateMarginal _ _).trans ?_)
    (inv_entanglementCost_le_rate σ)
  rw [conversionRateMarginal_phi2_eq_inv, marginalPreparationCost_eq_entanglementCost]

theorem reciprocalRateIdentifications (σ : State (c × d)) :
    ReciprocalRateIdentifications σ :=
  ⟨conversionRate_phi2_eq_inv σ, conversionRateMarginal_phi2_eq_inv σ⟩

/-- Global, marginal and both catalytic criteria agree for every target. -/
theorem mixedConversion_phi2 (σ : State (c × d)) : ConversionTheoremConclusion phi2State σ := by
  apply conversionRates_eq_of_main_inequalities phi2State σ _
    (conversionRateCatalyticMarginal_le_of_distillable phi2State σ distillableEntanglement_phi2_pos)
  rw [conversionRate_phi2_eq_inv, conversionRateMarginal_phi2_eq_inv,
    marginalPreparationCost_eq_entanglementCost]

theorem conversionRateCatalytic_phi2_eq_inv (σ : State (c × d)) :
    conversionRateCatalytic phi2State σ = (entanglementCost σ)⁻¹ :=
  (mixedConversion_phi2 σ).2.1.symm.trans (conversionRate_phi2_eq_inv σ)

theorem conversionRateCatalyticMarginal_phi2_eq_inv (σ : State (c × d)) :
    conversionRateCatalyticMarginal phi2State σ = (entanglementCost σ)⁻¹ :=
  (mixedConversion_phi2 σ).2.2.symm.trans (conversionRate_phi2_eq_inv σ)

end
end Decoupling.LOCC
