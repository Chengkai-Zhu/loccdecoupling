import Decoupling.LOCC.CostReciprocalReversible

/-! Conversion rate bounds from operational entanglement cost and distillation. -/

open Filter QIT
open scoped Topology ENNReal

namespace Decoupling.LOCC
noncomputable section
variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

/-- The source's distillable entanglement divided by the target cost is a
jointly achievable supremum lower bound, with extended division. -/
theorem distillable_div_cost_le_conversionRate (ρ : State (a × b)) (σ : State (c × d)) :
    distillableEntanglement ρ / entanglementCost σ ≤ conversionRate ρ σ := by
  by_contra! hlt
  obtain ⟨r,_,hr,hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hr0 := ENNReal.ofReal_pos.mp (zero_le.trans_lt hr)
  have hd : ENNReal.ofReal (r * (entanglementCost σ).toReal) < distillableEntanglement ρ := by
    rw [ENNReal.ofReal_mul hr0.le, ENNReal.ofReal_toReal (reliabilityECFinite σ)]
    exact ENNReal.mul_lt_of_lt_div hr'
  obtain ⟨v,_,hv,hv'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hd
  have hu : (entanglementCost σ).toReal < v / r :=
    (lt_div_iff₀' hr0).mpr ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (mul_nonneg hr0.le ENNReal.toReal_nonneg)).mp hv)
  apply hr.not_ge
  apply le_sSup
  exact achievable_joint_of_distillable ρ σ hr0 hu (by rw [mul_div_cancel₀ _ hr0.ne']; exact hv')

/-- Marginal outputs cannot exceed the cost ratio. At least one cost must
be nonzero, since the convention for zero divided by zero is zero. -/
theorem conversionRateMarginal_le_cost_div (ρ : State (a × b)) (σ : State (c × d))
    (hne : entanglementCost σ ≠ 0 ∨ entanglementCost ρ ≠ 0) :
    conversionRateMarginal ρ σ ≤ entanglementCost ρ / entanglementCost σ := by
  by_contra! hlt
  obtain ⟨t,_,ht,ht'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have ht0 := ENNReal.ofReal_pos.mp (zero_le.trans_lt ht)
  have hh := (ENNReal.div_lt_iff hne (Or.inl (reliabilityECFinite σ))).mp ht
  have hh' := (ENNReal.toReal_lt_toReal (reliabilityECFinite ρ)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (reliabilityECFinite σ))).mpr hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0.le, mul_comm] at hh'
  obtain ⟨u,hu,hu'⟩ := exists_between ((div_lt_iff₀ ht0).mpr hh')
  exact hu'.not_ge (entanglementCost_le_of_marginal_rate ρ σ ht0 ht' ((div_lt_iff₀ ht0).mp hu))

/-- A positive reversible source attains the cost ratio for every target. -/
theorem conversionRate_reversible (ρ : State (a × b)) (σ : State (c × d))
    (hED : 0 < distillableEntanglement ρ)
    (hrev : distillableEntanglement ρ = entanglementCost ρ) :
    conversionRate ρ σ = entanglementCost ρ / entanglementCost σ := by
  refine le_antisymm ((conversionRate_le_conversionRateMarginal _ _).trans
    (conversionRateMarginal_le_cost_div ρ σ (Or.inr (hED.trans_eq hrev).ne'))) ?_
  rw [← hrev]
  exact distillable_div_cost_le_conversionRate ρ σ

end
end Decoupling.LOCC
