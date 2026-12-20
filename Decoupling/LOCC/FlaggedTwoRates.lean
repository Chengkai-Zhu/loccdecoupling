import Decoupling.LOCC.FlaggedBalancedRates
import Decoupling.LOCC.FlaggedRelativeEntropy
import Decoupling.LOCC.ReliabilityFaithfulnessSaturation
import Decoupling.LOCC.ReliabilityDistill
import Decoupling.LOCC.FlaggedFeasible

/-! Both curves in Eq. `sm:eq:two-rates`. Minimization for the second
curve ranges over all two-qutrit states, including coherent candidates. -/

open QIT Decoupling.Probability
open scoped ENNReal

namespace Decoupling.LOCC

private theorem cost_real_flagged (p : unitInterval) :
    (entanglementCost (flaggedQutritState p)).toReal = p := by
  rw [(distillation_flaggedQutritState_eq p).2, ENNReal.toReal_ofReal p.2.1]

/-- A flagged minimizer for the full relative-entropy constraint in bits. -/
theorem isLeast_flaggedHalf_cost {γ : ℝ} (hγ : 0 ≤ γ) :
    IsLeast {r : ℝ | ∃ ξ : State (Fin 3 × Fin 3),
      ξ.relativeEntropy (flaggedQutritState flaggedHalfParameter) ≤ (γ : EReal) ∧
      r = (entanglementCost ξ).toReal} (binaryEntropy2Inv (max 0 (1 - γ))) := by
  have hm := isLeast_balancedCostFeasible hγ
  let p : unitInterval := ⟨_, hm.1.1⟩
  refine ⟨⟨flaggedQutritState p, ?_, (cost_real_flagged p).symm⟩, ?_⟩
  · rw [relativeEntropy_flaggedQutritState_flaggedHalfParameter]
    exact EReal.coe_le_coe_iff.mpr hm.1.2
  · rintro _ ⟨ξ,hξ,rfl⟩
    obtain ⟨q,hq,hle⟩ := flaggedFeasible ξ hξ
    exact (hm.2 (show (q : ℝ) ∈ balancedCostFeasible γ from ⟨q.2,hq⟩)).trans hle

theorem converseCostMin_flaggedHalf {γ : ℝ} (hγ : 0 ≤ γ) :
    converseCostMin (flaggedQutritState flaggedHalfParameter) γ =
      binaryEntropy2Inv (max 0 (1 - γ)) :=
  (isLeast_flaggedHalf_cost hγ).csInf_eq

theorem reliabilityCost_flaggedHalf {γ : ℝ} (hγ : 0 ≤ γ) :
    reliabilityCost (flaggedQutritState flaggedHalfParameter) γ =
      1 / 2 - binaryEntropy2Inv (max 0 (1 - γ)) := by
  rw [← converseCost_eq_reliabilityCost, converseCost, converseCostMin_flaggedHalf hγ,
    cost_real_flagged]
  rfl

theorem reliabilityCost_eq_balancedLowerCurve {γ : ℝ} (hγ : 0 ≤ γ) :
    reliabilityCost (flaggedQutritState flaggedHalfParameter) γ = balancedLowerCurve γ := by
  rw [reliabilityCost_flaggedHalf hγ, balancedLowerCurve_eq hγ]

/-- The rate takes its exponent in nats. The cost constraint uses bits. -/
theorem flagged_two_rates {γ : ℝ} (hγ : 0 ≤ γ) :
    reliabilityRate (flaggedQutritState flaggedHalfParameter) (ENNReal.ofReal (γ * Real.log 2)) =
      ENNReal.ofReal (1 - 2 * binaryEntropy2Inv (max 0 (1 - γ / 2))) ∧
    reliabilityCost (flaggedQutritState flaggedHalfParameter) γ =
      1 / 2 - binaryEntropy2Inv (max 0 (1 - γ)) := by
  rw [ENNReal.ofReal_mul hγ]
  exact ⟨reliabilityRate_flaggedQutritState_half _ rfl hγ, reliabilityCost_flaggedHalf hγ⟩

theorem flaggedHalf_reverse_le_iff {γ : ℝ} (hγ : 0 ≤ γ) :
    reverseRelativeEntropy (flaggedQutritState flaggedHalfParameter) ≤ (γ : EReal) ↔ 1 ≤ γ := by
  rw [← reliabilityCostMin_zero_iff_reverse _ hγ, converseCostMin_flaggedHalf hγ]
  constructor
  · intro he
    by_contra! h
    rw [max_eq_right (by linarith : 0 ≤ 1 - γ)] at he
    have hpos := strictMonoOn_binaryEntropy2Inv
      (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
      (show 1 - γ ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩) (by linarith)
    rw [binaryEntropy2Inv_zero, he] at hpos
    exact lt_irrefl _ hpos
  · intro h
    rw [max_eq_left (by linarith : 1 - γ ≤ 0), binaryEntropy2Inv_zero]

theorem reverseRelativeEntropy_flaggedHalf :
    reverseRelativeEntropy (flaggedQutritState flaggedHalfParameter) = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using (flaggedHalf_reverse_le_iff (γ := 1) (by norm_num)).mpr le_rfl
  by_contra! h
  obtain ⟨γ,hγ,hlt⟩ := EReal.exists_between_coe_real h
  have hne : max 0 γ < (1 : ℝ) :=
    max_lt zero_lt_one (EReal.coe_lt_coe_iff.mp (by simpa using hlt))
  exact hne.not_ge ((flaggedHalf_reverse_le_iff (le_max_left 0 γ)).mp
    (hγ.le.trans (EReal.coe_le_coe_iff.mpr (le_max_right 0 γ))))

end Decoupling.LOCC
