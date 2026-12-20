import Decoupling.LOCC.ReliabilitySeparable
import Decoupling.LOCC.ConversionPhysical
import Decoupling.Converse.ThresholdConverse

/-! # Faithfulness of operational entanglement cost

The additional-copies converse applies with no initial copies. Local replacement
of the input registers allows us to use a preparation tree with exactly its
original physical Bell supply. Only the target must be entangled.
-/

open Filter QIT
open scoped ENNReal Topology

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A nonseparable state requires linearly many physical Bell pairs for
preparation at fixed accuracy, even when the error is defined by an infimum. -/
theorem reliabilityPreparation_lower (ρ : State (a × b))
    (hρ : ¬ QIT.IsSeparable.{0, 0, 0} ρ) :
    ∃ u C : ℝ, 0 < u ∧ 0 < C ∧ ∀ n budget : ℕ, 1 ≤ n →
      iidOperationalPreparationError n budget ρ < 1 / 4 →
      (n : ℝ) * u - C * Real.sqrt n ≤ (budget : ℝ) := by
  obtain ⟨u, C, hu, hC, hg⟩ := Decoupling.Converse.additionalCopies_unconditional ρ hρ
  refine ⟨u, C, hu, hC, fun n budget hn he ↦ ?_⟩
  by_contra! hsmall
  apply he.not_ge
  apply le_operationalPreparationError
  intro P
  by_contra! hp
  let τ := ρ.tensorPowerBipartite n
  let A : Channel (TensorPower a (n-n)) (TensorPower a n) := Channel.replacer τ.marginalA
  let B : Channel (TensorPower b (n-n)) (TensorPower b n) := Channel.replacer τ.marginalB
  have hr : BellRealizable budget ((effectiveChannel budget P).comp (A.prod B)) := by
    have h := (BellRealizable.localChannels A B).thenChannel
      (protocolEffectiveChannel_realizable P)
    rw [zero_add] at h
    exact h
  obtain ⟨Q, _, hQ⟩ := hr
  apply hsmall.not_ge
  apply hg n n budget hn le_rfl Q
  let ξ := ρ.tensorPowerBipartite (n-n)
  change traceNorm (Q.realization.map ((appendBellResource budget).map ξ.matrix) -
    τ.matrix) ≤ _
  rw [hQ]
  exact (preparationErrorAt_le_preparationError budget P τ ((A.prod B).applyState ξ)).trans hp.le

/-- The leading coefficient of any such fixed-accuracy bound is a lower bound
on every achievable rate. The square-root correction vanishes after division. -/
theorem reliabilityPreparation_rate (ρ : State (a × b)) {u C : ℝ}
    (h : ∀ n budget : ℕ, 1 ≤ n → iidOperationalPreparationError n budget ρ < 1 / 4 →
      (n : ℝ) * u - C * Real.sqrt n ≤ (budget : ℝ)) :
    ENNReal.ofReal u ≤ entanglementCost ρ := by
  apply le_entanglementCost
  rintro r ⟨budget, P, he, hr⟩
  have hs : Tendsto (fun n : ℕ ↦ Real.sqrt n / (n : ℝ)) atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Real.sqrt_div_self] using hi
  have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (u - C * (Real.sqrt n / (n : ℝ))))
      atTop (𝓝 (ENNReal.ofReal u)) := by
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    simpa using (tendsto_const_nhds (x := u) |>.sub (hs.const_mul C))
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop 1, he.eventually (gt_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 4)), hr] with n hn hen hrn
  have hnon : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  apply (ENNReal.mul_le_mul_iff_left hnon (ENNReal.natCast_ne_top n)).mp
  apply le_trans _ hrn
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' (Nat.cast_nonneg n),
    ← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hn', mul_comm u]
  exact h n _ hn ((operationalPreparationError_le_preparationError _ (P n) _).trans_lt hen)

/-- Strict positivity for every entangled state, without a support condition. -/
theorem entanglementCost_pos_of_not_isSeparable (ρ : State (a × b))
    (hρ : ¬ QIT.IsSeparable.{0, 0, 0} ρ) : 0 < entanglementCost ρ := by
  obtain ⟨u, C, hu, _, h⟩ := reliabilityPreparation_lower ρ hρ
  exact (ENNReal.ofReal_pos.mpr hu).trans_le (reliabilityPreparation_rate ρ h)

/-- Zero operational cost characterizes separability in all finite dimensions. -/
theorem reliabilityECFaithfulness : ECFaithfulness (a := a) (b := b) := by
  intro ρ
  refine ⟨fun he ↦ ?_, reliabilitySeparable_zero⟩
  by_contra hρ
  exact (entanglementCost_pos_of_not_isSeparable ρ hρ).ne' he

/-- Removing the separate faithfulness hypothesis from the saturation criterion. -/
theorem reliabilityCost_saturated_iff_of_costProperties (ρ : State (a × b))
    (h : ReliabilityCostProperties a b) {γ : ℝ} (hγ : 0 ≤ γ) :
    converseCost ρ γ = (entanglementCost ρ).toReal ↔ reverseRelativeEntropy ρ ≤ (γ : EReal) :=
  reliabilityCost_saturated_iff ρ h (fun ξ ↦ (reliabilityECFaithfulness ξ).mp) hγ

end
end Decoupling.LOCC
