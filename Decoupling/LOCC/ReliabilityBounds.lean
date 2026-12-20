import Decoupling.LOCC.ReliabilitySeparable

/-! # Exponential-accuracy bounds with the entropic hypotheses discharged -/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal
open QIT Matrix

namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem reliabilityRate_ge_root_of_costProperties
    (ρ ω χ : State (a × b)) (h : ReliabilityCostProperties a b)
    (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1) (hρ : ρ = convexMix w hw0.le hw1.le ω χ)
    (hec : ECConvexityHypothesis ρ χ)
    (hχlt : (entanglementCost χ).toReal < (entanglementCost ρ).toReal)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    ENNReal.ofReal (((entanglementCost ρ).toReal - (entanglementCost χ).toReal) *
        min 1 (Real.sqrt (γ * w * Real.log 2 / (1 - w)))) ≤
      reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) :=
  reliabilityRate_ge_root ρ ω χ w hw0 hw1 hρ (converseCostHypothesis_of_costProperties ρ h)
    hec (reliabilityECFinite ρ) (reliabilityECFinite χ) hχlt γ hγ

/-- Interpolating with any supported separable state yields a linear cost bound.
The upper bound on divergence is expressed in bits. -/
theorem reliabilityCost_interpolation (ρ χ : State (a × b)) (hs : QIT.IsSeparable.{0, 0, 0} χ)
    (hec : ECConvexityHypothesis ρ χ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (γ : ℝ) (hγ : (t : EReal) * χ.relativeEntropy ρ ≤ (γ : EReal)) :
    (entanglementCost ρ).toReal * t ≤ converseCost ρ γ := by
  have hd := reliabilityRelativeEntropy_convex ρ χ (1 - t) (by linarith) (by linarith)
  have hswap : convexMix (1 - t) (by linarith) (by linarith) χ ρ = convexMix t ht ht' ρ χ := by
    apply State.ext
    change ((1 - (1 - t) : ℝ) : ℂ) • χ.matrix + ((1 - t : ℝ) : ℂ) • ρ.matrix =
      ((1 - t : ℝ) : ℂ) • ρ.matrix + (t : ℂ) • χ.matrix
    rw [sub_sub_cancel, add_comm]
  rw [hswap, ← EReal.coe_one, ← EReal.coe_sub, sub_sub_cancel] at hd
  have hm := converseCostMin_le_of_feasible (hd.trans hγ)
  have hu := hec t ht ht'
  rw [reliabilitySeparable_zero hs, ENNReal.toReal_zero] at hu
  unfold converseCost
  linarith

/-- The reverse-divergence rate bound needs convexity only along segments to
minimizing separable states. No separate faithfulness, finiteness or minimizer
assumption enters the proof. At infinite reverse divergence the right slope is zero. -/
theorem reliabilityRate_ge_reverse_of_costProperties (ρ : State (a × b))
    (h : ReliabilityCostProperties a b)
    (hec : ∀ χ : State (a × b), QIT.IsSeparable.{0, 0, 0} χ →
      χ.relativeEntropy ρ = reverseRelativeEntropy ρ → ECConvexityHypothesis ρ χ)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    ENNReal.ofReal ((entanglementCost ρ).toReal *
        min 1 (γ / (reverseRelativeEntropy ρ).toReal)) ≤
      reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) := by
  by_cases hf : reverseRelativeEntropy ρ = ⊤
  · simp [hf]
  by_cases hz : reverseRelativeEntropy ρ = 0
  · simp [hz]
  have hpos : 0 < reverseRelativeEntropy ρ :=
    lt_of_le_of_ne (le_iInf fun ξ ↦ reliabilityRelativeEntropy_nonneg ξ.val ρ) (Ne.symm hz)
  have hp := EReal.toReal_pos hpos hf
  obtain ⟨χ, hs, hm, _⟩ := reliabilityReverseAttainment ρ hf
  let t := min 1 (γ / (reverseRelativeEntropy ρ).toReal)
  have ht : 0 ≤ t := le_min zero_le_one (div_nonneg hγ hp.le)
  have hle : t * (reverseRelativeEntropy ρ).toReal ≤ γ :=
    (le_div_iff₀ hp).mp (min_le_right _ _)
  have hb : (t : EReal) * χ.relativeEntropy ρ ≤ (γ : EReal) := by
    have hh := EReal.coe_le_coe_iff.mpr hle
    rw [EReal.coe_mul, EReal.coe_toReal hf (ne_of_gt (bot_lt_of_lt hpos)), ← hm] at hh
    exact hh
  exact (ENNReal.ofReal_le_ofReal (reliabilityCost_interpolation ρ χ hs (hec χ hs hm) t ht
    (min_le_left _ _) γ hb)).trans (converseCostHypothesis_of_costProperties ρ h γ hγ)

end Decoupling.LOCC
