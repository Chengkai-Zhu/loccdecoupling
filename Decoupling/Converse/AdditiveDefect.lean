import Decoupling.Converse.PositiveFilter
import Decoupling.Converse.FilteredState
import QIT.States.TraceNorm.PositivePart

/-!
# Normalized substates from additive defects

This proves the step from (S49) to (S50) of Grinko–Lami with the explicit
normalization factor and purified-distance radius.
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.Converse

variable {X : Type} [Fintype X] [DecidableEq X]

/-- An additive positive-part defect gives a nearby normalized state with
multiplicative loss `1 / (1 - δ)`. Neither operator need have full support. -/
theorem exists_substate_of_positive_defect (α : State X) (B : CMatrix X) (hB : 0 ≤ B)
    {δ : ℝ} (hδ : δ < 1) (hdef : ((α.matrix - B)⁺).trace.re ≤ δ) :
    ∃ ξ : State X, ξ.purifiedDistance α ≤ Real.sqrt δ ∧
      ξ.matrix ≤ (1 / (1 - δ)) • B := by
  obtain ⟨G, hG, hG1, hle, hp⟩ := exists_filter_of_positive_defect α B hB
  have hp' : 1 - δ ≤ payoff α (G * G) := (sub_le_sub_left hdef 1).trans hp
  have hpos := lt_of_lt_of_le (sub_pos.mpr hδ) hp'
  obtain ⟨ξ, hξ, hd⟩ := exists_filtered_state α G hG hG1 hpos
  refine ⟨ξ, hd.trans (Real.sqrt_le_sqrt (by linarith)), ?_⟩
  rw [hξ, one_div]
  exact (smul_le_smul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)).trans
    (smul_le_smul_of_nonneg_right (inv_anti₀ (sub_pos.mpr hδ) hp') hB)

/-- A larger dominating operator can only decrease the positive-part defect. -/
theorem trace_posPart_mono {A B : CMatrix X} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A ≤ B) : (A⁺).trace.re ≤ (B⁺).trace.re := by
  let P := positiveSpectralProjector A hA
  have hp := positiveSpectralProjector_posSemidef A hA
  have htr := trace_mul_posSemidef_re_nonneg (Matrix.le_iff.mp h) hp
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
    positiveSpectralProjector_score_eq_posPart_trace] at htr
  exact (sub_nonneg.mp htr).trans
    (hermitian_trace_mul_effect_le_posPart_trace B P hB hp (positiveSpectralProjector_le_one A hA))

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A separable majorant with an additive defect bounds the normalized smooth
max-relative entropy. This is the implication (S49) to (S50). -/
theorem smoothingExponent_le_of_positive_defect (ρ : State (Prod a b)) (j : ℕ)
    (σ : State (Prod (TensorPower a j) (TensorPower b j))) (hσ : IsSeparable σ)
    {l δ : ℝ} (hδ : δ < 1)
    (hdef : (((ρ.tensorPowerBipartite j).matrix - (2 ^ l : ℝ) • σ.matrix)⁺).trace.re ≤ δ) :
    smoothingExponent a b ρ j (Real.sqrt δ) ≤ l + Real.logb 2 (1 / (1 - δ)) := by
  obtain ⟨ξ, hd, hle⟩ := exists_substate_of_positive_defect (ρ.tensorPowerBipartite j) _
    (smul_nonneg (by positivity) σ.pos.nonneg) hδ hdef
  unfold smoothingExponent
  refine csInf_le ⟨0, ?_⟩ ⟨ξ, σ, hσ, ?_, hd⟩
  · rintro l' ⟨ξ', τ', _, hle', _⟩
    exact nonneg_of_le_rpow_smul hle'
  · rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr (sub_pos.mpr hδ)),
      mul_comm, mul_smul]
    exact hle

end Decoupling.Converse
