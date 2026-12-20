import Decoupling.LOCC.ReliabilityWinterFree
import Decoupling.LOCC.ReliabilityFaithfulness
import Decoupling.LOCC.ReliabilityBounds
import QIT.HypothesisTesting.MutualInformation

/-! # Exponential accuracy for supported competitors

The same weight works at every exponent. The bound uses bits for the divergence and
converts the error exponent to nats. The product-vector case provides a finite
positive reverse divergence, including attainment on a singular support.
-/

open QIT Matrix
open scoped ComplexOrder MatrixOrder ENNReal

namespace Decoupling.LOCC

variable {a b X : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype X] [DecidableEq X]

/-- On its support a state dominates a fixed positive multiple of every density matrix. -/
theorem reliabilitySupport_weight (ρ : State X) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧
      ∀ χ : State X, Supports χ.matrix ρ.matrix → w • χ.matrix ≤ ρ.matrix := by
  classical
  let σ := psdSupportCompressedState ρ ρ.pos (Supports.refl _)
  have hp : σ.matrix.PosDef := psdSupportCompress_self_posDef ρ.matrix ρ.pos
  obtain ⟨c, hc, hle⟩ := σ.exists_pos_scalar_smul_one_le_matrix_of_posDef hp
  let w := min c (1 / 2)
  have hw : 0 < w := lt_min hc (by norm_num)
  refine ⟨w, hw, (min_le_right c _).trans_lt (by norm_num), ?_⟩
  intro χ hs
  let τ := psdSupportCompressedState χ ρ.pos hs
  have hτ : τ.matrix ≤ 1 := by
    simpa [τ.trace_re_eq_one] using State.posSemidef_le_trace_re_smul_one τ.pos
  have hh : w • τ.matrix ≤ σ.matrix :=
    (smul_le_smul_of_nonneg_left hτ hw.le).trans
      ((smul_le_smul_of_nonneg_right (min_le_left _ _) zero_le_one).trans hle)
  have h := (Matrix.le_iff.mp hh).mul_mul_conjTranspose_same (psdSupportIsometry ρ.matrix ρ.pos)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at h
  have hσ := psdSupportCompress_reconstruct_self ρ.matrix ρ.pos
  have hχ := psdSupportCompress_reconstruct_of_supports χ.pos ρ.pos hs
  dsimp only [σ, τ, psdSupportCompressedState_matrix] at h
  dsimp only at hσ hχ
  rw [hσ, hχ] at h
  exact Matrix.le_iff.mpr h

theorem reliabilityMix_of_weight (ρ χ : State X) {w : ℝ} (h0 : 0 < w) (h1 : w < 1)
    (hle : w • χ.matrix ≤ ρ.matrix) : ∃ ω, ρ = convexMix w h0.le h1.le ω χ := by
  have ht : (ρ.matrix - w • χ.matrix).trace.re = 1 - w := by
    rw [Matrix.trace_sub, Matrix.trace_smul, χ.trace_eq_one, ρ.trace_eq_one]
    simp [Complex.real_smul]
  let ω := State.normalizePSD _ (Matrix.le_iff.mp hle) (ht ▸ (sub_pos.mpr h1).ne')
  refine ⟨ω, State.ext ?_⟩
  change ρ.matrix = ((1 - w : ℝ) : ℂ) • ω.matrix + (w : ℂ) • χ.matrix
  rw [← real_smul_cMatrix, ← real_smul_cMatrix]
  unfold ω
  rw [State.normalizePSD_matrix, ht,
    smul_smul, mul_inv_cancel₀ (sub_pos.mpr h1).ne', one_smul, sub_add_cancel]

/-- Equation sm:eq:root for every admissible component weight. -/
theorem reliabilityRate_ge_root_of_weight (ρ χ : State (a × b)) {w : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hle : w • χ.matrix ≤ ρ.matrix)
    (hχ : entanglementCost χ < entanglementCost ρ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ENNReal.ofReal (((entanglementCost ρ).toReal - (entanglementCost χ).toReal) *
        min 1 (Real.sqrt (γ * w * Real.log 2 / (1 - w)))) ≤
      reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) := by
  obtain ⟨ω, hω⟩ := reliabilityMix_of_weight ρ χ hw0 hw1 hle
  exact reliabilityRate_ge_root ρ ω χ w hw0 hw1 hω (reliabilityConverseCost ρ)
    (entanglementCost_convex ρ χ) (reliabilityECFinite ρ) (reliabilityECFinite χ)
    ((ENNReal.toReal_lt_toReal (reliabilityECFinite χ) (reliabilityECFinite ρ)).mpr hχ) γ hγ

/-- Support inclusion alone supplies a weight independent of the error exponent. -/
theorem reliabilityRate_ge_root_of_support (ρ χ : State (a × b))
    (hs : Supports χ.matrix ρ.matrix) (hχ : entanglementCost χ < entanglementCost ρ) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧ w • χ.matrix ≤ ρ.matrix ∧ ∀ γ : ℝ, 0 ≤ γ →
      ENNReal.ofReal (((entanglementCost ρ).toReal - (entanglementCost χ).toReal) *
        min 1 (Real.sqrt (γ * w * Real.log 2 / (1 - w)))) ≤
      reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) := by
  obtain ⟨w, h0, h1, hw⟩ := reliabilitySupport_weight ρ
  exact ⟨w, h0, h1, hw χ hs, fun _ ↦ reliabilityRate_ge_root_of_weight ρ χ h0 h1 (hw χ hs) hχ⟩

/-- The minimizing separable state exists and has finite, strictly positive divergence. -/
theorem reliabilityReverse_product_support (ρ : State (a × b))
    (hent : ¬ QIT.IsSeparable.{0, 0, 0} ρ)
    (hprod : Decoupling.Converse.ThresholdSupportContainsProductVector ρ) :
    ReverseEntropyAttainmentHypothesis ρ ∧ 0 < (reverseRelativeEntropy ρ).toReal := by
  obtain ⟨ψ, φ, hs⟩ := hprod
  have hsep : QIT.IsSeparable.{0, 0, 0} (ψ.prod φ).state := by
    rw [PureVector.prod_state]
    exact .product _ _
  have hf : reverseRelativeEntropy ρ ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (reverseRelativeEntropy_le_of_isSeparable hsep)
    rw [State.relativeEntropy_eq_coe_of_supports _ _ hs]
    exact EReal.coe_lt_top _
  have hp : 0 < reverseRelativeEntropy ρ :=
    lt_of_le_of_ne (le_iInf fun ξ ↦ reliabilityRelativeEntropy_nonneg ξ.val ρ)
      (fun h ↦ hent ((reliabilityReverse_zero_iff ρ).mp h.symm))
  exact ⟨reliabilityReverseAttainment ρ hf, EReal.toReal_pos hp hf⟩

/-- Both inequalities in sm:eq:rev, including the zero exponent. -/
theorem reliabilityRate_ge_reverse_of_product_support (ρ : State (a × b))
    (hent : ¬ QIT.IsSeparable.{0, 0, 0} ρ)
    (hprod : Decoupling.Converse.ThresholdSupportContainsProductVector ρ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (entanglementCost ρ).toReal * min 1 (γ / (reverseRelativeEntropy ρ).toReal) ≤
      converseCost ρ γ ∧
    ENNReal.ofReal (converseCost ρ γ) ≤ reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) := by
  obtain ⟨⟨χ, hs, hm, hf⟩, hp⟩ := reliabilityReverse_product_support ρ hent hprod
  refine ⟨?_, reliabilityConverseCost ρ γ hγ⟩
  let t := min 1 (γ / (reverseRelativeEntropy ρ).toReal)
  have ht : 0 ≤ t := le_min zero_le_one (div_nonneg hγ hp.le)
  apply reliabilityCost_interpolation ρ χ hs (entanglementCost_convex ρ χ) t ht (min_le_left _ _)
  have hle : t * (reverseRelativeEntropy ρ).toReal ≤ γ :=
    (le_div_iff₀ hp).mp (min_le_right _ _)
  have hb : reverseRelativeEntropy ρ ≠ ⊥ := by
    intro he
    simp [he] at hp
  have hh := EReal.coe_le_coe_iff.mpr hle
  rw [EReal.coe_mul, EReal.coe_toReal hf hb, ← hm] at hh
  exact hh

/-- Every strictly positive exponent costs a strictly positive rate under the
entanglement and product-vector assumptions. -/
theorem reliabilityRate_pos_of_product_support (ρ : State (a × b))
    (hent : ¬ QIT.IsSeparable.{0, 0, 0} ρ)
    (hprod : Decoupling.Converse.ThresholdSupportContainsProductVector ρ)
    {γ : ℝ} (hγ : 0 < γ) :
    0 < reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) := by
  have hp := (reliabilityReverse_product_support ρ hent hprod).2
  have hc := ENNReal.toReal_pos (entanglementCost_pos_of_not_isSeparable ρ hent).ne'
    (reliabilityECFinite ρ)
  obtain ⟨hl, hr⟩ := reliabilityRate_ge_reverse_of_product_support ρ hent hprod hγ.le
  exact (ENNReal.ofReal_pos.mpr ((mul_pos hc (lt_min zero_lt_one
    (div_pos hγ hp))).trans_le hl)).trans_le hr

end Decoupling.LOCC
