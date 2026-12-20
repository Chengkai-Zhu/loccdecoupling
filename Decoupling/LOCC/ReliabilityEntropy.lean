import Decoupling.LOCC.ReliabilityPositiveRate
import Decoupling.LOCC.ExactReplacementBlock
import QIT.Information.Entropy.ConditionalEntropyConcavity

/-! # Entropic inputs for the reliability converse -/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal
open QIT Matrix Decoupling.Information

namespace Decoupling.LOCC

variable {X a b : Type} [Fintype X] [DecidableEq X]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The one-copy exact preparation bound suffices for finiteness in all dimensions. -/
theorem reliabilityECFinite : ECFiniteHypothesis (a := a) (b := b) := by
  intro ρ
  apply ne_of_lt
  apply lt_of_le_of_lt (entanglementCost_le_ceilLog2_schmidtNumber_div ρ 1 le_rfl)
  simp

theorem reliabilityRelativeEntropy_nonneg (ξ ρ : State X) : 0 ≤ ξ.relativeEntropy ρ := by
  simpa only [Channel.replacer_applyState, relativeEntropy_self] using
    State.relativeEntropy_dataProcessing_channel_ge ξ ρ (Channel.replacer ρ)

private theorem entropy_mix (ξ ρ : State X) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1 - t) * ξ.vonNeumann + t * ρ.vonNeumann ≤
      (convexMix t ht ht' ξ ρ).vonNeumann := by
  let E : Ensemble Bool X :=
    { probs := fun i ↦ if i then Real.toNNReal t else Real.toNNReal (1 - t)
      weights_sum := by
        apply Subtype.ext
        simp [Real.toNNReal_of_nonneg ht, Real.toNNReal_of_nonneg (sub_nonneg.mpr ht')]
      states := fun i ↦ if i then ρ else ξ }
  have havg : E.averageState = convexMix t ht ht' ξ ρ := by
    apply State.ext
    rw [Ensemble.averageState_matrix]
    ext i j
    simp [E, convexMix, NNReal.smul_def, Complex.real_smul, add_comm,
      Real.toNNReal_of_nonneg ht, Real.toNNReal_of_nonneg (sub_nonneg.mpr ht')]
  have h := Ensemble.vonNeumann_average_ge_sum E
  rw [havg] at h
  simpa [E, Real.toNNReal_of_nonneg ht, Real.toNNReal_of_nonneg (sub_nonneg.mpr ht'),
    add_comm] using h

theorem reliabilityRelativeEntropy_supported_formula (ξ ρ : State X) (h : Supports ξ.matrix ρ.matrix) :
    State.relativeEntropyPSDReferenceTraceLogFinite ξ ρ.matrix ρ.pos h =
      -ξ.vonNeumann - (ξ.matrix *
        cfc (fun x : ℝ ↦ if x = 0 then 0 else Real.log x) ρ.matrix).trace.re / Real.log 2 := by
  unfold State.relativeEntropyPSDReferenceTraceLogFinite
  dsimp only
  rw [State.relativeEntropyTraceLog_vonNeumann_psdSupportCompressedState_eq ξ ρ.pos h]
  have hmat : (psdSupportCompressedState ξ ρ.pos h).matrix =
      psdSupportCompress ρ.matrix ρ.pos ξ.matrix := rfl
  rw [hmat, State.relativeEntropyTraceLog_trace_mul_psdSupportLog_eq_trace_mul_cfc_logZero ξ ρ.pos h]

/-- Convexity toward the reference, including singular references and the endpoint
where the coefficient of an infinite divergence is zero. -/
theorem reliabilityRelativeEntropy_convex (ρ : State (a × b)) :
    RelativeEntropyConvexityHypothesis ρ := by
  intro ξ t ht ht'
  rcases eq_or_lt_of_le ht' with rfl | ht1
  · simp [relativeEntropy_self, ← EReal.coe_one]
  by_cases hs : Supports ξ.matrix ρ.matrix
  · have hm : Supports (convexMix t ht ht' ξ ρ).matrix ρ.matrix := by
      intro v hv
      simp only [convexMix, add_mulVec, smul_mulVec, hs v hv, hv, smul_zero, add_zero]
    rw [State.relativeEntropy_eq_coe_of_supports _ _ hm,
      State.relativeEntropy_eq_coe_of_supports _ _ hs, reliabilityRelativeEntropy_supported_formula _ _ hm,
      reliabilityRelativeEntropy_supported_formula _ _ hs, ← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_mul,
      EReal.coe_le_coe_iff]
    have hz := relativeEntropyPSDReferenceTraceLogFinite_self ρ
    rw [reliabilityRelativeEntropy_supported_formula] at hz
    have hH := entropy_mix ξ ρ t ht ht'
    simp only [convexMix, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hH ⊢
    simp only [div_eq_mul_inv] at hz ⊢
    linarith only [hH, congrArg (fun z : ℝ ↦ t * z) hz]
  · rw [State.relativeEntropy_eq_top_of_not_supports ξ ρ hs, EReal.mul_top_of_pos]
    · exact le_top
    · rw [← EReal.coe_one, ← EReal.coe_sub]
      exact EReal.coe_pos.mpr (sub_pos.mpr ht1)

end Decoupling.LOCC
