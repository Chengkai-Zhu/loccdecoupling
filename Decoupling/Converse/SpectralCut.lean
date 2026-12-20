import Decoupling.Converse.Minimax
import QIT.States.TraceNorm.PositivePartBlock

/-!
# A spectral cutoff for the smoothing estimate

We retain the low spectrum of a positive test operator. Its complementary
projection bounds the mass of the discarded subspace against any alternative.
-/

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.Converse

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Splitting a positive operator at level `c` gives a projection onto its low
spectrum and an operator lower bound on its complementary projection. -/
theorem exists_lowSpectralCut (Q : CMatrix X) (hQ : 0 ≤ Q) {c : ℝ} (hc : 0 ≤ c) :
    ∃ P : CMatrix X, 0 ≤ P ∧ P ≤ 1 ∧ P * P = P ∧
      c • (1 - P) ≤ Q ∧ P * Q * P ≤ c • (1 : CMatrix X) := by
  let H := Q - c • (1 : CMatrix X)
  have hH : H.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp hQ).isHermitian.sub
      (Matrix.isHermitian_one.smul (show IsSelfAdjoint c from star_trivial _))
  let R := positiveSpectralProjector H hH
  let P := 1 - R
  have hP : 0 ≤ P := sub_nonneg.mpr (positiveSpectralProjector_le_one H hH)
  have hP1 : P ≤ 1 := sub_le_self _ (positiveSpectralProjector_posSemidef H hH).nonneg
  have hPP : P * P = P := by
    dsimp only [P, R]
    rw [sub_mul, one_mul, mul_sub, mul_one, positiveSpectralProjector_idempotent,
      sub_self, sub_zero]
  have hdecomp : H⁺ - H⁻ = H := CFC.posPart_sub_negPart H hH.isSelfAdjoint
  have hQeq : Q = H⁺ - H⁻ + c • (1 : CMatrix X) := by rw [hdecomp, sub_add_cancel]
  have hcomp : P * Q * P = c • P - H⁻ := by
    have hpos : P * H⁺ = 0 := by
      rw [show P = 1 - positiveSpectralProjector H hH from rfl, sub_mul, one_mul,
        positiveSpectralProjector_mul_posPart, sub_self]
    have hneg : P * H⁻ = H⁻ := by
      rw [show P = 1 - positiveSpectralProjector H hH from rfl, sub_mul, one_mul,
        positiveSpectralProjector_mul_negPart, sub_zero]
    have hneg' : H⁻ * P = H⁻ := by
      rw [show P = 1 - positiveSpectralProjector H hH from rfl, mul_sub, mul_one,
        negPart_mul_positiveSpectralProjector, sub_zero]
    rw [hQeq, mul_add, mul_sub P H⁺ H⁻, hpos, hneg, Matrix.mul_smul, mul_one, add_mul,
      sub_mul, zero_mul, hneg', Matrix.smul_mul, hPP]
    abel
  refine ⟨P, hP, hP1, hPP, ?_, ?_⟩
  · have hpsd := (Matrix.nonneg_iff_posSemidef.mp hQ).mul_mul_conjTranspose_same P
    rw [(Matrix.nonneg_iff_posSemidef.mp hP).isHermitian.eq] at hpsd
    apply sub_nonneg.mp
    rw [show Q - c • (1 - P) = H⁺ + P * Q * P by
      rw [hcomp, hQeq, smul_sub]
      abel]
    exact add_nonneg (posPart_posSemidef H).nonneg hpsd.nonneg
  · rw [hcomp]
    exact (sub_le_self _ (negPart_posSemidef H).nonneg).trans (smul_le_smul_of_nonneg_left hP1 hc)

/-- Nonpositive trace pairing against all effects forces a Hermitian matrix
to be nonpositive. The positive spectral projector is the only test needed. -/
theorem nonpos_of_trace_effects {H : CMatrix X} (hH : H.IsHermitian)
    (h : ∀ T : CMatrix X, 0 ≤ T → T ≤ 1 → (H * T).trace.re ≤ 0) : H ≤ 0 := by
  have htr := h _ (positiveSpectralProjector_posSemidef H hH).nonneg
    (positiveSpectralProjector_le_one H hH)
  rw [positiveSpectralProjector_score_eq_posPart_trace] at htr
  have hz : (H⁺).trace.re = 0 :=
    le_antisymm htr (Matrix.PosSemidef.trace_nonneg (posPart_posSemidef H)).1
  have hzero : H⁺ = 0 := (Matrix.PosSemidef.trace_eq_zero_iff (posPart_posSemidef H)).mp
    (by rw [posPart_trace_eq_re_coe, hz, Complex.ofReal_zero])
  calc
    H = H⁺ - H⁻ := (CFC.posPart_sub_negPart H hH.isSelfAdjoint).symm
    _ ≤ H⁺ := sub_le_self _ (negPart_posSemidef H).nonneg
    _ = 0 := hzero

/-- A state supported in the low spectral subspace has expectation at most `c`. -/
theorem payoff_le_of_spectralCut (ξ : State X) {P Q : CMatrix X} {c : ℝ}
    (hs : P * ξ.matrix * P = ξ.matrix) (hcut : P * Q * P ≤ c • (1 : CMatrix X)) :
    payoff ξ Q ≤ c := by
  have h := payoff_nonneg ξ (sub_nonneg.mpr hcut)
  have hcycle : (ξ.matrix * (P * Q * P)).trace = (ξ.matrix * Q).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hs]
  unfold payoff at *
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    hcycle, Complex.sub_re, Complex.smul_re, ξ.trace_re_eq_one, smul_eq_mul, mul_one] at h
  exact sub_nonneg.mp h

end

end Decoupling.Converse
