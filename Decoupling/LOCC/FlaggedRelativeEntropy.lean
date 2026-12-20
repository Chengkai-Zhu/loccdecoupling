import Decoupling.LOCC.FlaggedState
import Decoupling.Probability.BinaryEntropyInverse
import QIT.Information.Renyi.IsometryImageMean

/-!
# Relative entropy of flagged qutrit states

The flagged state has spectrum `p, 1-p, 0` with the appropriate multiplicities:
the Bell block contributes one eigenvalue `p`. This module embeds the binary
Bell/computational-flag state into the two-dimensional support of the physical
qutrit state and uses QIT's support-aware, base-two relative entropy to prove
`D(ω_p ‖ ω_{1/2}) = 1 - h₂(p)` for every `p ∈ [0,1]`, including both endpoints.
This is an unconditional analytic input to the second balanced rate curve; it
does not by itself identify the operational entanglement-cost minimization.
-/

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- The canonical balanced parameter in the unit interval. -/
def flaggedHalfParameter : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

private def flaggedBinaryWeight (p : unitInterval) (b : Bool) : ℝ :=
  if b = true then (p : ℝ) else 1 - (p : ℝ)

/-- The binary diagonal state whose two outcomes are the Bell and computational
flag branches of `flaggedQutritState`. -/
private def flaggedBinaryState (p : unitInterval) : State Bool where
  matrix := Matrix.diagonal (fun b => (flaggedBinaryWeight p b : ℂ))
  pos := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro b
    cases b
    · change (0 : ℂ) ≤ ((1 - (p : ℝ) : ℝ) : ℂ)
      exact_mod_cast sub_nonneg.mpr p.2.2
    · change (0 : ℂ) ≤ ((p : ℝ) : ℂ)
      exact_mod_cast p.2.1
  trace_eq_one := by
    rw [Matrix.trace_diagonal]
    simp [flaggedBinaryWeight]

private lemma flaggedBinaryState_half_posDef :
    (flaggedBinaryState flaggedHalfParameter).matrix.PosDef := by
  change (Matrix.diagonal (fun b : Bool =>
    (flaggedBinaryWeight flaggedHalfParameter b : ℂ)) : CMatrix Bool).PosDef
  rw [Matrix.posDef_diagonal_iff]
  intro b
  have hpos : 0 < flaggedBinaryWeight flaggedHalfParameter b := by
    cases b <;> norm_num [flaggedBinaryWeight, flaggedHalfParameter]
  exact_mod_cast hpos

private lemma xlog2_eq_mul_log_div_log_two (x : ℝ) :
    xlog2 x = x * Real.log x / Real.log 2 := by
  by_cases hx : x = 0
  · simp [xlog2, hx]
  · simp only [xlog2, hx, ↓reduceIte, log2]
    ring

private lemma real_log_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]

private theorem relativeEntropy_flaggedBinaryState_half (p : unitInterval) :
    (flaggedBinaryState p).relativeEntropy (flaggedBinaryState flaggedHalfParameter) =
      ((1 - Decoupling.Probability.binaryEntropy2 (p : ℝ) : ℝ) : EReal) := by
  let hSigma : (flaggedBinaryState flaggedHalfParameter).matrix.PosDef :=
    flaggedBinaryState_half_posDef
  let hSupport : Matrix.Supports (flaggedBinaryState p).matrix
      (flaggedBinaryState flaggedHalfParameter).matrix :=
    Matrix.Supports.of_right_posDef _ _ hSigma
  have hVon : (flaggedBinaryState p).vonNeumann =
      Decoupling.Probability.binaryEntropy2 (p : ℝ) := by
    rw [State.vonNeumann_eq_neg_sum_xlog2_of_diagonal
      (flaggedBinaryState p) (flaggedBinaryWeight p) rfl]
    simp only [Fintype.sum_bool, flaggedBinaryWeight, Bool.false_eq_true, ↓reduceIte]
    rw [xlog2_eq_mul_log_div_log_two, xlog2_eq_mul_log_div_log_two]
    unfold Decoupling.Probability.binaryEntropy2 Decoupling.Probability.binaryEntropy
    ring
  have hLog : State.psdLog (flaggedBinaryState flaggedHalfParameter).matrix hSigma =
      Matrix.diagonal (fun b : Bool =>
        ((Real.log (flaggedBinaryWeight flaggedHalfParameter b) : ℝ) : ℂ)) := by
    simpa [State.psdLog, flaggedBinaryState] using
      (cfc_diagonal_ofReal (flaggedBinaryWeight flaggedHalfParameter) Real.log)
  have hTrace : (((flaggedBinaryState p).matrix *
      State.psdLog (flaggedBinaryState flaggedHalfParameter).matrix hSigma).trace).re =
      -Real.log 2 := by
    rw [hLog]
    change (((Matrix.diagonal (fun b : Bool => (flaggedBinaryWeight p b : ℂ)) : CMatrix Bool) *
      Matrix.diagonal (fun b : Bool =>
        ((Real.log (flaggedBinaryWeight flaggedHalfParameter b) : ℝ) : ℂ))).trace).re =
      -Real.log 2
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp only [Fintype.sum_bool, flaggedBinaryWeight, flaggedHalfParameter,
      Bool.false_eq_true, ↓reduceIte]
    norm_num only
    rw [real_log_half]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    ring
  rw [State.relativeEntropy_eq_coe_of_supports _ _ hSupport,
    State.relativeEntropyPSDReferenceTraceLogFinite_eq_posDef_formula
      (flaggedBinaryState p) hSigma hSupport]
  norm_cast
  rw [hVon, hTrace]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]
  ring

private lemma flaggedBellCoefficient_mul_star :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  have hsqrt : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hsqrt_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqrt
  rw [star_inv₀]
  simp
  field_simp [hsqrt_ne]
  rw [← Complex.ofReal_pow]
  exact congrArg Complex.ofReal (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm

private lemma flaggedBellCoefficient_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  simpa using flaggedBellCoefficient_mul_star

/-- The isometry whose columns are the embedded Bell vector and `|22⟩`. -/
private def flaggedSupportIsometry :
    ReferenceIsometry Bool (Prod (Fin 3) (Fin 3)) where
  matrix x b := if b = true then qutritBellVector.amp x
    else (computationalBasisVector (2, 2)).amp x
  isometry := by
    ext i j
    refine (Matrix.mul_apply ..).trans ?_
    cases i <;> cases j <;>
      simp [Matrix.conjTranspose, Matrix.transpose,
        qutritBellVector, computationalBasisVector, Fintype.sum_prod_type,
        Fin.sum_univ_three, flaggedBellCoefficient_mul_self]
    all_goals norm_num

private theorem applyState_flaggedBinaryState (p : unitInterval) :
    (Channel.ofReferenceIsometry flaggedSupportIsometry).applyState
      (flaggedBinaryState p) = flaggedQutritState p := by
  apply State.ext
  ext x y
  simp only [Channel.applyState, Channel.ofReferenceIsometry_map,
    MatrixMap.ofReferenceIsometry_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_bool]
  rcases x with ⟨i, j⟩
  rcases y with ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [flaggedSupportIsometry, flaggedBinaryState, flaggedBinaryWeight,
      flaggedQutritState, State.convexCombination, qutritBellVector,
      computationalBasisVector, rankOneMatrix_apply, Matrix.diagonal,
      Matrix.conjTranspose, Matrix.transpose, flaggedBellCoefficient_mul_self] <;>
    linear_combination ((p : ℝ) : ℂ) * flaggedBellCoefficient_mul_self

private lemma supports_isometry_conj {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (V : Matrix b a ℂ)
    (hV : Matrix.conjTranspose V * V = (1 : CMatrix a))
    {rho sigma : CMatrix a} (hSupport : Matrix.Supports rho sigma) :
    Matrix.Supports (V * rho * Matrix.conjTranspose V)
      (V * sigma * Matrix.conjTranspose V) := by
  intro v hv
  have hv' : (Matrix.conjTranspose V *
      (V * sigma * Matrix.conjTranspose V)).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hv]
    simp
  have hmat : Matrix.conjTranspose V * (V * sigma * Matrix.conjTranspose V) =
      sigma * Matrix.conjTranspose V := by
    calc
      Matrix.conjTranspose V * (V * sigma * Matrix.conjTranspose V) =
          (Matrix.conjTranspose V * V) * sigma * Matrix.conjTranspose V := by
            simp only [Matrix.mul_assoc]
      _ = sigma * Matrix.conjTranspose V := by rw [hV]; simp
  rw [hmat, ← Matrix.mulVec_mulVec] at hv'
  have hrho := hSupport _ hv'
  calc
    (V * rho * Matrix.conjTranspose V).mulVec v =
        V.mulVec (rho.mulVec ((Matrix.conjTranspose V).mulVec v)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = 0 := by rw [hrho]; simp

private theorem relativeEntropy_flaggedQutritState_canonical_half (p : unitInterval) :
    (flaggedQutritState p).relativeEntropy (flaggedQutritState flaggedHalfParameter) =
      (flaggedBinaryState p).relativeEntropy (flaggedBinaryState flaggedHalfParameter) := by
  let hSigmaSmall : (flaggedBinaryState flaggedHalfParameter).matrix.PosDef :=
    flaggedBinaryState_half_posDef
  have hSupportSmall : Matrix.Supports (flaggedBinaryState p).matrix
      (flaggedBinaryState flaggedHalfParameter).matrix :=
    Matrix.Supports.of_right_posDef _ _ hSigmaSmall
  have hSupportImage : Matrix.Supports
      ((Channel.ofReferenceIsometry flaggedSupportIsometry).applyState
        (flaggedBinaryState p)).matrix (flaggedQutritState flaggedHalfParameter).matrix := by
    rw [← applyState_flaggedBinaryState flaggedHalfParameter]
    simp only [Channel.applyState, Channel.ofReferenceIsometry_map,
      MatrixMap.ofReferenceIsometry_apply]
    exact supports_isometry_conj flaggedSupportIsometry.matrix
      flaggedSupportIsometry.isometry hSupportSmall
  have hForward := State.relativeEntropy_dataProcessing_channel_ge
    (flaggedBinaryState p) (flaggedBinaryState flaggedHalfParameter)
    (Channel.ofReferenceIsometry flaggedSupportIsometry)
  rw [applyState_flaggedBinaryState, applyState_flaggedBinaryState] at hForward
  have hBackward := State.relativeEntropyPSDReferenceTraceLogE_isometryImage_ge_compression
    (flaggedBinaryState p) flaggedSupportIsometry
    (flaggedQutritState flaggedHalfParameter).pos hSupportImage
  rw [applyState_flaggedBinaryState] at hBackward
  have hCompress : Matrix.conjTranspose flaggedSupportIsometry.matrix *
      (flaggedQutritState flaggedHalfParameter).matrix * flaggedSupportIsometry.matrix =
      (flaggedBinaryState flaggedHalfParameter).matrix := by
    rw [← applyState_flaggedBinaryState flaggedHalfParameter]
    simp only [Channel.applyState, Channel.ofReferenceIsometry_map,
      MatrixMap.ofReferenceIsometry_apply]
    calc
      Matrix.conjTranspose flaggedSupportIsometry.matrix *
          (flaggedSupportIsometry.matrix * (flaggedBinaryState flaggedHalfParameter).matrix *
            Matrix.conjTranspose flaggedSupportIsometry.matrix) * flaggedSupportIsometry.matrix =
          (Matrix.conjTranspose flaggedSupportIsometry.matrix * flaggedSupportIsometry.matrix) *
            (flaggedBinaryState flaggedHalfParameter).matrix *
            (Matrix.conjTranspose flaggedSupportIsometry.matrix * flaggedSupportIsometry.matrix) := by
              simp only [Matrix.mul_assoc]
      _ = (flaggedBinaryState flaggedHalfParameter).matrix := by
        rw [flaggedSupportIsometry.isometry]
        simp
  simp only [hCompress] at hBackward
  exact le_antisymm hForward hBackward

/-- Exact relative entropy between the flagged qutrit state at any `p` and the
balanced flagged reference, including both deterministic endpoints. -/
theorem relativeEntropy_flaggedQutritState_half
    (p q : unitInterval) (hq : (q : ℝ) = 1 / 2) :
    (flaggedQutritState p).relativeEntropy (flaggedQutritState q) =
      ((1 - Decoupling.Probability.binaryEntropy2 (p : ℝ) : ℝ) : EReal) := by
  have hqp : q = flaggedHalfParameter := by
    apply Subtype.ext
    exact hq
  subst q
  rw [relativeEntropy_flaggedQutritState_canonical_half,
    relativeEntropy_flaggedBinaryState_half]

/-- Canonical-parameter form of `relativeEntropy_flaggedQutritState_half`. -/
theorem relativeEntropy_flaggedQutritState_flaggedHalfParameter (p : unitInterval) :
    (flaggedQutritState p).relativeEntropy (flaggedQutritState flaggedHalfParameter) =
      ((1 - Decoupling.Probability.binaryEntropy2 (p : ℝ) : ℝ) : EReal) :=
  relativeEntropy_flaggedQutritState_half p flaggedHalfParameter rfl

end

end Decoupling.LOCC
