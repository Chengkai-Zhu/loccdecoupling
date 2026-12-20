import Decoupling.Achievability.ConcentrationModuloPhase

/-!
# Polar-pair and spectral follow-ups for the concentration module

This file closes the interface gaps listed by the review panel of
`Decoupling/Achievability/ConcentrationModuloPhase.lean` (issue #12, Lemma
`sm:lem:packet`). It imports that module and changes nothing in it.

* `polar_phase_intermediate` is the intermediate polar estimate
  `p Δ(x)² ≤ 4 ‖A − zD‖₂²` (roadmap work item 3), and
  `polar_phase_bound_of_intermediate` re-derives the statement of
  `polar_phase_bound` from it.
* `polar_factor_posSemidef`, `polar_factor_mul` and `polar_factor_eq_psdSqrt`
  show that the second coordinate `Q = xᴴA` of a polar maximizer is the
  positive factor of a polar decomposition of `A`; the three
  `sphereControl_polarPair_*` theorems are the statements for the canonical
  control `sphereControl`.
* `isProbabilityMeasure_packetPairMeasure_sphereControl` and
  `isProbabilityMeasure_packetPairMeasure_of_control` show that the pushforward
  law of the polar pair is a probability measure, and `polarPair_mul_eq` /
  `polarPair_injective` record that the pair map is injective.
* `sqrt_smul_one_le_psdSqrt`, `smul_one_le_of_leastEigenvalue`,
  `sqrt_smul_one_le_psdSqrt_of_leastEigenvalue` and the Rayleigh-quotient
  theorems `leastEigenvalue_le_rayleighQuotient`,
  `rayleighQuotient_eq_leastEigenvalue_exists`,
  `leastEigenvalue_eq_sInf_rayleighQuotient` are the spectral admissibility
  results; `concentration_modulo_phase_leastEigenvalue` is the resulting
  concentration bound with the exponent `p_*`.

The three definitions are `leastEigenvalue` (the infimum of Mathlib's
`Matrix.IsHermitian.eigenvalues`), `rayleighQuotient` and
`stateLeastEigenvalue` (the least eigenvalue of a `QIT.State (Fin r)`).
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix Topology Classical Pointwise
open MeasureTheory Metric Set Filter

namespace Decoupling.Achievability

noncomputable section

/-! ### The intermediate polar estimate -/

section PolarEstimate

open scoped Matrix.Norms.Frobenius

/-- The intermediate polar estimate of roadmap work item 3: under the
hypotheses of `polar_phase_bound`, the pointwise bound
`p Δ(x)² ≤ 4 ‖A − zD‖₂²` at the minimizing phase `z`. -/
theorem polar_phase_intermediate {r : ℕ} (A D : Mat r) (hA : ‖A‖ = 1) (hDnorm : ‖D‖ = 1)
    (hD : D.IsHermitian) (X : Matrix.unitaryGroup (Fin r) ℂ) (p : ℝ) (hp : 0 < p)
    (hpD : ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r) ≤ D)
    (hmax : ∀ U, polarObjective A U ≤ polarObjective A X) :
    p * phaseDistance (X : Mat r) ^ 2 ≤ 4 * ‖A - minimizingPhase A D • D‖ ^ 2 := by
  let z := minimizingPhase A D
  let E : Mat r := (X : Mat r) - z • (1 : Mat r)
  let F : Mat r := A - z • D
  have hz : ‖z‖ = 1 := optimalPhase_norm _
  have hlow : (Real.sqrt p / 2) * ‖E‖ ^ 2 ≤ ((Eᴴ * F).trace).re :=
    polar_trace_lower_bound A D hD X z hz p hpD hmax
  have hcs : ((Eᴴ * F).trace).re ≤ ‖E‖ * ‖F‖ := trace_conjTranspose_mul_re_le E F
  have hlin : Real.sqrt p * ‖E‖ ≤ 2 * ‖F‖ := by
    by_cases hE : ‖E‖ = 0
    · rw [hE, mul_zero]
      positivity
    · have hEpos : 0 < ‖E‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hE)
      apply le_of_mul_le_mul_right _ hEpos
      calc
        (Real.sqrt p * ‖E‖) * ‖E‖ = 2 * ((Real.sqrt p / 2) * ‖E‖ ^ 2) := by ring
        _ ≤ 2 * (‖E‖ * ‖F‖) := by
          exact mul_le_mul_of_nonneg_left (hlow.trans hcs) (by positivity)
        _ = (2 * ‖F‖) * ‖E‖ := by ring
  have hsquare : (Real.sqrt p * ‖E‖) ^ 2 ≤ (2 * ‖F‖) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (by positivity)).mpr hlin
  have hdelta : phaseDistance (X : Mat r) ^ 2 ≤ ‖E‖ ^ 2 := by
    apply (sq_le_sq₀ (phaseDistance_nonneg _) (norm_nonneg _)).mpr
    exact phaseDistance_le_frobenius (X : Mat r) z hz
  have hbound : p * phaseDistance (X : Mat r) ^ 2 ≤ 4 * ‖F‖ ^ 2 := by
    calc
      p * phaseDistance (X : Mat r) ^ 2 = Real.sqrt p ^ 2 * phaseDistance (X : Mat r) ^ 2 := by
        rw [Real.sq_sqrt hp.le]
      _ ≤ Real.sqrt p ^ 2 * ‖E‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hdelta (sq_nonneg _)
      _ = (Real.sqrt p * ‖E‖) ^ 2 := by ring
      _ ≤ (2 * ‖F‖) ^ 2 := hsquare
      _ = 4 * ‖F‖ ^ 2 := by ring
  have hF : ‖F‖ ^ 2 = 2 * (1 - ‖(Aᴴ * D).trace‖) := minimizing_phase_deviation_sq A D hA hDnorm
  suffices h : p * phaseDistance (X : Mat r) ^ 2 ≤ 8 * (1 - ‖(Aᴴ * D).trace‖) by
    calc
      p * phaseDistance (X : Mat r) ^ 2 ≤ 8 * (1 - ‖(Aᴴ * D).trace‖) := h
      _ = 4 * ‖F‖ ^ 2 := by rw [hF]; ring
  rw [hF] at hbound
  linarith

private lemma two_mul_one_sub_norm_le {c : ℂ} (hc : ‖c‖ ≤ 1) :
    2 * (1 - ‖c‖) ≤ 2 * (1 - ‖c‖ ^ 2) := by
  have h0 : 0 ≤ ‖c‖ := norm_nonneg c
  nlinarith [mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.mpr hc)]

/-- The statement of `polar_phase_bound`, re-derived from
`polar_phase_intermediate` through `2 (1 − ‖Tr(AᴴD)‖) ≤ 2 (1 − ‖Tr(AᴴD)‖²)`. -/
theorem polar_phase_bound_of_intermediate {r : ℕ} (A D : Mat r) (hA : ‖A‖ = 1)
    (hDnorm : ‖D‖ = 1) (hD : D.IsHermitian) (X : Matrix.unitaryGroup (Fin r) ℂ) (p : ℝ)
    (hp : 0 < p) (hpD : ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r) ≤ D)
    (hmax : ∀ U, polarObjective A U ≤ polarObjective A X) :
    p * phaseDistance (X : Mat r) ^ 2 ≤ 8 * (1 - ‖(Aᴴ * D).trace‖ ^ 2) := by
  have h := polar_phase_intermediate A D hA hDnorm hD X p hp hpD hmax
  rw [minimizing_phase_deviation_sq A D hA hDnorm] at h
  have hsle : ‖(Aᴴ * D).trace‖ ≤ 1 := inner_norm_le_one A D hA hDnorm
  calc
    p * phaseDistance (X : Mat r) ^ 2 ≤ 4 * (2 * (1 - ‖(Aᴴ * D).trace‖)) := h
    _ = 8 * (1 - ‖(Aᴴ * D).trace‖) := by ring
    _ ≤ 8 * (1 - ‖(Aᴴ * D).trace‖ ^ 2) := by
      linarith [two_mul_one_sub_norm_le hsle]

end PolarEstimate

/-! ### The polar pair is a polar decomposition -/

section PolarDecomposition

/-! The matrix exponential is computed in the `L∞` operator norm, which is used
only to have a normed-algebra structure for the one-parameter unitary groups
below. No statement in this section mentions a matrix norm. -/

open scoped Matrix.Norms.Operator

private lemma exp_mul_exp_conjTranspose {r : ℕ} (S : Mat r) (hS : Sᴴ = -S) :
    NormedSpace.exp S * (NormedSpace.exp S)ᴴ = 1 := by
  have hstar : (NormedSpace.exp S)ᴴ = NormedSpace.exp (-S) := by
    calc (NormedSpace.exp S)ᴴ = star (NormedSpace.exp S) := rfl
      _ = NormedSpace.exp (star S) := NormedSpace.star_exp S
      _ = NormedSpace.exp (-S) := by rw [show star S = -S from hS]
  have hmul : NormedSpace.exp S * NormedSpace.exp (-S) = NormedSpace.exp (S + -S) :=
    (NormedSpace.exp_add_of_commute (Commute.refl S).neg_right).symm
  rw [hstar, hmul, add_neg_cancel, NormedSpace.exp_zero]

/-- The exponential of a skew-Hermitian matrix is unitary. -/
private lemma unitary_exp_of_skewHermitian {r : ℕ} (S : Mat r) (hS : Sᴴ = -S) :
    NormedSpace.exp S ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  exact exp_mul_exp_conjTranspose S hS

private lemma hasDerivAt_re_trace_exp_smul {r : ℕ} (T Q : Mat r) :
    HasDerivAt (fun s : ℝ => ((NormedSpace.exp (s • T)) * Q).trace.re)
      (((NormedSpace.exp ((0 : ℝ) • T) * T) * Q).trace.re) 0 := by
  let L : Mat r →ₗ[ℝ] ℝ :=
    { toFun := fun M => (M * Q).trace.re
      map_add' := fun M N => by rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      map_smul' := fun c M => by simp [Complex.mul_re] }
  let Lc : Mat r →L[ℝ] ℝ := LinearMap.toContinuousLinearMap L
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • T))
      (NormedSpace.exp ((0 : ℝ) • T) * T) 0 :=
    hasDerivAt_exp_smul_const T (0 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => Lc (NormedSpace.exp (s • T)))
      (Lc (NormedSpace.exp ((0 : ℝ) • T) * T)) 0 := by
    refine (((Lc.hasFDerivAt).comp (0 : ℝ) h1.hasFDerivAt).hasDerivAt).congr_deriv ?_
    have hstep : (ContinuousLinearMap.compSL ℝ (Mat r) ℝ (RingHom.id ℝ) (RingHom.id ℝ) Lc
        (ContinuousLinearMap.toSpanSingleton ℝ (NormedSpace.exp ((0 : ℝ) • T) * T))) 1 =
        Lc (NormedSpace.exp ((0 : ℝ) • T) * T) :=
      congrArg Lc ((ContinuousLinearMap.toSpanSingleton_apply ℝ _ 1).trans (one_smul ℝ _))
    exact hstep
  exact h2.congr_deriv rfl

/-- A polar maximizer `X` of `A` remains a maximizer after right multiplication
by any unitary. -/
private lemma trace_conjTranspose_mul_le_of_max {r : ℕ} (A : Mat r)
    (X : Matrix.unitaryGroup (Fin r) ℂ)
    (hmax : ∀ U, polarObjective A U ≤ polarObjective A X)
    (V : Matrix.unitaryGroup (Fin r) ℂ) :
    (((V : Mat r)ᴴ * ((X : Mat r)ᴴ * A)).trace).re ≤ (((X : Mat r)ᴴ * A).trace).re := by
  have h := hmax (X * V)
  simpa only [polarObjective, Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    using h

/-- If `Re Tr(VᴴQ) ≤ Re Tr(Q)` for every unitary `V`, then `Re Tr(SQ) = 0` for
every skew-Hermitian `S`: along the one-parameter unitary group generated by
`S`, the function `s ↦ Re Tr(exp(sS)Q)` has a maximum at `0`. -/
private lemma re_trace_skew_mul_eq_zero_of_trace_le {r : ℕ} (Q : Mat r)
    (hmaxQ : ∀ V : Matrix.unitaryGroup (Fin r) ℂ,
      ((V : Mat r)ᴴ * Q).trace.re ≤ (Q.trace).re)
    (S : Mat r) (hS : Sᴴ = -S) : ((S * Q).trace).re = 0 := by
  let f : ℝ → ℝ := fun s => ((NormedSpace.exp (s • (-S))) * Q).trace.re
  have hle : ∀ s : ℝ, f s ≤ f 0 := by
    intro s
    have hskew : (s • S)ᴴ = -(s • S) := by simp [Matrix.conjTranspose_smul, hS]
    let V : Matrix.unitaryGroup (Fin r) ℂ :=
      ⟨NormedSpace.exp (s • S), unitary_exp_of_skewHermitian _ hskew⟩
    have hexp : (V : Mat r)ᴴ = NormedSpace.exp (s • (-S)) := by
      calc (V : Mat r)ᴴ = star (NormedSpace.exp (s • S)) := rfl
        _ = NormedSpace.exp (star (s • S)) := NormedSpace.star_exp _
        _ = NormedSpace.exp (s • (-S)) := by
            congr 1
            rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, hS]
            simp
    have h1 : f s = ((V : Mat r)ᴴ * Q).trace.re := by rw [hexp]
    have h2 : f 0 = (Q.trace).re := by simp [f, NormedSpace.exp_zero]
    rw [h1, h2]
    exact hmaxQ V
  have hloc : IsLocalMax f 0 := Filter.Eventually.of_forall hle
  have hd := hasDerivAt_re_trace_exp_smul (-S) Q
  have hzero : (((NormedSpace.exp ((0 : ℝ) • (-S))) * (-S)) * Q).trace.re = 0 :=
    hd.deriv.symm.trans hloc.deriv_eq_zero
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hzero
  simpa only [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, neg_eq_zero] using hzero

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.ofReal_re]

private lemma eq_zero_of_re_trace_conjTranspose_mul_self_eq_zero {r : ℕ} {K : Mat r}
    (h : ((Kᴴ * K).trace).re = 0) : K = 0 := by
  have hsum : (∑ i : Fin r, ∑ j : Fin r, ‖K j i‖ ^ 2) = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, re_star_mul_self] using h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    at hsum
  ext i j
  have hj := hsum j (Finset.mem_univ j)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hj
  have hij := hj i (Finset.mem_univ i)
  simp only [sq_eq_zero_iff, norm_eq_zero] at hij
  simp [hij]

/-- If `Re Tr(VᴴQ) ≤ Re Tr(Q)` for every unitary `V`, then `Q` is Hermitian. -/
private lemma isHermitian_of_trace_le {r : ℕ} (Q : Mat r)
    (hmaxQ : ∀ V : Matrix.unitaryGroup (Fin r) ℂ,
      ((V : Mat r)ᴴ * Q).trace.re ≤ (Q.trace).re) :
    Q.IsHermitian := by
  let K : Mat r := (2⁻¹ : ℂ) • (Q - Qᴴ)
  let H : Mat r := (2⁻¹ : ℂ) • (Q + Qᴴ)
  have hstar2 : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by simp
  have hK : Kᴴ = -K := by
    ext a b
    simp only [K, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.neg_apply, smul_eq_mul, star_mul', star_sub, star_star, hstar2]
    ring
  have hH : Hᴴ = H := by
    ext a b
    simp only [H, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      star_mul', star_add, star_star, hstar2]
    ring
  have hQ : Q = H + K := by
    ext a b
    simp only [H, K, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h1 : ((K * Q).trace).re = 0 := re_trace_skew_mul_eq_zero_of_trace_le Q hmaxQ K hK
  have hKH : ((K * H).trace).re = 0 := by
    have hstar : star ((K * H).trace) = -((K * H).trace) := by
      calc star ((K * H).trace) = ((K * H)ᴴ).trace := (Matrix.trace_conjTranspose (K * H)).symm
        _ = (Hᴴ * Kᴴ).trace := by rw [Matrix.conjTranspose_mul]
        _ = (-(H * K)).trace := by rw [hH, hK, Matrix.mul_neg]
        _ = -((K * H).trace) := by rw [Matrix.trace_neg, Matrix.trace_mul_comm]
    have hre := congrArg Complex.re hstar
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
    linarith
  have hKK : ((K * K).trace).re = -((Kᴴ * K).trace).re := by
    have hKK' : K * K = -(Kᴴ * K) := by rw [hK, Matrix.neg_mul, neg_neg]
    rw [hKK', Matrix.trace_neg, Complex.neg_re]
  have hsplit : (K * Q).trace = (K * H).trace + (K * K).trace := by
    rw [hQ, Matrix.mul_add, Matrix.trace_add]
  have hre := congrArg Complex.re hsplit
  simp only [Complex.add_re] at hre
  have hsum : ((Kᴴ * K).trace).re = 0 := by linarith
  have hK0 : K = 0 := eq_zero_of_re_trace_conjTranspose_mul_self_eq_zero hsum
  have hsmul : (2⁻¹ : ℂ) • (Q - Qᴴ) = 0 := hK0
  have hdiff : Q - Qᴴ = 0 := (smul_eq_zero.mp hsmul).resolve_left (by norm_num)
  exact (sub_eq_zero.mp hdiff).symm

/-- The reflection `1 − 2 x xᴴ / (xᴴx)` in a nonzero vector is unitary, so the
hypothesis `Re Tr(VᴴQ) ≤ Re Tr(Q)` makes `Re ⟨x, Qx⟩` nonnegative. -/
private lemma re_dotProduct_mulVec_nonneg_of_trace_le {r : ℕ} (Q : Mat r)
    (hmaxQ : ∀ V : Matrix.unitaryGroup (Fin r) ℂ,
      ((V : Mat r)ᴴ * Q).trace.re ≤ (Q.trace).re)
    (x : Fin r → ℂ) (hx : x ≠ 0) :
    0 ≤ (star x ⬝ᵥ (Q *ᵥ x)).re := by
  have hs_re : (star x ⬝ᵥ x).re = ∑ k, ‖x k‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, re_star_mul_self]
  have hs_im : (star x ⬝ᵥ x).im = 0 := by
    simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    apply Finset.sum_eq_zero
    intro k _
    ring
  have hs_pos : 0 < (star x ⬝ᵥ x).re := by
    rw [hs_re]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun k _ => sq_nonneg _)
      ⟨k, Finset.mem_univ k, sq_pos_of_pos (norm_pos_iff.mpr hk)⟩
  have hs_eq : star x ⬝ᵥ x = ((star x ⬝ᵥ x).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hs_im]
  let s : ℝ := (star x ⬝ᵥ x).re
  let c : ℝ := 2 / s
  have hcpos : 0 < c := div_pos (by norm_num) hs_pos
  let P : Mat r := Matrix.of fun a b => x a * star (x b)
  have hPherm : Pᴴ = P := by
    ext a b
    simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_star, mul_comm]
  have hPP : P * P = (s : ℂ) • P := by
    ext a b
    simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      ∑ k, x a * star (x k) * (x k * star (x b))
          = x a * star (x b) * ∑ k, star (x k) * x k := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            ring
      _ = x a * star (x b) * (star x ⬝ᵥ x) := rfl
      _ = x a * star (x b) * (s : ℂ) := by rw [hs_eq]
      _ = (s : ℂ) * (x a * star (x b)) := by ring
  have hRherm : (1 - (c : ℂ) • P)ᴴ = 1 - (c : ℂ) • P := by
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hPherm]
  let R : Mat r := 1 - (c : ℂ) • P
  have hR : R * Rᴴ = 1 := by
    have hc : (c : ℂ) * (c : ℂ) * (s : ℂ) = (c : ℂ) + (c : ℂ) := by
      have hreal : c * c * s = c + c := by
        have hs0 : s ≠ 0 := hs_pos.ne'
        have hcs : c * s = 2 := div_mul_cancel₀ 2 hs0
        calc
          c * c * s = c * (c * s) := by ring
          _ = c * 2 := by rw [hcs]
          _ = c + c := by ring
      exact_mod_cast hreal
    have hmul : ((c : ℂ) • P) * ((c : ℂ) • P) = ((c : ℂ) + (c : ℂ)) • P := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPP, smul_smul, hc]
    rw [show Rᴴ = R from hRherm]
    change (1 - (c : ℂ) • P) * (1 - (c : ℂ) • P) = 1
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hmul, add_smul]
    abel
  let V : Matrix.unitaryGroup (Fin r) ℂ := ⟨R, by rw [Matrix.mem_unitaryGroup_iff]; exact hR⟩
  have hbound : ((V : Mat r)ᴴ * Q).trace.re ≤ (Q.trace).re := hmaxQ V
  have htr : (R * Q).trace = Q.trace - (c : ℂ) * (P * Q).trace := by
    simp only [R, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
  have htrPQ : (P * Q).trace = star x ⬝ᵥ (Q *ᵥ x) := by
    simp only [P, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    calc
      ∑ a, x a * star (x b) * Q b a = ∑ a, star (x b) * (Q b a * x a) :=
        Finset.sum_congr rfl fun a _ => by ring
      _ = star (x b) * ∑ a, Q b a * x a :=
        (Finset.mul_sum Finset.univ (fun a => Q b a * x a) (star (x b))).symm
  have hV : (V : Mat r)ᴴ = R := hRherm
  rw [hV, htr, htrPQ] at hbound
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hbound
  have hcu : 0 ≤ c * (star x ⬝ᵥ (Q *ᵥ x)).re := by linarith
  exact nonneg_of_mul_nonneg_right hcu hcpos

/-- If `Re Tr(VᴴQ) ≤ Re Tr(Q)` for every unitary `V`, then `Q` is positive
semidefinite. -/
private lemma posSemidef_of_trace_le {r : ℕ} (Q : Mat r)
    (hmaxQ : ∀ V : Matrix.unitaryGroup (Fin r) ℂ,
      ((V : Mat r)ᴴ * Q).trace.re ≤ (Q.trace).re) :
    Q.PosSemidef := by
  have hQ : Q.IsHermitian := isHermitian_of_trace_le Q hmaxQ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hQ fun x => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · by_cases hx : x = 0
    · subst hx
      simp
    · exact re_dotProduct_mulVec_nonneg_of_trace_le Q hmaxQ x hx
  · have hstar : star (star x ⬝ᵥ (Q *ᵥ x)) = star x ⬝ᵥ (Q *ᵥ x) := by
      calc star (star x ⬝ᵥ (Q *ᵥ x))
          = star (Q *ᵥ x) ⬝ᵥ star (star x) :=
            (Matrix.star_dotProduct_star (Q *ᵥ x) (star x)).symm
        _ = (star x ᵥ* Q) ⬝ᵥ x := by rw [star_star, Matrix.star_mulVec, hQ.eq]
        _ = star x ⬝ᵥ (Q *ᵥ x) := (Matrix.dotProduct_mulVec (star x) Q x).symm
    rw [Complex.star_def] at hstar
    exact (Complex.conj_eq_iff_im.mp hstar).symm

/-- For every polar maximizer `X` of `A`, the matrix `Q = XᴴA` is positive
semidefinite. -/
theorem polar_factor_posSemidef {r : ℕ} (A : Mat r) (X : Matrix.unitaryGroup (Fin r) ℂ)
    (hmax : ∀ U, polarObjective A U ≤ polarObjective A X) :
    ((X : Mat r)ᴴ * A).PosSemidef :=
  posSemidef_of_trace_le _ (trace_conjTranspose_mul_le_of_max A X hmax)

/-- `A = X (XᴴA)` for every unitary `X`. -/
theorem polar_factor_mul {r : ℕ} (A : Mat r) (X : Matrix.unitaryGroup (Fin r) ℂ) :
    (X : Mat r) * ((X : Mat r)ᴴ * A) = A := by
  have hX : (X : Mat r) * (X : Mat r)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self X
  rw [← Matrix.mul_assoc, hX, Matrix.one_mul]

/-- For every polar maximizer `X` of `A`, the matrix `XᴴA` is the positive
semidefinite square root of `AᴴA`. -/
theorem polar_factor_eq_psdSqrt {r : ℕ} (A : Mat r) (X : Matrix.unitaryGroup (Fin r) ℂ)
    (hmax : ∀ U, polarObjective A U ≤ polarObjective A X) :
    (X : Mat r)ᴴ * A = QIT.psdSqrt (Aᴴ * A) := by
  let Q : Mat r := (X : Mat r)ᴴ * A
  have hQ : Q.PosSemidef := polar_factor_posSemidef A X hmax
  have hX : (X : Mat r) * (X : Mat r)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self X
  have hQQ : Q * Q = Aᴴ * A := by
    calc
      Q * Q = Qᴴ * Q := by rw [hQ.isHermitian.eq]
      _ = Aᴴ * ((X : Mat r) * (X : Mat r)ᴴ) * A := by
        simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [hX, Matrix.mul_one]
  exact (CFC.sqrt_unique hQQ hQ.nonneg).symm

/-- The second coordinate of the canonical polar pair is positive semidefinite. -/
theorem sphereControl_polarPair_posSemidef {r : ℕ} (A : MatSphere r) :
    ((sphereControl A : Mat r)ᴴ * A.1).PosSemidef :=
  polar_factor_posSemidef A.1 (sphereControl A) (fun U => sphereControl_maximizes A U)

/-- The canonical polar pair satisfies `A = x Q`. -/
theorem sphereControl_polarPair_mul {r : ℕ} (A : MatSphere r) :
    (sphereControl A : Mat r) * ((sphereControl A : Mat r)ᴴ * A.1) = A.1 :=
  polar_factor_mul A.1 (sphereControl A)

/-- The second coordinate of the canonical polar pair is `psdSqrt (AᴴA)`. -/
theorem sphereControl_polarPair_eq_psdSqrt {r : ℕ} (A : MatSphere r) :
    (sphereControl A : Mat r)ᴴ * A.1 = QIT.psdSqrt (A.1ᴴ * A.1) :=
  polar_factor_eq_psdSqrt A.1 (sphereControl A) (fun U => sphereControl_maximizes A U)

end PolarDecomposition


/-! ### The pushforward law is a probability measure -/

section Pushforward

/-- The pushforward law of the canonical polar pair is a probability measure. -/
theorem isProbabilityMeasure_packetPairMeasure_sphereControl {r : ℕ} (n : ℕ) (hr : 0 < r)
    (D : Mat r) (hD : D.IsHermitian) (htr : (D * D).trace = 1) :
    IsProbabilityMeasure (packetPairMeasure n D sphereControl) := by
  have h : IsProbabilityMeasure (packetMeasure n D) :=
    isProbabilityMeasure_packetMeasure n hr D hD htr
  rw [packetPairMeasure]
  infer_instance

/-- The pushforward law of the polar pair of an arbitrary almost-everywhere
measurable control is a probability measure. -/
theorem isProbabilityMeasure_packetPairMeasure_of_control {r : ℕ} (n : ℕ) (hr : 0 < r)
    (D : Mat r) (hD : D.IsHermitian) (htr : (D * D).trace = 1)
    (control : MatSphere r → Matrix.unitaryGroup (Fin r) ℂ)
    (hmeas : AEMeasurable (fun A => (control A : Mat r)) (sphereMeasure r)) :
    IsProbabilityMeasure (packetPairMeasure n D control) := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Mat r) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin r → Fin r → ℂ))
  let _ : SecondCountableTopology (Mat r) :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin r → ℂ))
  have hX : AEMeasurable (fun A : MatSphere r => (control A : Mat r)) (packetMeasure n D) :=
    hmeas.mono_ac (withDensity_absolutelyContinuous _ _)
  have hA : AEMeasurable (fun A : MatSphere r => A.1) (packetMeasure n D) :=
    measurable_subtype_coe.aemeasurable
  have hXadj : AEMeasurable (fun A : MatSphere r => (control A : Mat r)ᴴ) (packetMeasure n D) := by
    have h := continuous_id.matrix_conjTranspose.measurable.comp_aemeasurable hX
    simpa [Function.comp_def] using h
  have hQ : AEMeasurable (fun A : MatSphere r => (control A : Mat r)ᴴ * A.1) (packetMeasure n D) := by
    have h := hXadj.aestronglyMeasurable.mul hA.aestronglyMeasurable
    exact h.aemeasurable
  have hmap : AEMeasurable (polarPair control) (packetMeasure n D) := hX.prodMk hQ
  exact (Measure.isProbabilityMeasure_map_iff hmap).mpr
    (isProbabilityMeasure_packetMeasure n hr D hD htr)

/-- Multiplying the two coordinates of the polar pair recovers the sphere point:
`xQ ↦ xQ.1 * xQ.2` is a left inverse of `polarPair control` on its image. -/
theorem polarPair_mul_eq {r : ℕ} (control : MatSphere r → Matrix.unitaryGroup (Fin r) ℂ)
    (A : MatSphere r) :
    (polarPair control A).1 * (polarPair control A).2 = A.1 := by
  simp only [polarPair]
  exact polar_factor_mul A.1 (control A)

/-- The polar pair map is injective. -/
theorem polarPair_injective {r : ℕ}
    (control : MatSphere r → Matrix.unitaryGroup (Fin r) ℂ) :
    Function.Injective (polarPair control) := by
  intro A B h
  have h' := congrArg (fun xQ : Mat r × Mat r => xQ.1 * xQ.2) h
  simp only [polarPair_mul_eq] at h'
  exact Subtype.ext h'

end Pushforward

/-! ### Spectral admissibility -/

section Spectral

/-- The least eigenvalue of a Hermitian matrix on `Fin r`: the infimum of the
eigenvalues supplied by Mathlib's spectral theorem. -/
def leastEigenvalue {r : ℕ} {M : Mat r} (hM : M.IsHermitian) (hr : 0 < r) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ hM.eigenvalues

theorem leastEigenvalue_le_eigenvalue {r : ℕ} {M : Mat r} (hM : M.IsHermitian) (hr : 0 < r)
    (i : Fin r) : leastEigenvalue hM hr ≤ hM.eigenvalues i :=
  Finset.inf'_le hM.eigenvalues (Finset.mem_univ i)

theorem exists_eigenvalue_eq_leastEigenvalue {r : ℕ} {M : Mat r} (hM : M.IsHermitian) (hr : 0 < r) :
    ∃ i : Fin r, hM.eigenvalues i = leastEigenvalue hM hr := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ hM.eigenvalues
  exact ⟨i, hi.symm⟩

/-- The Rayleigh quotient of a matrix at a vector. -/
def rayleighQuotient {r : ℕ} (M : Mat r) (x : Fin r → ℂ) : ℝ :=
  (star x ⬝ᵥ (M *ᵥ x)).re / (star x ⬝ᵥ x).re

private lemma posSemidef_star_left_conjugate_iff {r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ)
    (X : Mat r) :
    (star (U : Mat r) * X * (U : Mat r)).PosSemidef ↔ X.PosSemidef :=
  Matrix.IsUnit.posSemidef_star_left_conjugate_iff (Unitary.isUnit_coe : IsUnit (U : Mat r))

private lemma posSemidef_star_right_conjugate_iff {r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ)
    (X : Mat r) :
    ((U : Mat r) * X * star (U : Mat r)).PosSemidef ↔ X.PosSemidef :=
  Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe : IsUnit (U : Mat r))

/-- If `p • 1 ≤ M` for a positive semidefinite `M`, then `√p • 1 ≤ psdSqrt M`. -/
theorem sqrt_smul_one_le_psdSqrt {r : ℕ} {M : Mat r} {p : ℝ} (hp : 0 < p) (hM : M.PosSemidef)
    (hpM : (p : ℂ) • (1 : Mat r) ≤ M) :
    ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r) ≤ QIT.psdSqrt M := by
  let U := hM.isHermitian.eigenvectorUnitary
  let μ : Fin r → ℝ := hM.isHermitian.eigenvalues
  have hspec : M = (U : Mat r) * Matrix.diagonal (fun i => (μ i : ℂ)) * star (U : Mat r) := by
    simpa [U, μ, Function.comp_def, Unitary.conjStarAlgAut_apply, Unitary.coe_star] using
      hM.isHermitian.spectral_theorem
  have hU : star (U : Mat r) * (U : Mat r) = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hUU : (U : Mat r) * star (U : Mat r) = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hμ : ∀ i, p ≤ μ i := by
    intro i
    have hsub : (M - (p : ℂ) • (1 : Mat r)).PosSemidef := Matrix.le_iff.mp hpM
    have hconj : (star (U : Mat r) * (M - (p : ℂ) • 1) * (U : Mat r)).PosSemidef :=
      (posSemidef_star_left_conjugate_iff U (M - (p : ℂ) • 1)).mpr hsub
    have hmat : star (U : Mat r) * (M - (p : ℂ) • 1) * (U : Mat r) =
        Matrix.diagonal (fun i => (μ i : ℂ)) - (p : ℂ) • 1 := by
      rw [hspec]
      calc star (U : Mat r) * ((U : Mat r) * Matrix.diagonal (fun i => (μ i : ℂ)) *
              star (U : Mat r) - (p : ℂ) • 1) * (U : Mat r)
          = (star (U : Mat r) * (U : Mat r)) * Matrix.diagonal (fun i => (μ i : ℂ)) *
              (star (U : Mat r) * (U : Mat r)) -
              (p : ℂ) • (star (U : Mat r) * (U : Mat r)) := by noncomm_ring
        _ = Matrix.diagonal (fun i => (μ i : ℂ)) - (p : ℂ) • 1 := by rw [hU]; simp
    have hnn : 0 ≤ (Matrix.diagonal (fun i => (μ i : ℂ)) - (p : ℂ) • (1 : Mat r)) i i := by
      rw [← hmat]
      exact hconj.diag_nonneg
    have hentry : (Matrix.diagonal (fun i => (μ i : ℂ)) - (p : ℂ) • (1 : Mat r)) i i =
        (μ i : ℂ) - (p : ℂ) := by simp [Matrix.diagonal]
    have hcast : ((μ i - p : ℝ) : ℂ) = (μ i : ℂ) - (p : ℂ) := by push_cast; rfl
    have hnn' : 0 ≤ ((μ i - p : ℝ) : ℂ) := by
      rw [hentry] at hnn
      exact hcast.symm ▸ hnn
    have hnn'' : 0 ≤ μ i - p := by exact_mod_cast hnn'
    linarith
  let T : Mat r :=
    (U : Mat r) * Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) * star (U : Mat r)
  have hTpos : T.PosSemidef := by
    refine (posSemidef_star_right_conjugate_iff U _).mpr ?_
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast Real.sqrt_nonneg (μ i)
  have hTT : T * T = M := by
    rw [hspec]
    calc
      T * T = (U : Mat r) * (Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) *
            (star (U : Mat r) * (U : Mat r)) *
            Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ))) * star (U : Mat r) := by
          dsimp only [T]
          noncomm_ring
      _ = (U : Mat r) * (Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ))) * star (U : Mat r) := by
          rw [hU, Matrix.mul_one]
      _ = (U : Mat r) * Matrix.diagonal (fun i => (μ i : ℂ)) * star (U : Mat r) := by
          rw [Matrix.diagonal_mul_diagonal]
          have hd : Matrix.diagonal (fun i : Fin r =>
              ((Real.sqrt (μ i) : ℝ) : ℂ) * ((Real.sqrt (μ i) : ℝ) : ℂ)) =
              Matrix.diagonal (fun i : Fin r => (μ i : ℂ)) := by
            congr 1
            ext i
            exact_mod_cast Real.mul_self_sqrt (le_of_lt (lt_of_lt_of_le hp (hμ i)))
          rw [hd]
  have hsqrt : QIT.psdSqrt M = T := CFC.sqrt_unique hTT hTpos.nonneg
  rw [hsqrt, Matrix.le_iff]
  have hsub : T - ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r) =
      (U : Mat r) * (Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) -
        ((Real.sqrt p : ℝ) : ℂ) • 1) * star (U : Mat r) := by
    calc
      T - ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r)
          = (U : Mat r) * Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) * star (U : Mat r) -
              ((Real.sqrt p : ℝ) : ℂ) • ((U : Mat r) * star (U : Mat r)) := by rw [hUU]
      _ = (U : Mat r) * (Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) -
            ((Real.sqrt p : ℝ) : ℂ) • 1) * star (U : Mat r) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one]
  rw [hsub]
  refine (posSemidef_star_right_conjugate_iff U _).mpr ?_
  have hdiag : Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) -
      ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r) =
      Matrix.diagonal (fun i => ((Real.sqrt (μ i) - Real.sqrt p : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro i
  have h1 : Real.sqrt p ≤ Real.sqrt (μ i) := Real.sqrt_le_sqrt (hμ i)
  have h2 : 0 ≤ Real.sqrt (μ i) - Real.sqrt p := sub_nonneg.mpr h1
  exact_mod_cast h2

/-- `p_* • 1 ≤ M` for the least eigenvalue `p_*` of a Hermitian matrix `M`. -/
theorem smul_one_le_of_leastEigenvalue {r : ℕ} {M : Mat r} (hM : M.IsHermitian) (hr : 0 < r) :
    (leastEigenvalue hM hr : ℂ) • (1 : Mat r) ≤ M := by
  let U := hM.eigenvectorUnitary
  let μ : Fin r → ℝ := hM.eigenvalues
  let p : ℝ := leastEigenvalue hM hr
  have hspec : M = (U : Mat r) * Matrix.diagonal (fun i => (μ i : ℂ)) * (U : Mat r)ᴴ := by
    simpa [U, μ, Function.comp_def, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      using hM.spectral_theorem
  have hU : (U : Mat r)ᴴ * (U : Mat r) = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  rw [Matrix.le_iff]
  have hconj : ((U : Mat r)ᴴ * (M - (p : ℂ) • 1) * (U : Mat r)).PosSemidef := by
    have hmat : (U : Mat r)ᴴ * (M - (p : ℂ) • 1) * (U : Mat r) =
        Matrix.diagonal (fun i => (μ i : ℂ) - (p : ℂ)) := by
      rw [hspec]
      calc (U : Mat r)ᴴ * ((U : Mat r) * Matrix.diagonal (fun i => (μ i : ℂ)) * (U : Mat r)ᴴ -
              (p : ℂ) • 1) * (U : Mat r)
          = ((U : Mat r)ᴴ * (U : Mat r)) * Matrix.diagonal (fun i => (μ i : ℂ)) *
              ((U : Mat r)ᴴ * (U : Mat r)) - (p : ℂ) • ((U : Mat r)ᴴ * (U : Mat r)) := by
            noncomm_ring
        _ = Matrix.diagonal (fun i => (μ i : ℂ)) - (p : ℂ) • 1 := by rw [hU]; simp
        _ = Matrix.diagonal (fun i => (μ i : ℂ) - (p : ℂ)) := by
            ext i j
            by_cases hij : i = j
            · subst hij
              simp [Matrix.diagonal]
            · simp [Matrix.diagonal, hij]
    rw [hmat, Matrix.posSemidef_diagonal_iff]
    intro i
    have hle : p ≤ μ i := leastEigenvalue_le_eigenvalue hM hr i
    have hsub : 0 ≤ μ i - p := sub_nonneg.mpr hle
    exact_mod_cast hsub
  exact (posSemidef_star_left_conjugate_iff U (M - (p : ℂ) • 1)).mp hconj

private lemma posSemidef_of_smul_one_le {r : ℕ} {M : Mat r} {p : ℝ} (hp : 0 ≤ p)
    (hpM : (p : ℂ) • (1 : Mat r) ≤ M) : M.PosSemidef := by
  have h1 : ((p : ℂ) • (1 : Mat r)).PosSemidef :=
    Matrix.PosSemidef.smul Matrix.PosSemidef.one (by exact_mod_cast hp)
  have h2 : (M - (p : ℂ) • (1 : Mat r)).PosSemidef := Matrix.le_iff.mp hpM
  have hsum : M = (M - (p : ℂ) • (1 : Mat r)) + (p : ℂ) • (1 : Mat r) := by abel
  rw [hsum]
  exact h2.add h1

/-- If the least eigenvalue `p_*` of a Hermitian matrix is positive, then
`√p_* • 1 ≤ psdSqrt M`. -/
theorem sqrt_smul_one_le_psdSqrt_of_leastEigenvalue {r : ℕ} {M : Mat r} (hM : M.IsHermitian)
    (hr : 0 < r) (hp : 0 < leastEigenvalue hM hr) :
    ((Real.sqrt (leastEigenvalue hM hr) : ℝ) : ℂ) • (1 : Mat r) ≤ QIT.psdSqrt M :=
  sqrt_smul_one_le_psdSqrt hp
    (posSemidef_of_smul_one_le hp.le (smul_one_le_of_leastEigenvalue hM hr))
    (smul_one_le_of_leastEigenvalue hM hr)

/-- The least eigenvalue does not exceed the Rayleigh quotient at any nonzero
vector. -/
theorem leastEigenvalue_le_rayleighQuotient {r : ℕ} {M : Mat r} (hM : M.IsHermitian) (hr : 0 < r)
    {x : Fin r → ℂ} (hx : x ≠ 0) :
    leastEigenvalue hM hr ≤ rayleighQuotient M x := by
  let U := hM.eigenvectorUnitary
  let μ : Fin r → ℝ := hM.eigenvalues
  let y : Fin r → ℂ := (U : Mat r)ᴴ *ᵥ x
  have hspec : M = (U : Mat r) * Matrix.diagonal (fun i => (μ i : ℂ)) * (U : Mat r)ᴴ := by
    simpa [U, μ, Function.comp_def, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      using hM.spectral_theorem
  have hUU : (U : Mat r) * (U : Mat r)ᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hxy : x = (U : Mat r) *ᵥ y := by
    simp only [y, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have hy : y ≠ 0 := by
    intro hy0
    apply hx
    rw [hxy, hy0, Matrix.mulVec_zero]
  have hstar : star x ᵥ* (U : Mat r) = star y := by
    have h := Matrix.star_mulVec ((U : Mat r)ᴴ) x
    rw [Matrix.conjTranspose_conjTranspose] at h
    exact h.symm
  have hnum : star x ⬝ᵥ (M *ᵥ x) = star y ⬝ᵥ (Matrix.diagonal (fun i => (μ i : ℂ)) *ᵥ y) := by
    have hMx : M *ᵥ x = (U : Mat r) *ᵥ (Matrix.diagonal (fun i => (μ i : ℂ)) *ᵥ y) := by
      rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hMx, Matrix.dotProduct_mulVec, hstar]
  have hden : star x ⬝ᵥ x = star y ⬝ᵥ y := by
    conv_lhs => rhs; rw [hxy]
    rw [Matrix.dotProduct_mulVec, hstar]
  have hnum_re : (star x ⬝ᵥ (M *ᵥ x)).re = ∑ i, μ i * ‖y i‖ ^ 2 := by
    rw [hnum]
    simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.star_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hmul : star (y i) * ((μ i : ℂ) * y i) = (μ i : ℂ) * (star (y i) * y i) := by ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_star_mul_self]
  have hden_re : (star x ⬝ᵥ x).re = ∑ i, ‖y i‖ ^ 2 := by
    rw [hden]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, re_star_mul_self]
  have hpos : 0 < (star x ⬝ᵥ x).re := by
    rw [hden_re]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Finset.sum_pos' (fun i _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  have hle : leastEigenvalue hM hr * ∑ i, ‖y i‖ ^ 2 ≤ ∑ i, μ i * ‖y i‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (leastEigenvalue_le_eigenvalue hM hr i) (sq_nonneg _)
  have hpos' : 0 < ∑ i, ‖y i‖ ^ 2 := by
    rw [← hden_re]
    exact hpos
  rw [rayleighQuotient, hnum_re, hden_re, le_div_iff₀ hpos']
  exact hle

/-- The Rayleigh quotient attains the least eigenvalue at an eigenvector. -/
theorem rayleighQuotient_eq_leastEigenvalue_exists {r : ℕ} {M : Mat r} (hM : M.IsHermitian)
    (hr : 0 < r) :
    ∃ x : Fin r → ℂ, x ≠ 0 ∧ rayleighQuotient M x = leastEigenvalue hM hr := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_leastEigenvalue hM hr
  let v : Fin r → ℂ := (hM.eigenvectorBasis i).ofLp
  refine ⟨v, ?_, ?_⟩
  · intro hv
    apply hM.eigenvectorBasis.orthonormal.ne_zero i
    ext k
    exact congrFun hv k
  · have hnorm : ‖hM.eigenvectorBasis i‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
    have hsq : ∑ k, ‖v k‖ ^ 2 = 1 := by
      have h1 : ‖hM.eigenvectorBasis i‖ ^ 2 = ∑ k, ‖(hM.eigenvectorBasis i) k‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq _
      rw [hnorm, one_pow] at h1
      exact h1.symm
    have hunit : (star v ⬝ᵥ v).re = 1 := by
      simpa only [dotProduct, Pi.star_apply, Complex.re_sum, re_star_mul_self] using hsq
    have heig : hM.eigenvalues i = (star v ⬝ᵥ (M *ᵥ v)).re := hM.eigenvalues_eq i
    rw [rayleighQuotient, hunit, div_one, ← heig, hi]

/-- The least eigenvalue is the infimum of the Rayleigh quotient. -/
theorem leastEigenvalue_eq_sInf_rayleighQuotient {r : ℕ} {M : Mat r} (hM : M.IsHermitian)
    (hr : 0 < r) :
    leastEigenvalue hM hr = sInf (rayleighQuotient M '' {x : Fin r → ℂ | x ≠ 0}) := by
  symm
  apply IsLeast.csInf_eq
  obtain ⟨v, hv, heq⟩ := rayleighQuotient_eq_leastEigenvalue_exists hM hr
  refine ⟨⟨v, hv, heq⟩, ?_⟩
  rintro q ⟨x, hx, rfl⟩
  exact leastEigenvalue_le_rayleighQuotient hM hr hx

/-- The least eigenvalue `p_*` of a state on the finite register `Fin r`. -/
def stateLeastEigenvalue {r : ℕ} (ρ : QIT.State (Fin r)) (hr : 0 < r) : ℝ :=
  leastEigenvalue (M := ρ.matrix) ρ.pos.isHermitian hr

/-- For a state `ρ` on the finite register `Fin r`, `p_* • 1 ≤ ρ.matrix`. -/
theorem smul_one_le_state_matrix {r : ℕ} (ρ : QIT.State (Fin r)) (hr : 0 < r) :
    (stateLeastEigenvalue ρ hr : ℂ) • (1 : Mat r) ≤ ρ.matrix :=
  smul_one_le_of_leastEigenvalue (M := ρ.matrix) ρ.pos.isHermitian hr

/-- For a state `ρ` with positive least eigenvalue, `√p_* • 1 ≤ psdSqrt ρ.matrix`. -/
theorem sqrt_smul_one_le_psdSqrt_state_matrix {r : ℕ} (ρ : QIT.State (Fin r)) (hr : 0 < r)
    (hp : 0 < stateLeastEigenvalue ρ hr) :
    ((Real.sqrt (stateLeastEigenvalue ρ hr) : ℝ) : ℂ) • (1 : Mat r) ≤
      QIT.psdSqrt ρ.matrix :=
  sqrt_smul_one_le_psdSqrt_of_leastEigenvalue (M := ρ.matrix) ρ.pos.isHermitian hr hp

/-- The concentration bound of Lemma `sm:lem:packet` for the canonical control
with the exponent `p_*`, for `D = psdSqrt ρ.matrix` of a full-rank state `ρ`. -/
theorem concentration_modulo_phase_leastEigenvalue {r : ℕ} (n : ℕ) (hr : 0 < r) (hn : 1 ≤ n)
    (ρ : QIT.State (Fin r))
    (hp : 0 < stateLeastEigenvalue ρ hr) :
    (∫ A : MatSphere r,
      Real.exp ((n : ℝ) * stateLeastEigenvalue ρ hr *
        phaseDistance (sphereControl A : Mat r) ^ 2 / 16)
      ∂packetMeasure n (QIT.psdSqrt ρ.matrix)) ≤ (2 : ℝ) ^ (r * r - 1) := by
  have hD : (QIT.psdSqrt ρ.matrix).PosSemidef := QIT.psdSqrt_pos ρ.matrix
  have htr : (QIT.psdSqrt ρ.matrix * QIT.psdSqrt ρ.matrix).trace = 1 := by
    rw [QIT.psdSqrt_mul_self_of_posSemidef ρ.pos, ρ.trace_eq_one]
  exact concentration_modulo_phase_sphereControl n hr hn (QIT.psdSqrt ρ.matrix) hD htr
    (stateLeastEigenvalue ρ hr) hp (sqrt_smul_one_le_psdSqrt_state_matrix ρ hr hp)

end Spectral

end

end Decoupling.Achievability
