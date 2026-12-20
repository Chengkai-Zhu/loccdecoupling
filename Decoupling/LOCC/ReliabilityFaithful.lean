import Decoupling.LOCC.ReliabilityEntropy

/-! # Equality in relative entropy

The slack in the scalar logarithm tangent bound is nonnegative on every pair of
overlapping eigenvectors. If the total slack vanishes, the basis change intertwines
the two diagonal eigenvalue matrices, even for degenerate and singular states.
-/

open scoped BigOperators ComplexOrder MatrixOrder
open QIT Matrix Decoupling.Information

namespace Decoupling.LOCC

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem column_mass (M : CMatrix X) (h : star M * M = 1) (j : X) :
    ∑ i, Complex.normSq (M i j) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one, ← Matrix.one_apply_eq (α := ℂ) j, ← h,
    Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact Complex.normSq_eq_conj_mul_self

private noncomputable def tangentGap (p q : ℝ) : ℝ :=
  p * negLog2 q - p * negLog2 p - (p - q) / Real.log 2

private theorem tangent_strict {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hne : p ≠ q) :
    0 < tangentGap p q := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases hp.eq_or_lt with rfl | hp
  · simpa [tangentGap, neg_div] using div_pos hq h2
  have hl := Real.log_lt_sub_one_of_pos (div_pos hq hp)
    (fun h ↦ hne ((div_eq_one_iff_eq hp.ne').mp h).symm)
  rw [Real.log_div hq.ne' hp.ne'] at hl
  have hm := mul_lt_mul_of_pos_left hl hp
  rw [mul_sub p (q / p), mul_div_cancel₀ q hp.ne'] at hm
  unfold tangentGap negLog2 log2
  field_simp
  linarith

theorem reliabilityRelativeEntropy_faithful (ξ ρ : State X) (h : ξ.relativeEntropy ρ = 0) :
    ξ = ρ := by
  have hs : Supports ξ.matrix ρ.matrix := by
    by_contra hn
    rw [State.relativeEntropy_eq_top_of_not_supports ξ ρ hn] at h
    exact EReal.top_ne_zero h
  rw [State.relativeEntropy_eq_coe_of_supports ξ ρ hs,
    relativeEntropyPSDReferenceTraceLogFinite_eq_spectral, EReal.coe_eq_zero] at h
  let U : CMatrix X := stateEigenUnitary ξ
  let V : CMatrix X := stateEigenUnitary ρ
  let M : CMatrix X := star U * V
  let w := fun i j ↦ Complex.normSq (M i j)
  let p := stateEigenvalues ξ
  let q := stateEigenvalues ρ
  have hU : U * star U = 1 := stateEigenUnitary_mul_star ξ
  have hV : V * star V = 1 := stateEigenUnitary_mul_star ρ
  have hcol (j : X) : ∑ i, w i j = 1 := by
    apply column_mass
    unfold M
    rw [star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul]
    exact stateEigenUnitary_star_mul ρ
  have hrow (i : X) : ∑ j, w i j = 1 := by
    have hM : star (star M) * star M = 1 := by
      unfold M
      rw [star_star, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV,
        Matrix.one_mul]
      exact stateEigenUnitary_star_mul ξ
    simpa [w, Matrix.star_eq_conjTranspose] using column_mass (star M) hM i
  let g := fun i j ↦ tangentGap (p i) (q j) * w i j
  have hpos (i j : X) (hw : 0 < w i j) (hne : p i ≠ q j) : 0 < g i j := by
    have hq : 0 < q j := by
      apply lt_of_le_of_ne (stateEigenvalues_nonneg ρ j)
      intro h0
      have hh := spectralOverlapWeight_eq_zero_of_eigenvalue_zero ξ ρ hs h0.symm
      have hz : p i * w i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (stateEigenvalues_nonneg ξ k) (Complex.normSq_nonneg (M k j))).mp
            hh i (Finset.mem_univ i)
      exact hne ((mul_eq_zero.mp hz).resolve_right hw.ne' |>.trans h0)
    exact mul_pos (tangent_strict (stateEigenvalues_nonneg ξ i) hq hne) hw
  have hnn (i j : X) : 0 ≤ g i j := by
    rcases (Complex.normSq_nonneg (M i j)).eq_or_lt with hw | hw
    · change 0 = w i j at hw
      simp [g, ← hw]
    by_cases he : p i = q j
    · simp [g, tangentGap, he]
    exact (hpos i j hw he).le
  have hsum : ∑ i, ∑ j, g i j = 0 := by
    have hrow_sum (f : X → ℝ) : ∑ i, ∑ j, f i * w i j = ∑ i, f i := by
      simp_rw [← Finset.mul_sum, hrow, mul_one]
    have hcol_sum (f : X → ℝ) : ∑ i, ∑ j, f j * w i j = ∑ j, f j := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hcol, mul_one]
    have hcross : ∑ i, ∑ j, p i * negLog2 (q j) * w i j = spectralLogLikelihood ξ ρ := by
      rw [Finset.sum_comm]
      unfold spectralLogLikelihood spectralOverlapWeight
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      change p i * negLog2 (q j) * w i j = p i * w i j * negLog2 (q j)
      ring
    simp only [g, tangentGap, sub_mul, div_mul_eq_mul_div, Finset.sum_sub_distrib,
      ← Finset.sum_div]
    rw [hcross, hrow_sum (fun i ↦ p i * negLog2 (p i)), hrow_sum p, hcol_sum q,
      stateEigenvalues_sum ξ, stateEigenvalues_sum ρ, ← state_vonNeumann_eq_sum_negLog2 ξ, h]
    simp
  have hdiag : diagonal (fun i ↦ (p i : ℂ)) * M = M * diagonal (fun j ↦ (q j : ℂ)) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hz : M i j = 0
    · simp [hz]
    have hw : 0 < w i j := (Complex.normSq_pos.mpr hz)
    have hgi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      Finset.sum_nonneg fun l _ ↦ hnn k l).mp hsum i (Finset.mem_univ i)
    have hgj := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hnn i l).mp hgi j
      (Finset.mem_univ j)
    have he : p i = q j := by
      by_contra hn
      exact (hpos i j hw hn).ne' hgj
    rw [he, mul_comm]
  apply State.ext
  rw [state_spectral_decomposition ξ, state_spectral_decomposition ρ]
  have hh := congrArg (fun A ↦ U * A * star V) hdiag
  dsimp only [M] at hh
  rw [← Matrix.mul_assoc U (star U * V), ← Matrix.mul_assoc U (star U), hU, Matrix.one_mul,
    Matrix.mul_assoc U, Matrix.mul_assoc (diagonal _), Matrix.mul_assoc (star U), hV,
    Matrix.mul_one, ← Matrix.mul_assoc U] at hh
  exact hh

end Decoupling.LOCC
