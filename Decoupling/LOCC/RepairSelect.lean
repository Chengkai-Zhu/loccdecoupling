import Decoupling.LOCC.ReliabilityLiftNormalize
import Decoupling.LOCC.ReliabilityRouting
import QIT.Util.Matrix.KroneckerNorm

/-!
# Selecting a branch with small relative amplitude error

The argument works for a lifted approximation to the entire input. It does
not assume a low-rank approximation to any postselected branch separately.
-/
open QIT Decoupling.Information Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Decoupling.LOCC.RepairSelect
noncomputable section

variable {r X : Type} [Fintype r] [DecidableEq r] [Fintype X] [DecidableEq X]

theorem norm_target (M : CMatrix X) (v : r × X → ℂ) :
    ampNorm (applyTarget M v) ≤ ‖M‖ * ampNorm v := by
  rw [applyTarget_eq_kronecker_mulVec, ampNorm_eq_norm, ampNorm_eq_norm]
  refine (Matrix.l2_opNorm_mulVec _ (WithLp.toLp 2 v)).trans ?_
  rw [matrix_l2_opNorm_kronecker]
  have hi : ‖(1 : CMatrix r)‖ ≤ 1 := by
    cases isEmpty_or_nonempty r with
    | inl h => rw [Subsingleton.elim (1 : CMatrix r) 0, norm_zero]; norm_num
    | inr h => exact norm_one.le
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hi)
    (norm_nonneg _)

theorem sum_squares {ι : Type} [Fintype ι] (P : ι → CMatrix X)
    (hc : ∑ i, star (P i) * P i = 1) (v : r × X → ℂ) :
    ∑ i, ampNormSq (applyTarget (P i) v) = ampNormSq v := by
  simp_rw [ampNormSq_applyTarget_eq_trace, Matrix.trace_mul_comm (_ * _) (star _),
    ← Matrix.mul_assoc]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hc, Matrix.one_mul,
    partialTraceA_trace, ampNormSq_eq_rankOneMatrix_trace_re]

theorem exists_branch {L j : ℕ} {p : unitInterval} (hp : (p:ℝ) ≤ (1/4:ℝ)^L)
    (hm : 2 ≤ L*j) {t : ℝ} (ht : 0 < t) (P : (Fin (L*j) → Fin 2) → CMatrix X)
    (hc : ∑ x, star (P x) * P x = 1) (v : r × X → ℂ) (he : ampNormSq v ≤ t^2 / 4) :
    ∃ x, bellFlagCount x ≤ j ∧ (1/4:ℝ)^(L*j) < flaggedWeight p x ∧
      ampNormSq (applyTarget (P x) v) ≤ t^2 * flaggedWeight p x := by
  have hex : ∃ x, t^2 * ((1/4:ℝ)^(L*j)) + ampNormSq (applyTarget (P x) v) <
      t^2 * flaggedWeight p x := by
    by_contra! h
    have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)
    rw [← Finset.mul_sum, sum_flaggedWeight, mul_one, Finset.sum_add_distrib,
      sum_squares P hc, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_left_comm, ← mul_pow] at H
    have hh := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 2*(1/4) by norm_num)
      (by norm_num) hm
    nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg t)]
  obtain ⟨x,hx⟩ := hex
  have hl := ampNormSq_nonneg (applyTarget (P x) v)
  have hw : (1/4:ℝ)^(L*j) < flaggedWeight p x := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
    linarith
  refine ⟨x,?_,hw,by linarith [show 0 < t^2 * ((1/4:ℝ)^(L*j)) by positivity]⟩
  by_contra! h
  apply hw.not_ge
  rw [flaggedWeight_eq_pow]
  refine (mul_le_of_le_one_right (pow_nonneg p.2.1 _)
    (pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]))).trans ?_
  rw [pow_mul]
  exact (pow_le_pow_left₀ p.2.1 hp _).trans
    (pow_le_pow_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) h.le)

omit [DecidableEq X] in
theorem scale_amp (c : ℝ) (hc : 0 ≤ c) (v : X → ℂ) :
    ampNorm ((c:ℂ) • v) = c * ampNorm v := by
  rw [ampNorm_eq_norm, ampNorm_eq_norm, WithLp.toLp_smul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hc]

end
end Decoupling.LOCC.RepairSelect
