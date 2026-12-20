import Decoupling.Converse.LocalizationPolynomial
import Decoupling.Converse.FixedTolerances

/-!
# Operator localization for a separated projection

The recursion is written with left matrix multiplication so that one step
can be bounded by a channel acting on the current filtered state.
-/

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.Converse.LocalizationPolynomial
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]
local instance : CStarAlgebra (CMatrix X) := {}

/-- Unnormalized Chebyshev operator. -/
def op (A : CMatrix X) : ℕ → CMatrix X
  | 0 => 1
  | 1 => A
  | k + 2 => (2 : ℝ) • (A * op A (k+1)) - op A k

private theorem cf (k : ℕ) : Continuous (f k) :=
  (Polynomial.Chebyshev.T ℝ (k : ℤ)).continuous

/-- The recursion agrees with self-adjoint functional calculus. -/
theorem op_eq_cfc (A : CMatrix X) (ha : 0 ≤ A) (k : ℕ) :
    op A k = cfc (f k) A := by
  have hs := (Matrix.nonneg_iff_posSemidef.mp ha).isHermitian.isSelfAdjoint
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [op, show f 0 = 1 from funext f_zero, cfc_one ℝ A hs]
  | one =>
    rw [op, show f 1 = id from funext f_one, cfc_id ℝ A hs]
  | more k ih ih' =>
    have e : f (k+2) = fun x ↦ 2 * (x * f (k+1) x) - f k x := by
      ext t
      rw [f_add_two, mul_assoc]
    rw [op, ih, ih', e,
      cfc_sub (fun x ↦ 2 * (x * f (k+1) x)) (f k) A
        (continuous_const.mul (continuous_id.mul (cf (k+1)))).continuousOn
        (cf _).continuousOn,
      cfc_const_mul 2 (fun x ↦ x * f (k+1) x) A (continuous_id.mul (cf (k+1))).continuousOn,
      cfc_mul (fun x : ℝ ↦ x) (f (k+1)) A continuous_id.continuousOn (cf _).continuousOn,
      show cfc (fun x : ℝ ↦ x) A = A from cfc_id ℝ A hs]

private theorem norm_le (A : CMatrix X) (ha : 0 ≤ A) (hu : A ≤ 1) : ‖A‖ ≤ 1 := by
  apply (CStarAlgebra.norm_le_iff_le_algebraMap A zero_le_one ha).mpr
  simpa using hu

theorem op_norm_le (B : CMatrix X) (hb : 0 ≤ B) (hu : B ≤ 1) (k : ℕ) :
    ‖op B k‖ ≤ 1 := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [Subsingleton.elim (op B k) (0 : CMatrix X), norm_zero]
    exact zero_le_one
  rw [op_eq_cfc B hb]
  apply norm_cfc_le zero_le_one
  intro t ht
  have h := (spectrum.norm_le_norm_of_mem ht).trans (norm_le B hb hu)
  rw [Real.norm_eq_abs, abs_le] at h
  rw [Real.norm_eq_abs]
  exact abs_f_le_one k h.1 h.2

private theorem left_eigen {A P : CMatrix X} {s : ℝ} (h : P * A = s • P) (k : ℕ) :
    P * op A k = f k s • P := by
  induction k using Nat.twoStepInduction with
  | zero => rw [op, Matrix.mul_one, f_zero, one_smul]
  | one => rw [op, f_one, h]
  | more k ih ih' =>
    rw [op, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, h, Matrix.smul_mul, ih',
      ih, smul_smul, smul_smul, f_add_two, sub_smul, mul_assoc]

private theorem left_intertwine {A B R : CMatrix X} (h : R * A = B * R) (k : ℕ) :
    R * op A k = op B k * R := by
  induction k using Nat.twoStepInduction with
  | zero => rw [op, op, Matrix.mul_one, Matrix.one_mul]
  | one => exact h
  | more k ih ih' =>
    rw [op, show op B (k+2) = (2 : ℝ) • (B * op B (k+1)) - op B k from rfl, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, h,
      Matrix.mul_assoc, ih', ih, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-- A scalar gap at the distinguished projection gives an operator norm
approximation, with no factor depending on the dimension of the matrix. -/
theorem normalized_op_close {A B P : CMatrix X} {s ε : ℝ} {k : ℕ}
    (hp : 0 ≤ P) (hpu : P ≤ 1) (hpp : P * P = P)
    (hb : 0 ≤ B) (hbu : B ≤ 1) (hbp : B * P = 0) (hpb : P * B = 0)
    (ha : A = B + s • P) (hf : 1 ≤ f k s) (hε : 1 ≤ ε * f k s) :
    ‖(f k s)⁻¹ • op A k - P‖ ≤ ε := by
  have he : P * A = s • P := by rw [ha, Matrix.mul_add, hpb, Matrix.mul_smul, hpp, zero_add]
  have hi : (1 - P) * A = B * (1 - P) := by
    rw [Matrix.sub_mul, Matrix.one_mul, he, ha, add_sub_cancel_right, Matrix.mul_sub,
      Matrix.mul_one, hbp, sub_zero]
  have hf0 : 0 < f k s := zero_lt_one.trans_le hf
  have heq : (f k s)⁻¹ • op A k - P = (f k s)⁻¹ • (op B k * (1 - P)) := by
    rw [← left_intertwine hi k, Matrix.sub_mul, Matrix.one_mul, left_eigen he,
      smul_sub, inv_smul_smul₀ hf0.ne']
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hf0)]
  have hl := norm_le (1-P) (sub_nonneg.mpr hpu) (sub_le_self _ hp)
  have hm := (norm_mul_le (op B k) (1-P)).trans
    (mul_le_mul (op_norm_le B hb hbu k) hl (norm_nonneg _) zero_le_one)
  rw [one_mul] at hm
  exact (mul_le_of_le_one_right (inv_nonneg.mpr hf0.le) hm).trans
    ((inv_le_iff_one_le_mul₀' hf0).mpr (by rwa [mul_comm]))

end
end Decoupling.Converse.LocalizationPolynomial
