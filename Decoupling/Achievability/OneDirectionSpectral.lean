import Decoupling.Achievability.NegativeProjection
import Decoupling.Achievability.MomentFourier
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Spectral interpretation of the occupied Fourier projections

The frequency window contains one representative of each Fourier mode.
Its projections are pairwise orthogonal, and exponentiating their first
moment recovers the shift at every real time.
-/

open scoped MatrixOrder ComplexOrder Matrix Matrix.Norms.L2Operator
open QIT Matrix Decoupling.Representation

namespace Decoupling.Achievability

variable {r : ℕ} (s h : ℕ) (D : Mat r) (C : PolarControl r) (v : UnitVec r)

theorem genProjE_orthogonal {i j : ℤ}
    (hi : i ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ))
    (hj : j ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ)) (hne : i ≠ j) :
    genProjE r (s+h) s D C v i * genProjE r (s+h) s D C v j = 0 := by
  let P := genProjE r (s+h) s D C v
  have hp (k : ℤ) : IsStarProjection (P k) :=
    ⟨genProjE_idempotent s h D C v k, (genProjE_pos D C v k).isHermitian.eq⟩
  have he : P i + P j ≤ 1 := by
    have hs : ({i,j} : Finset ℤ) ⊆ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ) := by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hi
      exact hj
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := P) hs
      (fun k _ _ ↦ (genProjE_pos D C v k).nonneg)
    rw [Finset.sum_pair hne] at hh
    exact hh.trans_eq (sum_genProjE D C v)
  have hm := ((hp i).le_iff_mul_eq_left (hp j).one_sub).mp (le_sub_iff_add_le.mpr he)
  rw [mul_sub, Matrix.mul_one, sub_eq_self] at hm
  exact hm

theorem JvMat_isHermitian : (JvMat r (s+h) s D C v).IsHermitian := by
  rw [Matrix.IsHermitian, JvMat, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_smul, (genProjE_pos D C v k).isHermitian.eq, star_intCast]

theorem JvMat_mul_genProjE {k : ℤ} (hk : k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ)) :
    JvMat r (s+h) s D C v * genProjE r (s+h) s D C v k =
      (k:ℂ) • genProjE r (s+h) s D C v k := by
  rw [JvMat, Finset.sum_mul, Finset.sum_eq_single_of_mem k hk]
  · rw [Matrix.smul_mul, genProjE_idempotent]
  intro i hi hne
  rw [Matrix.smul_mul, genProjE_orthogonal s h D C v hi hk hne, smul_zero]

private theorem exp_on_block {X : Type} [Fintype X] [DecidableEq X]
    {A P : CMatrix X} {z : ℂ} (he : A * P = z • P) :
    NormedSpace.exp A * P = Complex.exp z • P := by
  have hp (k : ℕ) : A ^ k * P = z ^ k • P := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, he, Matrix.mul_smul, ih, smul_smul, pow_succ']
  let L := mulRightLinearMap X ℂ P
  have hA := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map L
    L.continuous_of_finiteDimensional
  have hz := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const P
  rw [Complex.exp_eq_exp_ℂ]
  simp only [L, Function.comp_def, mulRightLinearMap_apply, Matrix.smul_mul, hp, smul_smul] at hA
  exact hA.unique hz

/-- The Fourier generator exponentiates to the occupied action at all times. -/
theorem shiftMatE_eq_exp_JvMat (t : ℝ) :
    shiftMatE r (s+h) s D C (expUnitary v t) =
      NormedSpace.exp (((t:ℂ) * Complex.I) • JvMat r (s+h) s D C v) := by
  rw [shiftMatE_expUnitary]
  conv_rhs =>
    rw [← Matrix.mul_one (NormedSpace.exp _), ← sum_genProjE (n := s+h) (s := s) D C v,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Complex.exp_int_mul, mul_comm (k:ℂ)]
  exact (exp_on_block (by rw [Matrix.smul_mul, JvMat_mul_genProjE s h D C v hk, smul_smul])).symm

/-- The count observables act on distinct registers. -/
theorem NvMat_commute :
    Commute (Matrix.kronecker (JvMat r (s+h) s D C v) (1 : CMatrix (Word r s)))
      (Matrix.kronecker (1 : CMatrix (EIndex r (s+h) s D C)) (Kv r s (projMat v.1))) := by
  rw [commute_iff_eq]
  unfold Matrix.kronecker
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- On a joint outcome, the total generator has the integer value k + j. -/
theorem NvMat_mul_joint {k : ℤ} (hk : k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ))
    (j : Fin (s+1)) :
    let P := Matrix.kronecker (genProjE r (s+h) s D C v k) (bidegMatHS r s (projMat v.1) j)
    NvMat r (s+h) s D C v * P = (((k + j : ℤ) : ℂ)) • P := by
  have hK : Kv r s (projMat v.1) * bidegMatHS r s (projMat v.1) j =
      (j:ℂ) • bidegMatHS r s (projMat v.1) j := by
    rw [Kv_eq_sum_bidegMatHS _ (projMat_idempotent v), Finset.sum_mul,
      Finset.sum_eq_single_of_mem j.val (Finset.mem_range.mpr j.isLt)]
    · rw [Matrix.smul_mul, bidegMatHS_mul _ (projMat_idempotent v), ite_eq_left rfl]
    intro i _ hi
    rw [Matrix.smul_mul, bidegMatHS_mul _ (projMat_idempotent v), ite_eq_right hi, smul_zero]
  dsimp only [NvMat, Matrix.kronecker]
  rw [add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul, hK, JvMat_mul_genProjE s h D C v hk]
  ext i l
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Int.cast_add, Int.cast_natCast]
  ring

end Decoupling.Achievability
