import Decoupling.Achievability.NegativeProjection

/-!
# Recovering the diagonal of a directional moment

Summing the r individual coordinate reflections counts every off-diagonal
entry with coefficient r-4 and each diagonal entry with coefficient r.
-/

open QIT Decoupling.Representation
open scoped ComplexOrder MatrixOrder Matrix

namespace Decoupling.Achievability
noncomputable section

variable {r : ℕ}

def axis (i : Fin r) : UnitVec r :=
  ⟨PiLp.single 2 i (1 : ℂ), by simp⟩

theorem axis_entry (i j : Fin r) : (axis i).1.ofLp j = if j = i then 1 else 0 :=
  by simp [axis]

theorem axis_orthogonal (i j : Fin r) (h : i ≠ j) :
    star (axis i).1.ofLp ⬝ᵥ (axis j).1.ofLp = 0 := by
  simp [dotProduct, axis_entry, Ne.symm h]

theorem axis_projection (i : Fin r) :
    projMat (axis i).1 = Matrix.single i i 1 := by
  ext a b
  simp only [projMat_apply, axis_entry, Matrix.single_apply]
  split_ifs <;> simp_all
  grind

theorem axis_resolution (r : ℕ) : ∑ i : Fin r, projMat (axis i).1 = 1 := by
  ext a b
  simp [Matrix.sum_apply, projMat_apply, axis_entry, Matrix.one_apply]

def axisFlip (i : Fin r) := expUnitary (axis i) Real.pi

theorem axisFlip_entry (i : Fin r) (v : UnitVec r) (a : Fin r) :
    (unitVecMul (axisFlip i) v).1.ofLp a =
      if a = i then -v.1.ofLp a else v.1.ofLp a := by
  rw [unitVecMul_ofLp, axisFlip, expUnitary_val, Complex.exp_pi_mul_I]
  simp only [Matrix.add_apply, Matrix.smul_apply, projMat_apply, axis_entry,
    Matrix.one_apply, add_mul, Finset.sum_add_distrib, smul_eq_mul]
  by_cases ha : a = i
  · subst a
    simp [ite_mul, mul_ite]
    ring
  · simp [ha]

theorem axisFlip_preserves (i j : Fin r) :
    projMat (unitVecMul (axisFlip i) (axis j)).1 = projMat (axis j).1 := by
  ext a b
  simp only [projMat_apply, axisFlip_entry, axis_entry]
  by_cases ha : a = j
  · subst a
    by_cases hb : b = j
    · subst b
      by_cases h : j = i <;> simp [h]
    · simp [hb]
  · simp [ha]

theorem sum_axisFlip (v : UnitVec r) :
    ∑ i, projMat (unitVecMul (axisFlip i) v).1 =
      ((r : ℂ) - 4) • projMat v.1 +
        (4 : ℂ) • ∑ j, (‖v.1.ofLp j‖^2 : ℝ) • projMat (axis j).1 := by
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    projMat_apply, axis_entry, axisFlip_entry]
  by_cases hab : a = b
  · subst b
    have he (i : Fin r) : (if a = i then -v.1.ofLp a else v.1.ofLp a) *
        star (if a = i then -v.1.ofLp a else v.1.ofLp a) =
          v.1.ofLp a * star (v.1.ofLp a) := by split <;> simp
    simp only [he]
    simp [Complex.real_smul, ← Complex.sq_norm, Complex.mul_conj]
    ring
  · let x := v.1.ofLp a * star (v.1.ofLp b)
    have he (i : Fin r) : (if a = i then -v.1.ofLp a else v.1.ofLp a) *
        star (if b = i then -v.1.ofLp b else v.1.ofLp b) =
          x - (if a = i then 2*x else 0) - (if b = i then 2*x else 0) := by
      by_cases ha : a = i
      · subst i
        simp [Ne.symm hab, x]
        ring
      · by_cases hb : b = i <;> simp [ha, hb, x]
        ring
    simp only [he]
    simp [Finset.sum_sub_distrib, hab, x, nsmul_eq_mul]
    ring

end
end Decoupling.Achievability
