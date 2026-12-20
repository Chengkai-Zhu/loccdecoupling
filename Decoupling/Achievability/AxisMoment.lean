import Decoupling.Achievability.CoordinateReflection
import Decoupling.Achievability.TailWeights

/-!
# Directional moments of a joint weight state
-/

open QIT Decoupling.Representation
open scoped ComplexOrder MatrixOrder Matrix

namespace Decoupling.Achievability
noncomputable section

variable {r s h : ℕ} {D : Mat r} {C : PolarControl r}

theorem JvMat_trace_invariant (σ : State (EIndex r (s+h) s D C))
    (v : UnitVec r) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (hc : Commute σ.matrix (occupiedShift s h D C U).1) :
    (σ.matrix * JvMat r (s+h) s D C (unitVecMul U v)).trace =
      (σ.matrix * JvMat r (s+h) s D C v).trace := by
  let A := occupiedShift s h D C U
  have hA : A.val * A.valᴴ = 1 := A.property.2
  have hB : A.valᴴ * A.val = 1 := A.property.1
  have he : A.val * JvMat r (s+h) s D C v =
      JvMat r (s+h) s D C (unitVecMul U v) * A.val := by
    unfold JvMat
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, show A.val = shiftMatE r (s+h) s D C U from rfl,
      genProjE_equivariant]
  have ha : σ.matrix * A.val = A.val * σ.matrix := hc.eq
  conv_lhs => rw [← Matrix.mul_one (JvMat r (s+h) s D C (unitVecMul U v)), ← hA, ← Matrix.mul_assoc (JvMat r (s+h) s D C (unitVecMul U v)), ← he]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hB, Matrix.one_mul]

theorem moment_on_axes (F : Mat r →ₗ[ℂ] ℂ)
    (hi : ∀ (v : UnitVec r) (i : Fin r),
      F (projMat (unitVecMul (axisFlip i) v).1) = F (projMat v.1)) (v : UnitVec r) :
    (F (projMat v.1)).re = ∑ j, (F (projMat (axis j).1)).re * ‖v.1.ofLp j‖^2 := by
  have he := congrArg F (sum_axisFlip v)
  simp only [map_sum, hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, map_add, smul_eq_mul, F.map_smul_of_tower, Complex.real_smul] at he
  have h' := congrArg Complex.re he
  norm_num [Complex.mul_re] at h'
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    Finset.sum_const_zero, sub_zero, mul_comm (‖_‖ ^ 2)] at h'
  linarith

theorem shifted_JvMat_trace (σ : State (EIndex r (s+h) s D C)) (v : UnitVec r) (m : ℝ) :
    (∑ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ),
      ((k:ℝ) - m) * (σ.matrix * genProjE r (s+h) s D C v k).trace.re) =
        (σ.matrix * JvMat r (s+h) s D C v).trace.re - m := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, sum_genProjE,
    Matrix.mul_one, σ.trace_eq_one, Complex.one_re, mul_one]
  unfold JvMat
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  simp [Matrix.trace_smul, Complex.mul_re]

theorem weight_moments (σ : State (EIndex r (s+h) s D C)) (ν : Fin r → ℤ)
    (H : ∀ j, (σ.matrix * JvMat r (s+h) s D C (axis j)).trace.re = ν j)
    (hc : ∀ i, Commute σ.matrix (occupiedShift s h D C (axisFlip i)).1)
    (L : Mat r →ₗ[ℂ] CMatrix (EIndex r (s+h) s D C))
    (hL : L 1 = (h:ℂ) • 1) (hv : ∀ v : UnitVec r, L (projMat v.1) = JvMat r (s+h) s D C v) :
    (∑ j, (ν j : ℝ)) = h ∧ ∀ (v : UnitVec r) (m : ℝ),
    (∑ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ),
      ((k:ℝ) - m) * (σ.matrix * genProjE r (s+h) s D C v k).trace.re) =
      ∑ j, ((ν j:ℝ) - m) * ‖v.1.ofLp j‖^2 := by
  let F : Mat r →ₗ[ℂ] ℂ :=
    { toFun := fun X => (σ.matrix * L X).trace
      map_add' := by intros; simp [mul_add]
      map_smul' := by intros; simp [Matrix.trace_smul] }
  have hf (v : UnitVec r) : F (projMat v.1) = (σ.matrix * JvMat r (s+h) s D C v).trace :=
    by change (σ.matrix * L _).trace = _; rw [hv]
  constructor
  · have he := congrArg F (axis_resolution r)
    rw [map_sum] at he
    have h1 : F 1 = h := by
      change (σ.matrix * L 1).trace = _
      rw [hL, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, σ.trace_eq_one, smul_eq_mul, mul_one]
    simpa only [Complex.re_sum, hf, H, h1, Complex.natCast_re] using congrArg Complex.re he
  · intro v m
    have he := moment_on_axes F (fun w i => by
      rw [hf, hf]; exact JvMat_trace_invariant σ w _ (hc i)) v
    simp only [hf, H] at he
    have hn : ∑ j, ‖v.1.ofLp j‖^2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_of_unitVec, one_pow]
    rw [shifted_JvMat_trace, he]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hn, mul_one]

end
end Decoupling.Achievability
