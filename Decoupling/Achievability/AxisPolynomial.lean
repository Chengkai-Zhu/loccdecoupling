import Decoupling.Achievability.CoordinateReflection
import Decoupling.Achievability.MomentFourier
import Decoupling.Achievability.Cancellation

/-!
# Polynomial restrictions along one coordinate

In the absence of negative frequencies the determinant-cleared coefficients
are divisible by the s-th power of each rank-one phase, on every translate.
-/

open QIT Decoupling.Representation
open scoped ComplexOrder MatrixOrder Matrix

namespace Decoupling.Achievability
noncomputable section

variable {r s h : ℕ} {D : Mat r} {C : PolarControl r}

theorem occupied_scaling (P : CMatrix (EIndex r (s+h) s D C)) (i j : EIndex r (s+h) s D C)
    (U V : Matrix.unitaryGroup (Fin r) ℂ) (z : ℂ) (hz : ‖z‖ = 1) (hV : V.1 = z • U.1) :
    (P * (occupiedShift s h D C V).1) i j =
    z^h * (P * (occupiedShift s h D C U).1) i j := by
  have hv : V = phaseUnitary z hz * U := by
    apply Subtype.ext
    change V.val = (phaseUnitary z hz).val * U.val
    rw [phaseUnitary_val, Matrix.smul_mul, Matrix.one_mul, hV]
  change (P * shiftMatE r (s+h) s D C V) i j = z^h * (P * shiftMatE r (s+h) s D C U) i j
  rw [hv, shiftMatE_mul, shiftMatE_phaseUnitary, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

theorem axis_phase (a : Fin r) (z : ℂ) (hz : ‖z‖ = 1) :
    (expUnitary (axis a) z.arg).1 = 1 + (z-1) • Matrix.single a a 1 ∧
      (expUnitary (axis a) z.arg).1.det = z := by
  have he : Complex.exp (z.arg * Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  rw [expUnitary_val, he, axis_projection]
  refine ⟨rfl, ?_⟩
  have hd : (1 : Mat r) + (z-1) • Matrix.single a a 1 =
      Matrix.diagonal (fun b => if b = a then z else 1) := by
    ext i j
    by_cases hi : i = a <;> by_cases hj : j = a <;>
      simp [Matrix.diagonal_apply, Matrix.one_apply, hi, hj, Ne.symm]
  rw [hd, Matrix.det_diagonal]
  simp

theorem occupied_axis_polynomial (P : CMatrix (EIndex r (s+h) s D C))
    (hc : ∀ U, Commute P (occupiedShift s h D C U).1)
    (hn : ∀ v : UnitVec r, ∀ k ∈ Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ),
      k < 0 → P * genProjE r (s+h) s D C v k = 0)
    (i j : EIndex r (s+h) s D C) (p : MvPolynomial (Fin r × Fin r) ℂ)
    (hp : ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      MvPolynomial.eval (fun ij ↦ U.1 ij.1 ij.2) p =
      U.1.det^s * (P * (occupiedShift s h D C U).1) i j)
    (U V : Matrix.unitaryGroup (Fin r) ℂ) (a : Fin r) :
    ∃ q : Polynomial ℂ, ∀ z : ℂ, ‖z‖ = 1 →
      MvPolynomial.eval (fun ij ↦
        (U.1 * (1 + (z-1) • Matrix.single a a (1 : ℂ)) * V.1) ij.1 ij.2) p = z^s * q.eval z := by
  let L := fun W => (occupiedShift s h D C W).1
  let I := Finset.Icc (-(s:ℤ)) ((s+h:ℕ):ℤ)
  let B (k : ℤ) := L U * (P * genProjE r (s+h) s D C (axis a) k) * L V
  refine ⟨Polynomial.C ((U.1.det * V.1.det)^s) *
    ∑ k ∈ I, Polynomial.X ^ k.toNat * Polynomial.C (B k i j), ?_⟩
  intro z hz
  let R := expUnitary (axis a) z.arg
  obtain ⟨hR, hd⟩ := axis_phase a z hz
  have he : Complex.exp (z.arg * Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  have hex : L R = ∑ k ∈ I, z^k • genProjE r (s+h) s D C (axis a) k := by
    unfold L
    exact (shiftMatE_expUnitary (s+h) s D C (axis a) z.arg).trans (by rw [he])
  have hmul : L (U * R * V) = L U * L R * L V := by
    unfold L
    rw [map_mul, map_mul]
    rfl
  have hdet : (U * R * V).1.det = U.1.det * z * V.1.det := by
    change (U.1 * R.1 * V.1).det = _
    rw [Matrix.det_mul, Matrix.det_mul, show R.1.det = z from hd]
  rw [← hR]
  change MvPolynomial.eval (fun ij ↦ (U * R * V).1 ij.1 ij.2) p = _
  rw [hp, hdet, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  have hcoeff : (P * L (U * R * V)) i j =
      ∑ k ∈ I, Polynomial.eval z (Polynomial.X ^ k.toNat * Polynomial.C (B k i j)) := by
    have hu : P * L U = L U * P := (hc U).eq
    rw [hmul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.mul_assoc (L U), hex,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    by_cases hk0 : k < 0
    · simp [B, hn _ _ hk hk0]
    · rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [show (P * (occupiedShift s h D C (U * R * V)).1) i j = _ from hcoeff]
  ring

end
end Decoupling.Achievability
