/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Achievability.TailSymmetry

/-!
# Direction changes and single-frequency projections

The elementary unitary taking one complex unit vector to another is a
rank-one perturbation of the identity. This handles arbitrary complex phases.
The single-frequency effects in the occupied space are actual projections
and transform covariantly.
-/

open scoped MatrixOrder ComplexOrder Matrix
open QIT Decoupling.Representation

namespace Decoupling.Achievability

noncomputable section

variable {r n s h : ℕ}

/-- Transitivity on complex unit vectors, including the scalar-phase case. -/
theorem exists_unitVecMul_eq (x y : UnitVec r) :
    ∃ U : Matrix.unitaryGroup (Fin r) ℂ, unitVecMul U x = y := by
  by_cases hxy : x = y
  · refine ⟨1, ?_⟩
    rw [← hxy]
    apply Subtype.ext
    ext i
    change ((1 : Mat r) *ᵥ x.1.ofLp) i = x.1.ofLp i
    rw [Matrix.one_mulVec]
  let a := x.1 - y.1
  let z := star a.ofLp ⬝ᵥ x.1.ofLp
  have ha : a.ofLp = x.1.ofLp - y.1.ofLp := rfl
  have he : star a.ofLp ⬝ᵥ a.ofLp = z + star z := by
    unfold z
    rw [← Matrix.star_dotProduct x.1.ofLp a.ofLp]
    rw [ha, star_sub, sub_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      star_dotProduct_self_eq_norm_sq, star_dotProduct_self_eq_norm_sq,
      norm_of_unitVec, norm_of_unitVec]
    ring
  have hz : z ≠ 0 := by
    intro h
    rw [h, star_zero, add_zero, star_dotProduct_self_eq_norm_sq] at he
    have h0 : ‖a‖^2 = 0 := by exact_mod_cast he
    have ha0 : a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    exact hxy (Subtype.ext (sub_eq_zero.mp ha0))
  let P := projMat a
  let U : Mat r := 1 - z⁻¹ • P
  have hP : P * P = (z + star z) • P := by
    ext i j
    rw [show P = projMat a from rfl, projMat_mul_apply, he, Matrix.smul_apply, projMat_apply]
    rfl
  have hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    have hs : star z ≠ 0 := star_ne_zero.mpr hz
    have hc : z⁻¹ * (star z)⁻¹ * (z + star z) = z⁻¹ + (star z)⁻¹ := by field_simp; ring
    have hp : Pᴴ = P := (projMat_isHermitian a).eq
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    unfold U
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      hp, star_inv₀, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul, smul_smul, hc, add_smul]
    abel
  refine ⟨⟨U,hU⟩, Subtype.ext ?_⟩
  ext i
  change (U *ᵥ x.1.ofLp) i = y.1.ofLp i
  unfold U P
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    projMat_mulVec, smul_eq_mul]
  change x.1.ofLp i - z⁻¹ * (a.ofLp i * z) = _
  rw [mul_left_comm, inv_mul_cancel₀ hz, mul_one, ha, Pi.sub_apply]
  abel

theorem genProjE_equivariant (n s : ℕ) (D : Mat r) (C : PolarControl r)
    (v : UnitVec r) (U : Matrix.unitaryGroup (Fin r) ℂ) (k : ℤ) :
    shiftMatE r n s D C U * genProjE r n s D C v k =
      genProjE r n s D C (unitVecMul U v) k * shiftMatE r n s D C U := by
  unfold genProjE
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← shiftMatE_mul, ← shiftMatE_mul,
    ← expUnitary_conj, mul_assoc _ U⁻¹ U, inv_mul_cancel, mul_one]

theorem genProjE_eq_of_projMat_eq (n s : ℕ) (D : Mat r) (C : PolarControl r)
    {u v : UnitVec r} (he : projMat u.1 = projMat v.1) (k : ℤ) :
    genProjE r n s D C u k = genProjE r n s D C v k := by
  have hunit (t : ℝ) : expUnitary u t = expUnitary v t :=
    Subtype.ext (by rw [expUnitary_val, expUnitary_val, he])
  simp only [genProjE, hunit]

theorem genProjE_commute (s h : ℕ) (D : Mat r) (C : PolarControl r) (v : UnitVec r)
    (k : ℤ) (P : CMatrix (EIndex r (s+h) s D C))
    (hc : ∀ U, Commute P (occupiedShift s h D C U).1) :
    Commute P (genProjE r (s+h) s D C v k) := by
  unfold genProjE
  exact Commute.smul_right
    (Commute.sum_right _ _ _ fun l _ => (hc _).smul_right _) _

open DirectionFourier

/-- The average of the first `m` powers of an element of order dividing
`m` is idempotent, applied to a phase times the shift at the first grid point. -/
theorem genProjE_idempotent (s h : ℕ) (D : Mat r) (C : PolarControl r) (v : UnitVec r) (k : ℤ) :
    let E := genProjE r (s+h) s D C v k
    E * E = E := by
  let m := s+h+s+1
  have hm : 0 < m := Nat.succ_pos _
  let A (l : ℕ) := shiftMatE r (s+h) s D C (expUnitary v (angle m l))
  let U := phase m k 1 • A 1
  have h0 : expUnitary v 0 = 1 := Subtype.ext (by simp [expUnitary_val])
  have h1 : shiftMatE r (s+h) s D C 1 = 1 :=
    congrArg Subtype.val (map_one (occupiedShift s h D C))
  have hA (l : ℕ) : A 1 ^ l = A l := by
    induction l with
    | zero => simp [A,angle,h0,h1]
    | succ l ih =>
      rw [pow_succ, ih]
      unfold A
      rw [← shiftMatE_mul, ← expUnitary_add]
      congr 2
      unfold angle
      push_cast
      ring
  have hpow (l : ℕ) : U ^ l = phase m k l • A l := by
    unfold U
    rw [smul_pow, hA, ← phase_mul]
  have hmU : U^m = 1 := by
    have he : phase m k m = 1 := by
      unfold phase
      rw [mul_div_cancel_right₀ _ (by exact_mod_cast hm.ne' : (m:ℂ) ≠ 0)]
      convert Complex.exp_int_mul_two_pi_mul_I (-k) using 2
      push_cast
      ring
    have ha : angle m m = 2 * Real.pi := by
      unfold angle
      rw [mul_div_cancel_right₀ _ (by positivity)]
    rw [hpow, he, one_smul]
    unfold A
    rw [ha, expUnitary_two_pi, h1]
  let E := (m:ℂ)⁻¹ • ∑ l ∈ Finset.range m, U^l
  have hE : genProjE r (s+h) s D C v k = E := by
    unfold E
    simp_rw [hpow]
    rfl
  have hfix : U * E = E := by
    have he := mul_geom_sum U m
    rw [hmU, sub_self, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at he
    unfold E
    rw [Matrix.mul_smul, he]
  have hfix_pow (l : ℕ) : U^l * E = E := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ, Matrix.mul_assoc, hfix, ih]
  dsimp only
  rw [hE]
  change ((m:ℂ)⁻¹ • ∑ l ∈ Finset.range m, U^l) * E = E
  rw [Matrix.smul_mul, Matrix.sum_mul]
  simp only [hfix_pow, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  simp [hm.ne']

end

end Decoupling.Achievability
