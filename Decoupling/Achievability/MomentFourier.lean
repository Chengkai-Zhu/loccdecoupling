import Decoupling.Achievability.MomentSpan
import Decoupling.Achievability.DirectionFourier

/-!
# Fourier inversion on the occupied space

The occupied shift is a bilinear combination of the polynomial shift and
the adjoint retained shift. Its frequencies therefore lie in [-s,n].
Sampling at n+s+1 points recovers these coefficients without aliasing.
-/

open scoped Matrix
open QIT QIT.TensorPower Decoupling.Representation

namespace Decoupling.Achievability

noncomputable section

namespace Moment

open DirectionFourier

private theorem phase_shift (m s l : ℕ) (k a : ℤ) (hk : -(s:ℤ) ≤ k) (ha : -(s:ℤ) ≤ a) :
    phase m k l * Complex.exp (angle m l * Complex.I) ^ a =
      phase m (k + s).toNat l * Complex.exp (angle m l * Complex.I) ^ (a + s).toNat := by
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ k + (s:ℤ)),
    Int.toNat_of_nonneg (by omega : 0 ≤ a + (s:ℤ))]
  have hp := phase_sub m l (k+s) s
  rw [add_sub_cancel_right] at hp
  rw [hp, zpow_add₀ (Complex.exp_ne_zero _), zpow_natCast]
  ring

private theorem orthogonal_int {n s : ℕ} (k a : ℤ)
    (hk : k ∈ Finset.Icc (-(s:ℤ)) (n:ℤ)) (ha : a ∈ Finset.Icc (-(s:ℤ)) (n:ℤ)) :
    let m := n+s+1
    ∑ l ∈ Finset.range m, phase m k l * Complex.exp (angle m l * Complex.I) ^ a =
      if k = a then (m:ℂ) else 0 := by
  rw [Finset.mem_Icc] at hk ha
  dsimp only
  simp_rw [phase_shift _ s _ k a hk.1 ha.1]
  rw [orthogonal (by omega) (by omega) (by omega)]
  split_ifs <;> first | rfl | omega

variable {r n s : ℕ} {D : Mat r} {C : PolarControl r}

private theorem diag_adjoint (s : ℕ) (v : UnitVec r) (t : ℝ) :
    (diagUnitaryMatrix r s (expUnitary v t))ᴴ =
      ∑ j ∈ Finset.range (s+1), (Complex.exp ((t:ℂ) * Complex.I)^j)⁻¹ •
        bidegMatHS r s (projMat v.1) j := by
  rw [diagUnitaryMatrix_expUnitary, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_smul,
    (bidegMatHS_isHermitian _ (projMat_isHermitian v.1) (projMat_idempotent v) j).eq]
  have hstar : star (Complex.exp ((t:ℂ) * Complex.I)) =
      (Complex.exp ((t:ℂ) * Complex.I))⁻¹ := by
    rw [← Complex.exp_neg, ← starRingEnd_apply, ← Complex.exp_conj]
    simp
  rw [star_pow, hstar, inv_pow]

variable (B : CMatrix (FIndex r n D) →ₗ[ℂ] CMatrix (Word r s) →ₗ[ℂ]
  CMatrix (EIndex r n s D C))
  (hB : ∀ V : Matrix.unitaryGroup (Fin r) ℂ,
    B (shiftMatF r n D V) (diagUnitaryMatrix r s V)ᴴ = shiftMatE r n s D C V)

include hB in
theorem shift_expansion (v : UnitVec r) (t : ℝ) :
    shiftMatE r n s D C (expUnitary v t) =
      ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (s+1),
        Complex.exp ((t:ℂ) * Complex.I) ^ ((i:ℤ)-j) •
          B (bidegMatF r n D (projMat v.1) i) (bidegMatHS r s (projMat v.1) j) := by
  rw [← hB, shiftMatF_expUnitary, diag_adjoint]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul, zpow_sub₀ (Complex.exp_ne_zero _), zpow_natCast, div_eq_mul_inv]
  rw [Finset.sum_comm]
  simp only [mul_comm]

include hB in
private theorem proj_expansion (v : UnitVec r) (k : ℤ)
    (hk : k ∈ Finset.Icc (-(s:ℤ)) (n:ℤ)) :
    genProjE r n s D C v k =
      ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (s+1),
        if k = (i:ℤ)-j then
          B (bidegMatF r n D (projMat v.1) i) (bidegMatHS r s (projMat v.1) j) else 0 := by
  let m := n+s+1
  change (m:ℂ)⁻¹ • (∑ l ∈ Finset.range m, phase m k l •
    shiftMatE r n s D C (expUnitary v (angle m l))) = _
  simp only [shift_expansion B hB, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  have ha : (i:ℤ)-j ∈ Finset.Icc (-(s:ℤ)) (n:ℤ) := Finset.mem_Icc.mpr (by omega)
  have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Finset.sum_smul, ← Finset.mul_sum, orthogonal_int _ _ hk ha]
  split
  · rw [inv_mul_cancel₀ hm, one_smul]
  · rw [mul_zero, zero_smul]

include hB in
theorem weighted_sum (v : UnitVec r) (f : ℤ → ℂ) :
    (∑ k ∈ Finset.Icc (-(s:ℤ)) (n:ℤ), f k • genProjE r n s D C v k) =
      ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (s+1), f ((i:ℤ)-j) •
        B (bidegMatF r n D (projMat v.1) i) (bidegMatHS r s (projMat v.1) j) := by
  let A (i j : ℕ) := B (bidegMatF r n D (projMat v.1) i) (bidegMatHS r s (projMat v.1) j)
  trans ∑ k ∈ Finset.Icc (-(s:ℤ)) (n:ℤ),
    ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (s+1),
      if k = (i:ℤ)-j then f k • A i j else 0
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [proj_expansion B hB v k hk]
    simp only [Finset.smul_sum, smul_ite, smul_zero, A]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  have ha : (i:ℤ)-j ∈ Finset.Icc (-(s:ℤ)) (n:ℤ) := Finset.mem_Icc.mpr (by omega)
  simp [ha, A]

end Moment

/-- Exact Fourier expansion of the occupied action at every real time. -/
theorem shiftMatE_expUnitary {r : ℕ} (n s : ℕ) (D : Mat r) (C : PolarControl r)
    (v : UnitVec r) (t : ℝ) :
    shiftMatE r n s D C (expUnitary v t) =
      ∑ k ∈ Finset.Icc (-(s:ℤ)) (n:ℤ),
        Complex.exp ((t:ℂ) * Complex.I) ^ k • genProjE r n s D C v k := by
  obtain ⟨B, _, hB⟩ := Moment.exists_reconstruction n s D C
  exact (Moment.shift_expansion B hB v t).trans
    (Moment.weighted_sum B hB v (fun k => Complex.exp ((t:ℂ) * Complex.I) ^ k)).symm

end

end Decoupling.Achievability
