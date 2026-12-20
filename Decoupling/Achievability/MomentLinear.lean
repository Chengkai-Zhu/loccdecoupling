import Decoupling.Achievability.MomentFourier

/-!
# Linearity and total mass of the first moment

A polynomial representative for each basis vector in F lets us descend
both the collective shift and its homogeneous count. The occupied moment
is the difference of the counts in F and on the retained tensor power.
-/

open scoped Matrix InnerProductSpace
open QIT QIT.TensorPower Decoupling.Representation

namespace Decoupling.Achievability

noncomputable section

namespace Moment

variable {r n s : ℕ} {D : Mat r} {C : PolarControl r}

private def polyMap (c : FIndex r n D → cyclicPoly r n D) :
    CMatrix (PolyWord r n) →ₗ[ℂ] CMatrix (FIndex r n D) where
  toFun X := Matrix.of fun i j =>
    ⟪((bF r n D i : regF r n D) : Register r), polyToLp r n (X *ᵥ (c j).1)⟫_ℂ
  map_add' X Y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_mulVec, map_add, inner_add_right, Matrix.add_apply]
  map_smul' z X := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_mulVec, map_smul, inner_smul_right,
      Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- Linear descent from polynomial coordinates. No uniqueness of representatives is needed. -/
theorem exists_polyMap (n : ℕ) (D : Mat r) :
    ∃ L : CMatrix (PolyWord r n) →ₗ[ℂ] CMatrix (FIndex r n D),
      L 1 = 1 ∧ (∀ V, L (shiftMat r n V) = shiftMatF r n D V) ∧
      ∀ P i, L (bidegProj r n P i) = bidegMatF r n D P i := by
  have hs := LinearMap.range_eq_top.mp (range_polyToLp_symm r n D)
  choose c hc using fun i => hs (bF r n D i)
  have hv (i : FIndex r n D) :
      polyToLp r n (c i).1 = ((bF r n D i : regF r n D) : Register r) :=
    congrArg Subtype.val (hc i)
  refine ⟨polyMap c, ?_, ?_, ?_⟩
  · ext i j
    change ⟪((bF r n D i : regF r n D) : Register r),
      polyToLp r n (1 *ᵥ (c j).1)⟫_ℂ = _
    rw [Matrix.one_mulVec, hv, ← Submodule.coe_inner, OrthonormalBasis.inner_eq_ite,
      Matrix.one_apply]
  · intro V
    ext i j
    simp only [polyMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, polyToLp_shiftMat,
      hv, shiftMatF]
  · intro P k
    ext i j
    have hb : polyToLp r n (bidegProj r n P k *ᵥ (c j).1) =
        ((fBideg r n D P k (bF r n D j) : regF r n D) : Register r) := by
      rw [← hc j, fBideg_polyToLp_symm]
      rfl
    simp only [polyMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hb, bidegMatF]

private theorem count_one (r n : ℕ) : countMat r n 1 = (n:ℂ) • 1 := by
  have h (j : Fin n) : letterOp r n 1 j = 1 := by
    rw [letterOp_eq_rowTensor]
    simpa only [ite_self] using rowTensor_one r n
  simp only [countMat, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul]

private theorem exists_Fmoment (n : ℕ) (D : Mat r) :
    ∃ L : Mat r →ₗ[ℂ] CMatrix (FIndex r n D),
      L 1 = (n:ℂ) • 1 ∧ ∀ v : UnitVec r, L (projMat v.1) = JvMatF r n D v := by
  let T : Mat r →ₗ[ℂ] CMatrix (PolyWord r n) :=
    ⟨⟨countMat r n, countMat_add r n⟩, countMat_smul r n⟩
  obtain ⟨L, hL, _, hB⟩ := exists_polyMap n D
  refine ⟨L.comp T, ?_, ?_⟩
  · change L (countMat r n 1) = _
    rw [count_one, map_smul, hL]
  · intro v
    change L (countMat r n (projMat v.1)) = _
    rw [countMat_eq_sum_bidegProj _ (projMat_idempotent v)]
    simp only [map_sum, map_smul, hB, JvMatF]

private def retained (r s : ℕ) : Mat r →ₗ[ℂ] CMatrix (Word r s) where
  toFun := Kv r s
  map_add' X Y := by
    unfold Kv
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext α β
    simp only [siteProjHS, Matrix.of_apply, Matrix.add_apply]
    split <;> simp
  map_smul' z X := by
    unfold Kv
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext α β
    simp only [siteProjHS, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    split <;> simp

private theorem retained_one (r s : ℕ) : retained r s 1 = (s:ℂ) • 1 := by
  have h (j : Fin s) : siteProjHS r s 1 j = 1 := by
    ext α β
    simp only [siteProjHS, Matrix.of_apply, Matrix.one_apply]
    by_cases he : α = β
    · subst β
      simp
    rw [ite_eq_right he]
    split
    · rename_i h
      refine ite_eq_right fun e => he (funext fun i => ?_)
      by_cases hi : i = j
      · exact hi ▸ e
      · exact h i hi
    · rfl
  change Kv r s 1 = _
  simp only [Kv, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul]

private theorem moment_diff
    (B : CMatrix (FIndex r n D) →ₗ[ℂ] CMatrix (Word r s) →ₗ[ℂ] CMatrix (EIndex r n s D C))
    (hB : ∀ V : Matrix.unitaryGroup (Fin r) ℂ,
      B (shiftMatF r n D V) (diagUnitaryMatrix r s V)ᴴ = shiftMatE r n s D C V)
    (v : UnitVec r) :
    JvMat r n s D C v = B (JvMatF r n D v) 1 - B 1 (retained r s (projMat v.1)) := by
  unfold JvMat
  rw [weighted_sum B hB v (fun k => (k:ℂ))]
  let X := bidegMatF r n D (projMat v.1)
  let Y := bidegMatHS r s (projMat v.1)
  have hX : (∑ i ∈ Finset.range (n+1), X i) = 1 := sum_bidegMatF _ _ (projMat_idempotent v)
  have hY : (∑ j ∈ Finset.range (s+1), Y j) = 1 := sum_bidegMatHS _ (projMat_idempotent v)
  have hk : retained r s (projMat v.1) = ∑ j ∈ Finset.range (s+1), (j:ℂ) • Y j :=
    Kv_eq_sum_bidegMatHS _ (projMat_idempotent v)
  simp only [Int.cast_sub, Int.cast_natCast, sub_smul, Finset.sum_sub_distrib]
  congr 1
  · simp only [JvMatF, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.smul_sum, ← map_sum, hY]
  · rw [Finset.sum_comm, hk, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← Finset.smul_sum, ← LinearMap.sum_apply, ← map_sum, hX]

end Moment

/-- The directional generator depends linearly on its direction projector,
and the sum over an orthonormal basis is exactly h times the identity. -/
theorem exists_momentMap {r : ℕ} (s h : ℕ) (D : Mat r) (C : PolarControl r) :
    ∃ L : Mat r →ₗ[ℂ] CMatrix (EIndex r (s+h) s D C),
      L 1 = (h:ℂ) • 1 ∧ ∀ v : UnitVec r, L (projMat v.1) = JvMat r (s+h) s D C v := by
  obtain ⟨B, h1, hB⟩ := Moment.exists_reconstruction (s+h) s D C
  obtain ⟨L, hL, hv⟩ := Moment.exists_Fmoment (s+h) D
  refine ⟨(B.flip 1).comp L - (B 1).comp (Moment.retained r s), ?_, ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, hL, Moment.retained_one, map_smul,
      LinearMap.flip_apply, h1]
    rw [Nat.cast_add, add_smul, add_sub_cancel_left]
  · intro v
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, hv, LinearMap.flip_apply,
      Moment.moment_diff B hB]

end

end Decoupling.Achievability
