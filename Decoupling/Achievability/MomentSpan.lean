import Decoupling.Achievability.Generator

/-!
# Recovering the occupied action from the columns of the intertwiner

Even when the isometry W has proper range, all its slices together span E.
This gives a bilinear reconstruction of the E-action from the F-action and
the inverse action on the retained sites.
-/

open scoped Matrix InnerProductSpace
open QIT QIT.TensorPower Decoupling.Representation

namespace Decoupling.Achievability.Moment

noncomputable section

variable {r n s : ℕ} {D : Mat r} {C : PolarControl r}

private def columns (n s : ℕ) (D : Mat r) (C : PolarControl r) :
    CMatrix (EIndex r n s D C) →ₗ[ℂ]
      Matrix (EIndex r n s D C × Word r s) (FIndex r n D × Word r s) ℂ where
  toFun X := Matrix.kronecker X (1 : CMatrix (Word r s)) * Wmat r n s D C
  map_add' X Y := by
    unfold Matrix.kronecker
    rw [Matrix.add_kronecker, Matrix.add_mul]
  map_smul' c X := by
    unfold Matrix.kronecker
    rw [Matrix.smul_kronecker, Matrix.smul_mul, RingHom.id_apply]

private theorem slices_span (g : Register r →ₗ[ℂ] ℂ)
    (hg : ∀ (α β : Word r s) (ι : FIndex r n D),
      g (regMul (mulEntry r s C α β) (measurable_mulEntry r s C α β) 1
        (norm_mulEntry_le r s C α β) (bF r n D ι)) = 0)
    (x : Register r) (hx : x ∈ regE r n s D C) : g x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨α, β, f, hf, rfl⟩
    have hsum := congrArg (fun v : regF r n D => (v : Register r))
      ((bF r n D).sum_repr' (𝕜 := ℂ) ⟨f, hf⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
    rw [← hsum]
    simp only [map_sum, map_smul, hg, smul_zero, Finset.sum_const_zero]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

private theorem columns_ker (n s : ℕ) (D : Mat r) (C : PolarControl r) :
    LinearMap.ker (columns n s D C) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro X hX
  change Matrix.kronecker X (1 : CMatrix (Word r s)) * Wmat r n s D C = 0 at hX
  ext i j
  let g : Register r →ₗ[ℂ] ℂ :=
    ∑ k, X i k • (innerSL ℂ ((bE r n s D C k : regE r n s D C) : Register r)).toLinearMap
  have h := slices_span (n := n) (D := D) (s := s) (C := C) g (by
    intro α β ι
    have hm := congrFun (congrFun hX (i, α)) (ι, β)
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker,
      Matrix.kroneckerMap_apply, Matrix.one_apply, g, LinearMap.sum_apply, Wmat] using hm)
    (bE r n s D C j) (bE r n s D C j).property
  simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, ← Submodule.coe_inner, OrthonormalBasis.inner_eq_ite] at h
  simpa using h

/-- The slices of the intertwiner determine any matrix on E by a linear map. -/
theorem exists_columns_inverse (n s : ℕ) (D : Mat r) (C : PolarControl r) :
    ∃ G : Matrix (EIndex r n s D C × Word r s) (FIndex r n D × Word r s) ℂ →ₗ[ℂ]
      CMatrix (EIndex r n s D C), ∀ X : CMatrix (EIndex r n s D C),
      G (Matrix.kronecker X (1 : CMatrix (Word r s)) * Wmat r n s D C) = X := by
  obtain ⟨G, hG⟩ := (columns n s D C).exists_leftInverse_of_injective (columns_ker n s D C)
  exact ⟨G, fun X => DFunLike.congr_fun hG X⟩

private def sandwich {E F Y : Type} [Fintype E] [DecidableEq E] [Fintype F]
    [DecidableEq Y] [Fintype Y] (W : Matrix (E × Y) (F × Y) ℂ)
    (G : Matrix (E × Y) (F × Y) ℂ →ₗ[ℂ] CMatrix E) :
    CMatrix F →ₗ[ℂ] CMatrix Y →ₗ[ℂ] CMatrix E where
  toFun X := {
    toFun := fun Y' => G (Matrix.kronecker (1 : CMatrix E) Y' *
      (W * Matrix.kronecker X (1 : CMatrix Y)))
    map_add' := by
      intros
      unfold Matrix.kronecker
      rw [Matrix.kronecker_add, Matrix.add_mul, map_add]
    map_smul' := by
      intros
      unfold Matrix.kronecker
      rw [Matrix.kronecker_smul, Matrix.smul_mul, map_smul, RingHom.id_apply] }
  map_add' := by
    intros
    ext1
    simp only [Matrix.kronecker, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      Matrix.add_kronecker, Matrix.mul_add, map_add]
  map_smul' := by
    intros
    ext1
    simp only [Matrix.kronecker, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      Matrix.smul_kronecker, Matrix.mul_smul, map_smul, RingHom.id_apply]

/-- A fixed bilinear map recovers the full action from the intertwining identity. -/
theorem exists_reconstruction (n s : ℕ) (D : Mat r) (C : PolarControl r) :
    ∃ B : CMatrix (FIndex r n D) →ₗ[ℂ] CMatrix (Word r s) →ₗ[ℂ] CMatrix (EIndex r n s D C),
      B 1 1 = 1 ∧ ∀ V : Matrix.unitaryGroup (Fin r) ℂ,
        B (shiftMatF r n D V) (diagUnitaryMatrix r s V)ᴴ = shiftMatE r n s D C V := by
  obtain ⟨G, hinv⟩ := exists_columns_inverse n s D C
  refine ⟨sandwich (Wmat r n s D C) G, ?_, ?_⟩
  · change G (Matrix.kronecker (1 : CMatrix (EIndex r n s D C)) (1 : CMatrix (Word r s)) *
      (Wmat r n s D C * Matrix.kronecker (1 : CMatrix (FIndex r n D))
        (1 : CMatrix (Word r s)))) = 1
    unfold Matrix.kronecker at hinv ⊢
    rw [Matrix.one_kronecker_one (m := FIndex r n D), Matrix.mul_one, hinv]
  · intro V
    change G (Matrix.kronecker (1 : CMatrix (EIndex r n s D C)) (diagUnitaryMatrix r s V)ᴴ *
      (Wmat r n s D C * Matrix.kronecker (shiftMatF r n D V) (1 : CMatrix (Word r s)))) = _
    have hid : (diagUnitaryMatrix r s V)ᴴ * diagUnitaryMatrix r s V = 1 :=
      diagUnitaryMatrix_star_mul_self r s V
    rw [← PiE_mul_Wmat, ← Matrix.mul_assoc]
    unfold Matrix.kronecker at hinv ⊢
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hid, hinv]

end

end Decoupling.Achievability.Moment
