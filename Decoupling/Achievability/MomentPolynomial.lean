import Decoupling.Achievability.MomentLinear
import Decoupling.Representation.OccupiedDecoder

/-!
# Polynomial matrix coefficients of the determinant-twisted occupied shift

Multiplication by the s-th power of the determinant replaces the inverse
unitary in each retained factor with its adjugate. Evaluation commutes with
the linear descent from the polynomial model and with bilinear reconstruction.
-/

open scoped Matrix
open QIT QIT.TensorPower Decoupling.Representation

namespace Decoupling.Achievability

noncomputable section

namespace Moment

variable {r : ℕ} {I J K : Type}

private abbrev Poly (r : ℕ) := MvPolynomial (Fin r × Fin r) ℂ
private abbrev GroupR (r : ℕ) := Matrix.unitaryGroup (Fin r) ℂ

private def entries (A : GroupR r → CMatrix I) : Prop :=
  ∀ i j, ∃ p : Poly r, ∀ U : GroupR r,
    MvPolynomial.eval (fun ij => U.1 ij.1 ij.2) p = A U i j

private theorem decompose [Fintype I] [DecidableEq I] (A : CMatrix I) :
    A = ∑ x, ∑ y, A x y • Matrix.single x y (1 : ℂ) := by
  simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  exact Matrix.matrix_eq_sum_single A

private theorem linear_entries [Fintype I] [DecidableEq I] {A : GroupR r → CMatrix I}
    (hA : entries A) (L : CMatrix I →ₗ[ℂ] CMatrix J) :
    entries (fun U => L (A U)) := by
  intro i j
  choose p hp using hA
  refine ⟨∑ x, ∑ y, p x y * MvPolynomial.C (L (Matrix.single x y 1) i j), fun U => ?_⟩
  dsimp only
  conv_rhs => rw [decompose (A U)]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, hp, map_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]

private theorem bilinear_entries [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : GroupR r → CMatrix I} {B : GroupR r → CMatrix J}
    (hA : entries A) (hB : entries B) (L : CMatrix I →ₗ[ℂ] CMatrix J →ₗ[ℂ] CMatrix K) :
    entries (fun U => L (A U) (B U)) := by
  intro i j
  choose p hp using hB
  choose q hq using fun x y => linear_entries hA (L.flip (Matrix.single x y 1)) i j
  refine ⟨∑ x, ∑ y, p x y * q x y, fun U => ?_⟩
  dsimp only
  conv_rhs => rw [decompose (B U)]
  simp only [map_sum, map_mul, hp, hq, map_smul, Matrix.sum_apply, LinearMap.flip_apply,
    Matrix.smul_apply, smul_eq_mul]

private theorem polynomial_shift (n : ℕ) (D : Mat r) :
    entries (fun U : GroupR r => shiftMatF r n D U) := by
  obtain ⟨L, _, hL, _⟩ := exists_polyMap n D
  simp_rw [← hL]
  apply linear_entries
  intro x y
  by_cases h : ∀ i, colOf (x i) = colOf (y i)
  · refine ⟨∏ i, MvPolynomial.X (rowOf (x i), rowOf (y i)), fun U => ?_⟩
    simp only [map_prod, MvPolynomial.eval_X, shiftMat, Matrix.of_apply, ite_eq_left h, matEntry]
  · refine ⟨0, fun U => ?_⟩
    simp only [map_zero, shiftMat, Matrix.of_apply, ite_eq_right h]

private theorem eval_adjugate (U : GroupR r) (i j : Fin r) :
    MvPolynomial.eval (fun ij => U.1 ij.1 ij.2)
      ((Matrix.mvPolynomialX (Fin r) (Fin r) ℂ).adjugate i j) =
      U.1.det * star (U.1 j i) := by
  have hu : U.1ᴴ * U.1 = 1 := U.property.1
  have hadj : U.1.adjugate = U.1.det • U.1ᴴ := by
    calc
      _ = U.1ᴴ * (U.1 * U.1.adjugate) := by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  let e := MvPolynomial.eval (R := ℂ) (fun ij : Fin r × Fin r => U.1 ij.1 ij.2)
  change e.mapMatrix (Matrix.mvPolynomialX (Fin r) (Fin r) ℂ).adjugate i j = _
  rw [RingHom.map_adjugate, Matrix.mvPolynomialX_mapMatrix_eval, hadj, Matrix.smul_apply,
    Matrix.conjTranspose_apply, smul_eq_mul]

private theorem polynomial_adjoint (r s : ℕ) :
    entries (fun U : GroupR r => U.1.det ^ s • (diagUnitaryMatrix r s U)ᴴ) := by
  intro x y
  refine ⟨∏ i : Fin s, (Matrix.mvPolynomialX (Fin r) (Fin r) ℂ).adjugate (x i) (y i),
    fun U => ?_⟩
  simp only [map_prod, eval_adjugate, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Matrix.smul_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, diagUnitaryMatrix_apply, star_prod]

private theorem twisted_entries (n s : ℕ) (D : Mat r) (C : PolarControl r) :
    entries (fun U : GroupR r => U.1.det ^ s • shiftMatE r n s D C U) := by
  obtain ⟨B, _, hB⟩ := exists_reconstruction n s D C
  have h := bilinear_entries (polynomial_shift n D) (polynomial_adjoint r s) B
  simpa only [map_smul, hB] using h

end Moment

/-- Matrix coefficients of a fixed left multiple of the occupied action become
polynomials in the unitary entries after the determinant twist. -/
theorem exists_occupiedShift_polynomial {r : ℕ} (s h : ℕ) (D : Mat r) (C : PolarControl r)
    (P : CMatrix (EIndex r (s+h) s D C)) (i j : EIndex r (s+h) s D C) :
    ∃ p : MvPolynomial (Fin r × Fin r) ℂ, ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      MvPolynomial.eval (fun ij => U.1 ij.1 ij.2) p =
        U.1.det ^ s * (P * (occupiedShift s h D C U).1) i j := by
  let L : CMatrix (EIndex r (s+h) s D C) →ₗ[ℂ] CMatrix (EIndex r (s+h) s D C) :=
    { toFun := fun X => P * X
      map_add' := Matrix.mul_add P
      map_smul' := fun c X => Matrix.mul_smul P c X }
  obtain ⟨p, hp⟩ := Moment.linear_entries (Moment.twisted_entries (s+h) s D C) L i j
  refine ⟨p, fun U => ?_⟩
  rw [hp]
  change (P * (U.1.det ^ s • shiftMatE r (s+h) s D C U)) i j = _
  rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  rfl

end

end Decoupling.Achievability
