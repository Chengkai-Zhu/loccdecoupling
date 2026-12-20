import QIT.States.Schatten
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# A maximal decoder for finite-dimensional unitary representations

Stack a basis of all intertwiners from the occupied representation to the
vacant sites and take the polar partial isometry. Its initial projection
captures every possible intertwiner. Neither irreducible decomposition nor
a choice of highest-weight labels enters the construction.
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.Representation

noncomputable section

variable {G X Y : Type} [Group G] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private theorem invSqrt_commute {M B : CMatrix X} (hM : M.IsHermitian) (h : Commute M B) :
    Commute (psdInvSqrt M hM) B := by
  let f : ℝ → ℝ := fun t ↦ if 0 < t then Real.rpow t (-(1:ℝ)/2) else 0
  have he : cfc f M = psdInvSqrt M hM := by
    rw [hM.cfc_eq]
    simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, psdInvSqrt, f,
      Function.comp_def, apply_ite]
  rw [← he]
  exact h.cfc_real f

omit [DecidableEq Y] in
private theorem polar_initial (A : Matrix Y X ℂ) :
    let R := psdInvSqrt (Aᴴ * A) (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
    let J := A * R
    Jᴴ * J ≤ 1 ∧ (Jᴴ * J) * (Jᴴ * J) = Jᴴ * J ∧ A * (Jᴴ * J) = A := by
  let M := Aᴴ * A
  have hM : M.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  let R := psdInvSqrt M hM.isHermitian
  let P := R * M * R
  have he : (A * R)ᴴ * (A * R) = P := by
    rw [Matrix.conjTranspose_mul, show Rᴴ = R from (psdInvSqrt_isHermitian _ _).eq]
    simp only [P, M, Matrix.mul_assoc]
  change (A * R)ᴴ * (A * R) ≤ 1 ∧ _ ∧ _
  rw [he]
  refine ⟨psdInvSqrt_support_le_one hM, psdInvSqrt_support_idempotent hM, ?_⟩
  have hfix : M * P = M := supportProjector_right_fixes_of_supports hM (Matrix.Supports.refl M)
  have hz : A * (P - 1) = 0 := (Matrix.conjTranspose_mul_self_mul_eq_zero A _).mp
    (show M * (P - 1) = 0 by rw [Matrix.mul_sub, Matrix.mul_one, hfix, sub_self])
  rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hz

variable (L : G →* Matrix.unitaryGroup X ℂ) (U : G →* Matrix.unitaryGroup Y ℂ)

/-- The linear subspace of rectangular intertwiners. -/
def decoderMaps : Submodule ℂ (Matrix Y X ℂ) where
  carrier := {T | ∀ g, (U g).1 * T = T * (L g).1}
  add_mem' := by
    intro A B ha hb g
    rw [Matrix.mul_add, Matrix.add_mul, ha g, hb g]
  zero_mem' := by intro g; rw [Matrix.mul_zero, Matrix.zero_mul]
  smul_mem' := by
    intro c A ha g
    rw [Matrix.mul_smul, Matrix.smul_mul, ha g]

/-- Multiplicity labels for the copies of the vacant-site representation. -/
abbrev DecoderLabel := Fin (Module.finrank ℂ (decoderMaps L U))

private def decoderBasis := Module.finBasis ℂ (decoderMaps L U)

private def decoderStack : Matrix (Y × DecoderLabel L U) X ℂ :=
  Matrix.of fun y x ↦ ((decoderBasis L U y.2).1) y.1 x

private theorem stack_intertwines (g : G) :
    Matrix.kronecker (U g).1 (1 : CMatrix (DecoderLabel L U)) * decoderStack L U =
      decoderStack L U * (L g).1 := by
  ext ⟨y,i⟩ x
  have e := congrArg (fun A : Matrix Y X ℂ ↦ A y x) ((decoderBasis L U i).2 g)
  simpa [decoderStack, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Matrix.one_apply] using e

private theorem stack_full (P : CMatrix X) (h : decoderStack L U * P = decoderStack L U)
    (T : Matrix Y X ℂ) (ht : ∀ g, (U g).1 * T = T * (L g).1) : T * P = T := by
  let t : decoderMaps L U := ⟨T, ht⟩
  let b := decoderBasis L U
  have hb (i : DecoderLabel L U) : (b i).1 * P = (b i).1 := by
    ext y x
    exact congrArg (fun A : Matrix (Y × DecoderLabel L U) X ℂ ↦ A (y,i) x) h
  have he : ∑ i, b.repr t i • (b i).1 = T := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply, t] using congrArg (decoderMaps L U).subtype (b.sum_repr t)
  rw [← he, Matrix.sum_mul]
  simp only [Matrix.smul_mul, hb]

private theorem gram_commute (A : Matrix Y X ℂ) (V : Matrix.unitaryGroup X ℂ)
    (W : Matrix.unitaryGroup Y ℂ) (hi : W.1 * A = A * V.1) :
    Commute (Aᴴ * A) V.1 := by
  have e := congrArg (fun M : Matrix Y X ℂ ↦ Mᴴ * M) hi
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc] at e
  rw [← Matrix.mul_assoc W.1ᴴ, show W.1ᴴ * W.1 = 1 from W.2.1, Matrix.one_mul] at e
  change Aᴴ * A * V.1 = V.1 * (Aᴴ * A)
  conv_rhs => rw [e]
  rw [← Matrix.mul_assoc V.1, show V.1 * V.1ᴴ = 1 from V.2.2, Matrix.one_mul,
    Matrix.mul_assoc]

/-- The partial isometry extended by zero on its kernel. -/
def maximalDecoder : Matrix (Y × DecoderLabel L U) X ℂ :=
  let A := decoderStack L U
  A * psdInvSqrt (Aᴴ * A) (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian

/-- The full subspace admitting a decoder into copies of the target representation. -/
def decoderProjection : CMatrix X := (maximalDecoder L U)ᴴ * maximalDecoder L U

theorem decoderProjection_le_one : decoderProjection L U ≤ 1 :=
  (polar_initial (decoderStack L U)).1

theorem decoderProjection_idempotent :
    decoderProjection L U * decoderProjection L U = decoderProjection L U :=
  (polar_initial (decoderStack L U)).2.1

theorem intertwiner_fixes_decoderProjection (T : Matrix Y X ℂ)
    (ht : ∀ g, (U g).1 * T = T * (L g).1) : T * decoderProjection L U = T :=
  stack_full L U _ (polar_initial (decoderStack L U)).2.2 T ht

theorem maximalDecoder_intertwines (g : G) :
    Matrix.kronecker (U g).1 (1 : CMatrix (DecoderLabel L U)) * maximalDecoder L U =
      maximalDecoder L U * (L g).1 := by
  let W : Matrix.unitaryGroup (Y × DecoderLabel L U) ℂ :=
    ⟨_, Matrix.kronecker_mem_unitary (U g).2
      (show (1 : CMatrix (DecoderLabel L U)) ∈ Matrix.unitaryGroup _ ℂ from
        (1 : Matrix.unitaryGroup (DecoderLabel L U) ℂ).2)⟩
  have hc := gram_commute (decoderStack L U) (L g) W (stack_intertwines L U g)
  have he := invSqrt_commute (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian hc
  unfold maximalDecoder
  dsimp only
  rw [← Matrix.mul_assoc, stack_intertwines, Matrix.mul_assoc, ← he.eq, Matrix.mul_assoc]

theorem decoderProjection_commute (g : G) :
    Commute (decoderProjection L U) (L g).1 := by
  let W : Matrix.unitaryGroup (Y × DecoderLabel L U) ℂ :=
    ⟨_, Matrix.kronecker_mem_unitary (U g).2
      (show (1 : CMatrix (DecoderLabel L U)) ∈ Matrix.unitaryGroup _ ℂ from
        (1 : Matrix.unitaryGroup (DecoderLabel L U) ℂ).2)⟩
  exact gram_commute _ (L g) W (maximalDecoder_intertwines L U g)

/-- An arbitrary decoder with a multiplicity register vanishes on the
failure subspace of the maximal decoder. -/
theorem amplified_intertwiner_fixes_decoderProjection {K : Type} [Fintype K] [DecidableEq K]
    (T : Matrix (Y × K) X ℂ)
    (ht : ∀ g, Matrix.kronecker (U g).1 (1 : CMatrix K) * T = T * (L g).1) :
    T * decoderProjection L U = T := by
  ext ⟨y,i⟩ x
  let A : Matrix Y X ℂ := Matrix.of fun z w ↦ T (z,i) w
  have ha (g : G) : (U g).1 * A = A * (L g).1 := by
    ext z w
    have e := congrArg (fun M : Matrix (Y × K) X ℂ ↦ M (z,i) w) (ht g)
    simpa [A, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker,
      Matrix.kroneckerMap_apply, Matrix.one_apply] using e
  exact congrArg (fun B : Matrix Y X ℂ ↦ B y x) (intertwiner_fixes_decoderProjection L U A ha)

end

end Decoupling.Representation
