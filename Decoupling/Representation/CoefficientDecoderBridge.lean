import Decoupling.Representation.CoefficientDecoder

/-!
# Decoding and matrix coefficients

A row supported by the maximal decoder factors through its amplified target.
Together with the orthogonal lift this gives an exact test for arbitrary matrices.
-/

open scoped MatrixOrder ComplexOrder
open QIT Matrix Decoupling.Achievability

namespace Decoupling.Representation

noncomputable section

variable {G X Y : Type} [Group G] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable (L : G →* Matrix.unitaryGroup X ℂ) (U : G →* Matrix.unitaryGroup Y ℂ)

/-- Every coefficient supported on the decoder is a linear combination of
target coefficients, with no multiplicity factor in the generating set. -/
theorem coefficient_mem_of_mul_decoderProjection_eq (P : CMatrix X)
    (hp : P * decoderProjection L U = P) (i j : X) :
    (fun g ↦ (P * (L g).1) i j) ∈ Submodule.span ℂ
      (Set.range fun ab : Y × Y ↦ fun g ↦ (U g).1 ab.1 ab.2) := by
  let J := maximalDecoder L U
  let A := P * Jᴴ
  let K := DecoderLabel L U
  let S := Submodule.span ℂ (Set.range fun ab : Y × Y ↦ fun g ↦ (U g).1 ab.1 ab.2)
  have hA : A * J = P := by
    unfold A
    rw [Matrix.mul_assoc]
    exact hp
  have he (g : G) : P * (L g).1 = A * Matrix.kronecker (U g).1 (1 : CMatrix K) * J := by
    rw [Matrix.mul_assoc, maximalDecoder_intertwines, ← Matrix.mul_assoc, hA]
  have hsum : (fun g ↦ (P * (L g).1) i j) =
      ∑ b : Y × K, ∑ a : Y × K,
        (A i a * (1 : CMatrix K) a.2 b.2 * J b j) • (fun g ↦ (U g).1 a.1 b.1) := by
    funext g
    rw [he]
    simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.kronecker, Matrix.kroneckerMap_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hsum]
  exact S.sum_mem fun b _ ↦ S.sum_mem fun a _ ↦ S.smul_mem _
    (Submodule.subset_span ⟨(a.1, b.1), rfl⟩)

/-- The decoder fixes a matrix on the right precisely when every coefficient of
its product with the source representation belongs to the target span. -/
theorem mul_decoderProjection_eq_iff_coefficients_mem (P : CMatrix X) :
    P * decoderProjection L U = P ↔
      ∀ i j, (fun g ↦ (P * (L g).1) i j) ∈ Submodule.span ℂ
        (Set.range fun ab : Y × Y ↦ fun g ↦ (U g).1 ab.1 ab.2) :=
  ⟨coefficient_mem_of_mul_decoderProjection_eq L U P,
    mul_decoderProjection_eq_of_coefficients_mem L U P⟩

/-- Put a left failure support equation into the orientation used for row coefficients. -/
theorem mul_decoderProjection_eq_zero_of_failure {P : CMatrix X} (hP : 0 ≤ P)
    (hf : (1 - decoderProjection L U) * P = P) : P * decoderProjection L U = 0 := by
  have hz : decoderProjection L U * P = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at hf
    exact hf
  have hd : (decoderProjection L U)ᴴ = decoderProjection L U :=
    (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian.eq
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hd,
    (Matrix.nonneg_iff_posSemidef.mp hP).isHermitian.eq] using congrArg Matrix.conjTranspose hz

/-- A nonzero positive block with the left support equation supplied by
`occupied_failure_decomposition` has a coefficient outside the target span. -/
theorem occupied_exists_coefficient_notMem_of_failure {r : ℕ} (s h : ℕ)
    (D : Mat r) (C : PolarControl r) (P : CMatrix (EIndex r (s+h) s D C))
    (hP : 0 ≤ P) (hne : P ≠ 0) (hf : (1 - occupiedProjection s h D C) * P = P) :
    ∃ i j, (fun U ↦ (P * (occupiedShift s h D C U).1) i j) ∉ Submodule.span ℂ
      (Set.range fun ab : Word r h × Word r h ↦ fun U ↦ diagUnitaryMatrix r h U ab.1 ab.2) :=
  occupied_exists_coefficient_notMem s h D C P hne
    (mul_decoderProjection_eq_zero_of_failure (occupiedShift s h D C)
      (diagUnitaryGroupHom r h) hP hf)

end

end Decoupling.Representation
