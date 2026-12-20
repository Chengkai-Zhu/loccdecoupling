import Decoupling.Representation.RegularInterpolation
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# From diagonal scalings to matrix-coordinate lines

When the determinant varies along a coordinate line through an invertible
matrix, that line is a two-sided translate of a single diagonal scaling.
When it is constant, the denominator already stays invertible.
-/

open Matrix MvPolynomial

namespace Decoupling.Representation
noncomputable section

variable {r : ℕ}

private abbrev MatC (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

private theorem det_step (A : MatC r) (ha : A.det ≠ 0) (i j : Fin r) (t : ℂ) :
    (A + t • Matrix.single i j (1 : ℂ)).det = A.det * (1 + t * A⁻¹ j i) := by
  let U := Matrix.single i () t
  let V := Matrix.single () j (1 : ℂ)
  have he : t • (Matrix.single i j 1 : MatC r) = U * V := by
    simp [U,V,Matrix.smul_single]
  rw [he, Matrix.det_add_mul _ _ (isUnit_iff_ne_zero.mpr ha)]
  simp [U, V, mul_comm]

private theorem conjugate_step (A : MatC r) (ha : A.det ≠ 0) (i j : Fin r)
    (hc : A⁻¹ j i ≠ 0) :
    ∃ U V : MatC r, ∀ t : ℂ, A + t • Matrix.single i j (1 : ℂ) =
      U * (1 + ((1 + t * A⁻¹ j i) - 1) • Matrix.single j j (1 : ℂ)) * V := by
  let c := A⁻¹ j i
  let E : MatC r := Matrix.single i j 1
  let F : MatC r := Matrix.single j j 1
  let H := c⁻¹ • (A⁻¹ * E)
  have hh : F * F = F := by simp [F]
  have hh₁ : H * F = H := by simp [H, Matrix.mul_assoc, E, F]
  have hh₂ : F * H = F := by
    unfold H E F
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.single_mul_mul_single,
      Matrix.smul_single, one_mul, mul_one, smul_eq_mul, inv_mul_cancel₀ hc]
  have hh₃ : H * H = H := by
    calc
      H * H = H * F * H := by rw [hh₁]
      _ = H := by rw [Matrix.mul_assoc, hh₂, hh₁]
  have hh₄ : A * H = c⁻¹ • E := by
    unfold H
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),
      Matrix.one_mul]
  let N := H - F
  have hn : N * N = 0 := by
    unfold N
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hh, hh₁, hh₂, hh₃, sub_self, sub_self,
      sub_zero]
  have h₁ : (1 + N) * (1 - N) = 1 := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hn, sub_zero,
      sub_add_cancel]
  have h₂ : (1 + N) * F * (1 - N) = H := by
    unfold N
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.sub_mul, hh, hh₁, add_sub_cancel,
      Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, hh₃, hh₁, sub_self, sub_zero]
  refine ⟨A * (1 + N), 1 - N, fun t ↦ ?_⟩
  change A + t • E = A * (1 + N) * (1 + ((1 + t*c) - 1) • F) * (1 - N)
  rw [Matrix.mul_assoc A, Matrix.mul_assoc A, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.add_mul, Matrix.smul_mul, h₁, h₂, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    hh₄, smul_smul, add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ hc, mul_one]

private def varDet (r : ℕ) : MvPolynomial (Fin r × Fin r) ℂ :=
  (Matrix.of fun i j ↦ X (i,j)).det

private theorem varDet_eval (A : MatC r) :
    eval (fun ij ↦ A ij.1 ij.2) (varDet r) = A.det := by
  rw [varDet, RingHom.map_det]
  congr 1
  ext i j
  simp

private theorem update_entry (x : Fin r × Fin r → ℂ) (i j : Fin r) (t : ℂ) :
    Function.update x (i,j) t = fun ij ↦
      (Matrix.of (Function.curry x) + (t - x (i,j)) • Matrix.single i j (1 : ℂ)) ij.1 ij.2 := by
  funext ⟨a,b⟩
  by_cases h : (a,b) = (i,j)
  · cases h
    simp
  simp [Function.update_of_ne h, show ¬ (i = a ∧ j = b) from
    fun he ↦ h (Prod.ext he.1.symm he.2.symm)]

/-- The matrix-coordinate divisibility test after extension from unitaries. -/
theorem exists_regular_quotient_of_scalings (s : ℕ) (P : MvPolynomial (Fin r × Fin r) ℂ)
    (h : ∀ (U V : Matrix (Fin r) (Fin r) ℂ) (i : Fin r), ∃ q : Polynomial ℂ, ∀ z : ℂ,
      eval (fun ij ↦ (U * (1 + (z-1) • Matrix.single i i (1 : ℂ)) * V) ij.1 ij.2) P =
        z^s * q.eval z) :
    ∃ Q : MvPolynomial (Fin r × Fin r) ℂ, ∀ A : Matrix (Fin r) (Fin r) ℂ,
      eval (fun ij ↦ A ij.1 ij.2) P = A.det^s * eval (fun ij ↦ A ij.1 ij.2) Q := by
  have hd : varDet r ≠ 0 := by
    intro hz
    have h1 := varDet_eval (1 : MatC r)
    simp [hz] at h1
  suffices hh : varDet r ^ s ∣ P by
    obtain ⟨Q,hQ⟩ := hh
    exact ⟨Q,fun A ↦ by rw [hQ, map_mul, map_pow, varDet_eval]⟩
  by_cases hs : s = 0
  · simp [hs]
  apply dvd_of_coordinateLine_dvd _ _ (pow_ne_zero _ hd)
  rintro x hx ⟨i,j⟩
  let A := Matrix.of (Function.curry x)
  have ha : A.det ≠ 0 := by
    intro hz
    apply hx
    rw [map_pow]
    change eval (fun ij ↦ A ij.1 ij.2) (varDet r) ^ s = 0
    rw [varDet_eval, hz]
    exact zero_pow hs
  let z := 1 + (Polynomial.X - Polynomial.C (x (i,j))) * Polynomial.C (A⁻¹ j i)
  have hz (t : ℂ) : z.eval t = 1 + (t - x (i,j)) * A⁻¹ j i := by simp [z]
  have hd' (t : ℂ) : (coordinateLine x (i,j) (varDet r ^ s)).eval t =
      (A.det * z.eval t)^s := by
    rw [coordinateLine_eval, map_pow, update_entry, varDet_eval, det_step _ ha, hz]
  by_cases hc : A⁻¹ j i = 0
  · refine ⟨Polynomial.C ((A.det^s)⁻¹) * coordinateLine x (i,j) P, Polynomial.funext fun t ↦ ?_⟩
    rw [Polynomial.eval_mul, hd', hz, hc, mul_zero, add_zero, mul_one, Polynomial.eval_mul,
      Polynomial.eval_C, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero s ha), one_mul]
  obtain ⟨U,V,hUV⟩ := conjugate_step A ha i j hc
  obtain ⟨q,hq⟩ := h U V j
  refine ⟨Polynomial.C ((A.det^s)⁻¹) * q.comp z, Polynomial.funext fun t ↦ ?_⟩
  rw [Polynomial.eval_mul, hd', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    coordinateLine_eval, update_entry, hUV, hq, hz, mul_pow]
  field_simp

end
end Decoupling.Representation
