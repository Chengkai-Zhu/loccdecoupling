import Decoupling.Representation.CoefficientDecoderBridge
import Decoupling.Representation.CoefficientHomogeneous

/-!
# Polynomial criterion for the occupied decoder

The occupied representation has a single central weight. Consequently its
coefficients are decodable exactly when they extend to polynomials on all
complex matrices. No degree constraint on the extensions is needed.
-/

open Decoupling.Achievability QIT

namespace Decoupling.Representation

noncomputable section

variable {r s h : ℕ}

/-- A coefficient in the collective span has a polynomial extension. -/
theorem exists_polynomial_of_coefficient_mem {f : Matrix.unitaryGroup (Fin r) ℂ → ℂ}
    (hf : f ∈ Submodule.span ℂ (Set.range fun ab : Word r h × Word r h ↦
      fun U ↦ diagUnitaryMatrix r h U ab.1 ab.2)) :
    ∃ p : MvPolynomial (Fin r × Fin r) ℂ,
      ∀ U, MvPolynomial.eval (fun ij ↦ U.1 ij.1 ij.2) p = f U := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨a,b⟩, rfl⟩ := hf
    refine ⟨∏ i, MvPolynomial.X (a i, b i), fun U ↦ ?_⟩
    simp only [map_prod, MvPolynomial.eval_X, diagUnitaryMatrix_apply]
  | zero => exact ⟨0, fun U ↦ map_zero _⟩
  | add f g _ _ hf hg =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨q,hq⟩ := hg
    exact ⟨p + q, fun U ↦ by rw [map_add, hp, hq, Pi.add_apply]⟩
  | smul c f _ hf =>
    obtain ⟨p,hp⟩ := hf
    exact ⟨MvPolynomial.C c * p, fun U ↦ by
      rw [map_mul, MvPolynomial.eval_C, hp, Pi.smul_apply, smul_eq_mul]⟩

/-- The initial projection of the occupied decoder detects exactly the rows
with polynomial matrix coefficients. -/
theorem mul_occupiedProjection_eq_iff_polynomial (s h : ℕ) (D : Mat r) (C : PolarControl r)
    (P : CMatrix (EIndex r (s+h) s D C)) :
    P * occupiedProjection s h D C = P ↔ ∀ i j, ∃ p : MvPolynomial (Fin r × Fin r) ℂ,
      ∀ U : Matrix.unitaryGroup (Fin r) ℂ, MvPolynomial.eval (fun ij ↦ U.1 ij.1 ij.2) p =
        (P * (occupiedShift s h D C U).1) i j := by
  rw [occupiedProjection, mul_decoderProjection_eq_iff_coefficients_mem]
  constructor
  · exact fun hf i j ↦ exists_polynomial_of_coefficient_mem (h := h) (hf i j)
  intro hf i j
  obtain ⟨p,hp⟩ := hf i j
  refine coefficient_mem_of_scaling (h := h) _ p hp ?_
  intro U V z hz hv
  have he : V = phaseUnitary z hz * U := by
    apply Subtype.ext
    change V.1 = (z • (1 : Mat r)) * U.1
    rw [Matrix.smul_mul, Matrix.one_mul, hv]
  have hphase : (occupiedShift s h D C (phaseUnitary z hz)).1 = z ^ h • 1 :=
    shiftMatE_phaseUnitary r s h D C z hz
  rw [he, map_mul]
  change (P * ((occupiedShift s h D C (phaseUnitary z hz)).1 *
    (occupiedShift s h D C U).1)) i j = _
  rw [hphase, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

end

end Decoupling.Representation
