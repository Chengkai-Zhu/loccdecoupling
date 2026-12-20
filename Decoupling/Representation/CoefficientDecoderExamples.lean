import Decoupling.Representation.CoefficientDecoderPolynomial

open scoped MatrixOrder ComplexOrder
open Decoupling.Achievability QIT

namespace Decoupling.Representation

variable {r s h : ℕ} (D : Mat r) (C : PolarControl r)

-- All entries on the successful component have polynomial extensions.
example (i j : EIndex r (s+h) s D C) :
    ∃ p : MvPolynomial (Fin r × Fin r) ℂ, ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      MvPolynomial.eval (fun ij ↦ U.1 ij.1 ij.2) p =
        (occupiedProjection s h D C * (occupiedShift s h D C U).1) i j :=
  (mul_occupiedProjection_eq_iff_polynomial s h D C _).mp
    (decoderProjection_idempotent _ _) i j

-- On a nonzero failure block at least one entry has no polynomial extension.
example (P : CMatrix (EIndex r (s+h) s D C)) (hP : 0 ≤ P) (hne : P ≠ 0)
    (hf : (1 - occupiedProjection s h D C) * P = P) :
    ∃ i j, ¬ ∃ p : MvPolynomial (Fin r × Fin r) ℂ, ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      MvPolynomial.eval (fun ij ↦ U.1 ij.1 ij.2) p = (P * (occupiedShift s h D C U).1) i j := by
  have hz := mul_decoderProjection_eq_zero_of_failure (occupiedShift s h D C)
    (diagUnitaryGroupHom r h) hP hf
  apply Classical.byContradiction
  intro hi
  apply hne
  have hall := fun i ↦ not_exists_not.mp (not_exists.mp hi i)
  exact ((mul_occupiedProjection_eq_iff_polynomial s h D C P).mpr hall).symm.trans hz

#print axioms mul_decoderProjection_eq_of_coefficients_mem
#print axioms exists_coefficient_notMem
#print axioms occupied_exists_coefficient_notMem
#print axioms coefficient_mem_of_mul_decoderProjection_eq
#print axioms mul_decoderProjection_eq_iff_coefficients_mem
#print axioms mul_decoderProjection_eq_zero_of_failure
#print axioms occupied_exists_coefficient_notMem_of_failure
#print axioms coefficient_mem_of_scaling
#print axioms exists_polynomial_of_coefficient_mem
#print axioms mul_occupiedProjection_eq_iff_polynomial

end Decoupling.Representation
