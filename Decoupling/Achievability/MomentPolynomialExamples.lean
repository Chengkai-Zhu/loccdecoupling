import Decoupling.Achievability.MomentPolynomial

open QIT Decoupling.Achievability Decoupling.Representation

/-- The same determinant twist gives a polynomial for the entire block character. -/
example {r : ℕ} (s h : ℕ) (D : Mat r) (C : PolarControl r)
    (P : CMatrix (EIndex r (s+h) s D C)) :
    ∃ p : MvPolynomial (Fin r × Fin r) ℂ, ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      MvPolynomial.eval (fun ij => U.1 ij.1 ij.2) p =
        U.1.det ^ s * (P * (occupiedShift s h D C U).1).trace := by
  choose p hp using fun i => exists_occupiedShift_polynomial s h D C P i i
  refine ⟨∑ i, p i, fun U => ?_⟩
  simp only [map_sum, hp, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]

#print axioms Decoupling.Achievability.exists_occupiedShift_polynomial
