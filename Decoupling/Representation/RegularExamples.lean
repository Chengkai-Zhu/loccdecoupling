import Decoupling.Representation.RegularQuotient

/-! Regression checks for extension from the unitary phase restrictions. -/

open Matrix MvPolynomial

namespace Decoupling.Representation

-- Equality of restrictions to the unitary group already implies equality
-- of polynomials, even for terms of several different degrees.
example {r : ℕ} (P Q : MvPolynomial (Fin r × Fin r) ℂ)
    (h : ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      eval (fun ij ↦ U.1 ij.1 ij.2) P = eval (fun ij ↦ U.1 ij.1 ij.2) Q) :
    P = Q := by
  apply sub_eq_zero.mp
  apply polynomial_zero_of_unitary
  intro U
  rw [map_sub, h, sub_self]

-- In one dimension a positive determinant twist forces vanishing at the
-- unique singular matrix. Only phase-circle identities are assumed.
example (s : ℕ) (hs : 0 < s) (P : MvPolynomial (Fin 1 × Fin 1) ℂ)
    (h : ∀ (U V : Matrix.unitaryGroup (Fin 1) ℂ) (i : Fin 1), ∃ q : Polynomial ℂ,
      ∀ z : ℂ, ‖z‖ = 1 →
      eval (fun ij ↦ (U.1 * (1 + (z-1) • Matrix.single i i (1 : ℂ)) * V.1) ij.1 ij.2) P =
        z^s * q.eval z) : eval (fun _ ↦ 0) P = 0 := by
  obtain ⟨Q,hQ⟩ := exists_regular_quotient s P h
  simpa [zero_pow hs.ne'] using hQ 0

-- A polynomial without a denominator also passes the coordinate-line test.
example {σ : Type} [Fintype σ] [DecidableEq σ] (P : MvPolynomial σ ℂ) :
    (1 : MvPolynomial σ ℂ) ∣ P := by
  apply dvd_of_coordinateLine_dvd _ _ one_ne_zero
  intro x _ i
  simp [coordinateLine]

#print axioms polynomial_eq_of_nonzero
#print axioms coordinateLine
#print axioms coordinateLine_eval
#print axioms dvd_of_coordinateLine_dvd
#print axioms infinite_unit_phases
#print axioms polynomial_zero_of_unitary
#print axioms exists_regular_quotient_of_scalings
#print axioms exists_regular_quotient

end Decoupling.Representation
