import Decoupling.Achievability.OccupiedRegisterCounterexample

/-!
Regression checks for the occupied-register counterexample: the public
interface, the counterexample theorems restated verbatim, and concrete
evaluations at `r = 2`, `n = 0`, `s = 1`.
-/

open scoped Matrix.Norms.Frobenius MatrixOrder BigOperators ComplexOrder Matrix
  InnerProductSpace

open Decoupling.Representation MeasureTheory Metric Set QIT

namespace Decoupling.Achievability

noncomputable section

#check unitaryPositiveCompacts
#check unitaryHaar
#check isProbabilityMeasure_unitaryHaar
#check finrank_regF_two_zero
#check sphereControl_diagonal_independent
#check two_le_finrank_regE_two_zero_one
#check finrank_regF_lt_finrank_regE
#check Wmat_mul_conjTranspose_ne_one_two_zero_one

/-- The positive compact set is available in the required type. -/
example (r : ℕ) [Nonempty (Fin r)] :
    TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin r) ℂ) :=
  unitaryPositiveCompacts r

/-- The Haar measure has the required type. -/
example (r : ℕ) [Nonempty (Fin r)] :
    Measure (Matrix.unitaryGroup (Fin r) ℂ) :=
  unitaryHaar r

/-- The Haar measure is a probability measure. -/
example (r : ℕ) [Nonempty (Fin r)] : IsProbabilityMeasure (unitaryHaar r) :=
  inferInstance

/-- The measure of the whole unitary group is one. -/
example : unitaryHaar (r := 2) Set.univ = 1 :=
  measure_univ

/-- The positive compact set is the whole unitary group. -/
example :
    (unitaryPositiveCompacts 2 : Set (Matrix.unitaryGroup (Fin 2) ℂ)) = Set.univ :=
  rfl

/-- At `n = 0`, `F` is one-dimensional. -/
example (D : Mat 2) : Module.finrank ℂ (regF 2 0 D) = 1 :=
  finrank_regF_two_zero D

/-- The diagonal entries of the canonical polar factor are independent,
restated verbatim. -/
example (c₀ c₁ : ℂ)
    (h : (fun A : MatSphere 2 =>
      c₀ * mulEntry 2 1 (sphereControl_polarControl 2) (fun _ : Fin 1 => (0 : Fin 2))
        (fun _ : Fin 1 => (0 : Fin 2)) A +
      c₁ * mulEntry 2 1 (sphereControl_polarControl 2) (fun _ : Fin 1 => (1 : Fin 2))
        (fun _ : Fin 1 => (1 : Fin 2)) A) =ᵐ[sphereMeasure 2] 0) :
    c₀ = 0 ∧ c₁ = 0 :=
  sphereControl_diagonal_independent c₀ c₁ h

/-- In particular `dim E ≥ 2`, restated verbatim. -/
example (D : Mat 2) :
    2 ≤ Module.finrank ℂ (regE 2 0 1 D (sphereControl_polarControl 2)) :=
  two_le_finrank_regE_two_zero_one D

/-- The strict dimension inequality `dim F < dim E`. -/
example (D : Mat 2) :
    Module.finrank ℂ (regF 2 0 D) <
      Module.finrank ℂ (regE 2 0 1 D (sphereControl_polarControl 2)) :=
  finrank_regF_lt_finrank_regE D

/-- The converse isometry law fails. -/
example (D : Mat 2) :
    Wmat 2 0 1 D (sphereControl_polarControl 2) *
      (Wmat 2 0 1 D (sphereControl_polarControl 2))ᴴ ≠ 1 :=
  Wmat_mul_conjTranspose_ne_one_two_zero_one D

/-- Concrete instance at `D = 0`. -/
example : Module.finrank ℂ (regF 2 0 0) = 1 :=
  finrank_regF_two_zero 0

example : 2 ≤ Module.finrank ℂ (regE 2 0 1 0 (sphereControl_polarControl 2)) :=
  two_le_finrank_regE_two_zero_one 0

#print axioms unitaryPositiveCompacts
#print axioms unitaryHaar
#print axioms isProbabilityMeasure_unitaryHaar
#print axioms finrank_regF_two_zero
#print axioms sphereControl_diagonal_independent
#print axioms two_le_finrank_regE_two_zero_one
#print axioms finrank_regF_lt_finrank_regE
#print axioms Wmat_mul_conjTranspose_ne_one_two_zero_one

end

end Decoupling.Achievability
