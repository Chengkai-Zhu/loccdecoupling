import Decoupling.Achievability.PolarControl

/-!
Regression checks for the polar control: the interface, the null-set and
equivariance theorems restated verbatim, the fields of the canonical
inhabitant, and the trivial unitary.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix Topology Classical Pointwise

open MeasureTheory Metric Set Filter

namespace Decoupling.Achievability

#check PolarControl
#check sphereControl_polarControl
#check sphereMeasure_det_eq_zero
#check ae_isUnit_sphereMeasure
#check sphereControl_equiv_of_isUnit
#check sphereControl_equiv

/-- The singular matrices form a null set, restated verbatim. -/
example (r : ℕ) : sphereMeasure r {A : MatSphere r | A.1.det = 0} = 0 :=
  sphereMeasure_det_eq_zero r

/-- Almost every sphere point is invertible, restated verbatim. -/
example (r : ℕ) : ∀ᵐ A ∂sphereMeasure r, IsUnit A.1 :=
  ae_isUnit_sphereMeasure r

/-- Equivariance on the invertible locus, restated verbatim. -/
example {r : ℕ} (V : Matrix.unitaryGroup (Fin r) ℂ) (A : MatSphere r) (hA : IsUnit A.1) :
    sphereControl (mulLeft r V⁻¹ A) = V⁻¹ * sphereControl A :=
  sphereControl_equiv_of_isUnit V A hA

/-- Almost-everywhere equivariance, restated verbatim. -/
example {r : ℕ} (V : Matrix.unitaryGroup (Fin r) ℂ) :
    ∀ᵐ A ∂sphereMeasure r, sphereControl (mulLeft r V⁻¹ A) = V⁻¹ * sphereControl A :=
  sphereControl_equiv V

/-- The trivial unitary is an instance of the almost-everywhere equivariance. -/
example (r : ℕ) :
    ∀ᵐ A ∂sphereMeasure r, sphereControl (mulLeft r 1⁻¹ A) = 1⁻¹ * sphereControl A :=
  sphereControl_equiv 1

/-- The canonical inhabitant has the canonical control. -/
example (r : ℕ) : (sphereControl_polarControl r).control = sphereControl := rfl

/-- Its maximization field is the one of the interface. -/
example (r : ℕ) (A : MatSphere r) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    polarObjective A.1 U ≤ polarObjective A.1 ((sphereControl_polarControl r).control A) :=
  (sphereControl_polarControl r).hmax A U

end Decoupling.Achievability
