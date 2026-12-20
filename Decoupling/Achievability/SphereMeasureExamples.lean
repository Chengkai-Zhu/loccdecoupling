import Decoupling.Achievability.SphereMeasure

open scoped BigOperators ComplexOrder Matrix MatrixOrder Topology Classical

open MeasureTheory Metric Set

namespace Decoupling.Achievability

open scoped Matrix.Norms.Frobenius

#check Mat
#check MatSphere
#check sphereMeasure
#check instIsProbabilityMeasureSphereMeasure
#check isProbabilityMeasure_sphereMeasure
#check matWordEquiv
#check wordUnitary
#check mulLeft
#check mulRight
#check conjUnitary
#check adjointSphere
#check measurePreserving_mulLeft
#check measurePreserving_mulRight
#check measurePreserving_conjUnitary
#check measurePreserving_adjointSphere
#check measurePreserving_wordUnitary
#check continuous_matWordEquiv
#check matWordEquiv_norm
#check matWordEquiv_wordUnitary
#check integrable_of_continuous

example (r : ℕ) [NeZero r] : sphereMeasure r univ = 1 := by simp

example {r : ℕ} (hr : 0 < r) : sphereMeasure r univ = 1 := by
  have : IsProbabilityMeasure (sphereMeasure r) := isProbabilityMeasure_sphereMeasure hr
  simp

example (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    MeasurePreserving (mulLeft r U) (sphereMeasure r) (sphereMeasure r) :=
  measurePreserving_mulLeft r U

example (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) (A : MatSphere r) :
    (mulLeft r U A).1 = (U : Mat r) * A.1 := rfl

example (r : ℕ) (A : MatSphere r) : (adjointSphere r A).1 = A.1ᴴ := rfl

example (r : ℕ) (A : Mat r) : ∑ k, ‖matWordEquiv r A k‖ ^ 2 = ‖A‖ ^ 2 :=
  matWordEquiv_norm r A

example (r : ℕ) (U : Matrix.unitaryGroup (Fin (r * r)) ℂ) (A : MatSphere r) :
    matWordEquiv r (wordUnitary r U A).1 = Matrix.mulVec U (matWordEquiv r A.1) :=
  matWordEquiv_wordUnitary r U A

end Decoupling.Achievability
