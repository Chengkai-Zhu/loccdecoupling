import Decoupling.Achievability.SymmetricMoment

open scoped BigOperators ComplexOrder MatrixOrder Topology Classical

open MeasureTheory Metric Set

namespace Decoupling.Achievability

open scoped Matrix.Norms.Frobenius

#check tensorPowerProjector
#check symDim
#check integral_tensorPowerProjector_of
#check integral_tensorPowerProjector_apply_of
#check integral_tensorPowerProjector
#check integral_tensorPowerProjector_apply

example : symDim 2 1 = 4 := by decide

example (r j : ℕ) (hr : 0 < r) :
    ∫ A : MatSphere r, tensorPowerProjector r j A.1 ∂sphereMeasure r =
      ((symDim r j : ℂ)⁻¹) • Decoupling.Representation.wordSymmetricProjector (r * r) j :=
  integral_tensorPowerProjector r j hr

example (r j : ℕ) (hr : 0 < r) (x y : Fin j → Fin (r * r)) :
    ∫ A : MatSphere r,
        (∏ i, matWordEquiv r A.1 (x i) * star (matWordEquiv r A.1 (y i))) ∂sphereMeasure r =
      ((symDim r j : ℂ)⁻¹) *
        Decoupling.Representation.wordSymmetricProjector (r * r) j x y :=
  integral_tensorPowerProjector_apply r j hr x y

end Decoupling.Achievability
