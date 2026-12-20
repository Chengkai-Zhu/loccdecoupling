import Decoupling.Achievability.TargetExpectations

open scoped BigOperators ComplexOrder MatrixOrder Matrix InnerProductSpace Topology Classical

open MeasureTheory Metric Set

namespace Decoupling.Achievability

open scoped Matrix.Norms.Frobenius

#check Register
#check regVec
#check regShift
#check regShift_one
#check regShift_mul
#check inner_regVec_regShift
#check regVec_norm
#check regFun
#check memLp_regFun
#check coeFn_regShift_regVec

example (r : ℕ) : regShift r 1 = LinearIsometry.id := regShift_one r

example (r : ℕ) (V W : Matrix.unitaryGroup (Fin r) ℂ) :
    regShift r (V * W) = (regShift r V).comp (regShift r W) :=
  regShift_mul r V W

example (r n : ℕ) (hr : 0 < r) (D : Mat r) (hD : D.IsHermitian)
    (V : Matrix.unitaryGroup (Fin r) ℂ) :
    ⟪regVec r n D, regShift r V (regVec r n D)⟫_ℂ =
      ((D * D * (V : Mat r)).trace) ^ n :=
  inner_regVec_regShift r n hr D hD V

example : ‖regVec 1 0 (1 : Mat 1)‖ = 1 := by
  apply regVec_norm
  · simp
  · simp

end Decoupling.Achievability
