import Decoupling.LOCC.RotationGateExponential

open scoped BigOperators ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator

open QIT

namespace Decoupling.LOCC

#check exp_involution
#check rotationGate_eq_exp

example (s : Type) [Fintype s] [DecidableEq s]
    (x : ℝ) (K : CMatrix s) (hK : K * K = 1) :
    NormedSpace.exp ((Complex.I * (x : ℂ)) • K) =
      (Real.cos x : ℂ) • 1 + (Complex.I * (Real.sin x : ℂ)) • K :=
  exp_involution s x K hK

example (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA2 : A * A = 1) (hB2 : B * B = 1) :
    NormedSpace.exp ((Complex.I * (x : ℂ)) • Matrix.kronecker A B) =
      rotationGate x A B :=
  rotationGate_eq_exp a b x A B hA2 hB2

example (s : Type) [Fintype s] [DecidableEq s] (K : CMatrix s) (hK : K * K = 1) :
    NormedSpace.exp ((Complex.I * ((0 : ℝ) : ℂ)) • K) = 1 := by
  rw [exp_involution s 0 K hK]
  simp

end Decoupling.LOCC
