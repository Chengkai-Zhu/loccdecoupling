import Decoupling.LOCC.MixedSmallOrder

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

open scoped MatrixOrder ComplexOrder
example (μ σ : State a) (r : ℝ) (hr : (r : ℂ) • (1 : CMatrix a) ≤ σ.matrix)
    (p : unitInterval) (hp : 0 < (p : ℝ)) (h : μ.normalizedTraceDistance σ ≤ (p : ℝ)*r) :
    ∃ τ : State a, σ = convexMix p p.2.1 p.2.2 μ τ :=
  mixedResidual μ σ p hp (mixedDomination μ σ hr p h)
#print axioms mixedEigenvalueFloor
#print axioms mixedDifferenceBound
#print axioms mixedResidual
#print axioms mixedDomination
end
end Decoupling.LOCC
