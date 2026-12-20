import Decoupling.LOCC.MixedSmallRay

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

open scoped ComplexOrder MatrixOrder
example (μ σ ξ : State (a × b)) {r : ℝ}
    (hr : (r : ℂ) • (1 : CMatrix (a × b)) ≤ ξ.matrix)
    (p : unitInterval) (hp : 0 < (p : ℝ)) (hd : μ.normalizedTraceDistance σ ≤ (p : ℝ)*r) :
    SchmittSutterLemma21 μ (convexMix p p.2.1 p.2.2 σ ξ) ((p : ℝ)*repairTeleportationCost a b) :=
  (mixedRepair_to_ray μ σ ξ hr p hp hd).schmittSutterLemma21
#print axioms mixedRepair_to_ray
end
end Decoupling.LOCC
