import Decoupling.LOCC.MixedSmallStep

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (μ τ : State (a × b)) (p : unitInterval) :
    SchmittSutterLemma21 μ (convexMix p p.2.1 p.2.2 μ τ) ((p : ℝ) * repairTeleportationCost a b) :=
  schmittSutter_binary μ τ p
#print axioms MixedRepair.schmittSutterLemma21
#print axioms schmittSutter_binary
end
end Decoupling.LOCC
