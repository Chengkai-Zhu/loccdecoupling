import Decoupling.LOCC.MixedSmallMixture

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (μ τ : State (a × b)) (p : unitInterval) :
    MixedRepair μ (convexMix p p.2.1 p.2.2 μ τ) ((p : ℝ) * repairTeleportationCost a b) :=
  mixedRepair_binary μ τ p
#print axioms mixedSupply
#print axioms mixedBinaryBudget
#print axioms mixedBudget_limit
#print axioms mixedRepair_binary
end
end Decoupling.LOCC
