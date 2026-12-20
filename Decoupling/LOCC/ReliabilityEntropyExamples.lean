import Decoupling.LOCC.ReliabilityEntropy

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ξ ρ : State (a × b))

example : entanglementCost ξ ≠ ⊤ := reliabilityECFinite ξ
example : 0 ≤ ξ.relativeEntropy ρ := reliabilityRelativeEntropy_nonneg ξ ρ
example (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (mixState t ξ ρ ht ht').relativeEntropy ρ ≤ (1 - t) * ξ.relativeEntropy ρ :=
  reliabilityRelativeEntropy_convex ρ ξ t ht ht'

#print axioms Decoupling.LOCC.reliabilityECFinite
#print axioms Decoupling.LOCC.reliabilityRelativeEntropy_nonneg
#print axioms Decoupling.LOCC.reliabilityRelativeEntropy_convex
