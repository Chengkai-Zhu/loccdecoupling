import Decoupling.LOCC.ReliabilityConvex

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ρ χ : State (a × b))

example (p : unitInterval) :
    (entanglementCost (convexMix p p.2.1 p.2.2 ρ χ)).toReal ≤
      (1 - (p : ℝ)) * (entanglementCost ρ).toReal + p * (entanglementCost χ).toReal :=
  entanglementCost_convex ρ χ p p.2.1 p.2.2

example : (entanglementCost (convexMix (1/2) (by norm_num) (by norm_num) ρ χ)).toReal ≤
    ((entanglementCost ρ).toReal + (entanglementCost χ).toReal) / 2 := by
  linarith [entanglementCost_convex ρ χ (1/2) (by norm_num) (by norm_num)]

#print axioms Decoupling.LOCC.entanglementCost_convex
