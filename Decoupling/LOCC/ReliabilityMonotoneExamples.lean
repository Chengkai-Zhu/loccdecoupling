import Decoupling.LOCC.ReliabilityMonotone

open QIT Decoupling.LOCC

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

example (ρ : State (a × b)) (Φ : Channel a c) (Ψ : Channel b d) :
    entanglementCost ((Φ.prod Ψ).applyState ρ) ≤ entanglementCost ρ :=
  entanglementCost_realization_le (.terminal Φ Ψ) ρ

#print axioms Decoupling.LOCC.reliabilityParallel
#print axioms Decoupling.LOCC.reliabilityIID
#print axioms Decoupling.LOCC.reliabilityPostprocess
#print axioms Decoupling.LOCC.reliabilityAchievable_mono
#print axioms Decoupling.LOCC.entanglementCost_realization_le
#print axioms Decoupling.LOCC.reliabilityEffective_mono
