import Decoupling.LOCC.ReliabilityBell

open QIT Decoupling.LOCC

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

example (ρ : State (a × b)) (σ : State (c × d)) (h : ConversionStep 0 0 ρ σ) :
    entanglementCost σ ≤ entanglementCost ρ := by
  simpa using entanglementCost_le_add_of_conversion h

#print axioms Decoupling.LOCC.reliabilityExactCopies
#print axioms Decoupling.LOCC.reliabilityExactPostprocess
#print axioms Decoupling.LOCC.reliabilityAchievable_add
#print axioms Decoupling.LOCC.entanglementCost_le_add_of_conversion
#print axioms Decoupling.LOCC.entanglementCost_appendBell_le
