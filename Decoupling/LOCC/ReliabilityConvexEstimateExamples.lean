import Decoupling.LOCC.ReliabilityConvexEstimate

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ σ : State (a × b)) (s d : ℕ) (hs : schmidtNumber σ ≤ 2 ^ s)
    (hd : Fintype.card a ≤ 2 ^ d) (he : traceNorm (σ.matrix - ρ.matrix) ≤ 1/64) :
    (entanglementCost ρ).toReal ≤ (s : ℝ) + 1 + d / 2 := by
  simpa using entanglementCost_le_of_close_rank ρ σ 2 s d (by decide) hs hd (by norm_num; exact he)

#print axioms Decoupling.LOCC.entanglementCost_le_of_close_rank
#print axioms Decoupling.LOCC.entanglementCost_upperSemicontinuous
