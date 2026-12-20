import Decoupling.LOCC.ReliabilityConvexTruncate

open QIT Decoupling.Information Decoupling.LOCC Decoupling.LOCC.RankApprox

variable {a b r : Type} [Fintype a] [Fintype b]
  [Fintype r]

example (X B : r × (a × b) → ℂ) (hX : ampNorm X = 1) (hB : ampNorm B ≤ 1)
    (he : ampNorm (X-B) ≤ 1/8) (j : ℕ) :
    ampNorm (power X (2*j) - cut B (X-B) (2*j) j) ≤ 2 ^ (2*j) * (1/8 : ℝ) ^ (j+1) :=
  cut_error X B hX hB he (2*j) j

#print axioms Decoupling.LOCC.RankApprox.cut_error
#print axioms Decoupling.LOCC.RankApprox.cut_rank
#print axioms Decoupling.LOCC.RankApprox.power_norm
#print axioms Decoupling.LOCC.RankApprox.power_partial
