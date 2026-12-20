import Decoupling.Achievability.FiniteCutError

open Decoupling.Achievability Decoupling.Representation QIT

example {r n s : ℕ} {D : Mat r} {C : PolarControl r} {p : ℝ}
    {R : Type} [Fintype R] [DecidableEq R] (F : FiniteControl r n s D C p) (h : ℕ)
    (hn : 1 ≤ n) (hp : 0 < p) (ω : State (Word r s × R)) :
    traceNorm (finiteOutput (cutControl n h F.x) F.g ω - finiteOutput F.x F.g ω) ≤
      4 * Real.sqrt ((2 : ℝ) ^ (r * r - 1) * Real.exp (-(p * (h : ℝ)^2 / (16 * n)))) :=
  (F.cut_error h ω).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (F.cutMass_le hn hp h)) (by norm_num))

#print axioms FiniteControl.cut_error
#print axioms FiniteControl.decoded_cut_error
