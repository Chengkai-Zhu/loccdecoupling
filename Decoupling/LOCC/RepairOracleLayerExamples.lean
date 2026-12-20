import Decoupling.LOCC.RepairOracleLayer

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (ρ σ : State (a × b)) {P : CMatrix (a × b)}
    (hp : P.IsHermitian) (hi : P * P = P) (hρ : P * ρ.matrix = ρ.matrix)
    (hσ : P * σ.matrix = 0) (μ : State (a × b)) (q B : ℕ) (p r : ℝ)
    (hB : 0 < B) (h : OracleBlock ρ σ μ q p r) :
    OracleBlock ρ σ μ (q*B) ((B:ℝ)^2*p^2) (r+(oracleStepBudget a b B : ℝ)/B) :=
  oracleLayer ρ σ hp hi hρ hσ μ q B p r hB h
#print axioms OracleLaw.layer
#print axioms oracleLayer
end
end Decoupling.LOCC
