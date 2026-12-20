import Decoupling.LOCC.RepairOracleLaw

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (ρ σ : State (a × b)) (p : unitInterval) :
    traceNorm (((convexMix p p.2.1 p.2.2 ρ σ).tensorPowerBipartite 1).matrix -
      (ρ.tensorPowerBipartite 1).matrix) ≤ 2 * (p : ℝ) :=
  (OracleLaw.start ρ σ p).error
#print axioms OracleLaw
#print axioms oracleZeroWord
#print axioms OracleLaw.start
#print axioms OracleLaw.error
end
end Decoupling.LOCC
