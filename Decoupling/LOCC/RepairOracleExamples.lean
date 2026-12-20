import Decoupling.LOCC.RepairOracle

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example {n : ℕ} (hn : 0 < n) (P : CMatrix (a × b)) (hP : P.IsHermitian) (hi : P * P = P) :
    BellRealizable (repairOracleBudget b n)
      (unitaryChannel (repairOracleMatrix hn P) (repairOracleMatrix_unitary hn hP hi)) :=
  repairOracle_realizable hn hP hi
#print axioms repairOracleMatrix_unitary
#print axioms repairOracle_realizable
#print axioms repairOracleMatrix_apply
#print axioms repairOracleMatrix_off
#print axioms repairOracleMatrix_none
#print axioms repairOracleMatrix_some
end
end Decoupling.LOCC
