import Decoupling.LOCC.RepairOracleRoute

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example {n : ℕ} (hn : 0 < n) :
    OracleLink (ceilLog2 (n+1) + ceilLog2 ((n+1)*Fintype.card b)) (repairOracleRoute a b hn) :=
  repairOracleRoute_link a b hn
#print axioms oracleRoute_link
#print axioms repairOracleRoute_apply
#print axioms repairOracleRoute_link
end
end Decoupling.LOCC
