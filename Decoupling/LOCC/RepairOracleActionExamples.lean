import Decoupling.LOCC.RepairOracleAction

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example (U V : CMatrix c) (Q : CMatrix (a × b)) :
    OracleAction (oracleLocal a b U * oracleLocal a b V) Q (U*V) :=
  (oracleLocal_action U Q).mul (oracleLocal_action V Q)
#print axioms oracleBlock_mul
#print axioms OracleAction.mul
#print axioms oracleLocal_block
#print axioms oracleLocal_action
#print axioms oracleLocal_realizable
#print axioms oracleUnitary_mul
end
end Decoupling.LOCC
