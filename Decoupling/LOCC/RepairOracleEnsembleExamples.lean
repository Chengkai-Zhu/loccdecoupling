import Decoupling.LOCC.RepairOracleEnsemble

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example {q B : ℕ} (hB : 0 < B) (x : Fin B → Fin q → Fin 2)
    (hx : ¬ oracleCollision x) (z : Fin q → Option (Fin B)) : oracleNewWord hB x z = 0 :=
  oracleNewWord_zero hB hx z
#print axioms oracleGridBlocks_mix
#print axioms oracleRows_expand
#print axioms oracleNewWord
#print axioms oracleNewWord_zero
#print axioms oracleAddressWeight
#print axioms oracleAddressWeight_sum
#print axioms oracleColumns_expand
end
end Decoupling.LOCC
