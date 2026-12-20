import Decoupling.LOCC.RepairOracleCollision

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example {q B : ℕ} {x : Fin B → Fin q → Fin 2} (h : ¬ oracleCollision x) (i : Fin q) :
    bellFlagCount (fun j ↦ x j i) ≤ 1 := oracleNoCollision h i
#print axioms oracleCollision
#print axioms oracleNoCollision
#print axioms oracleCollision_bound
end
end Decoupling.LOCC
