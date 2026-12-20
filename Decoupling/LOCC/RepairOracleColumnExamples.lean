import Decoupling.LOCC.RepairOracleColumn

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example {n : ℕ} (hn : 0 < n) (x : Fin n → Fin 2) (i : Option (Fin n))
    (hx : bellFlagCount x ≤ 1) : oracleUpdatedWord hn x i = 0 := by
  simp [oracleUpdatedWord,hx]
#print axioms oracleUpdatedWord
#print axioms oracleColumn
end
end Decoupling.LOCC
