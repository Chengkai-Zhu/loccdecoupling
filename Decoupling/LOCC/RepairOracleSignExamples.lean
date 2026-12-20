import Decoupling.LOCC.RepairOracleSign

open QIT Matrix
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (P : CMatrix (a × b)) (hi : P * P = P) {n : ℕ} (x : Fin n → Fin 2) (i : Fin n)

include hi in
example (h : x i = 1) :
    repairSiteOperator (1-P) i * repairPattern P x = -repairPattern P x := by
  simp [repairSiteOperator_sign P hi x i, h]

include hi in
example (h : x i = 0) :
    repairSiteOperator (1-P) i * repairPattern P x = repairPattern P x := by
  simp [repairSiteOperator_sign P hi x i, h]

#print axioms repairSiteOperator_sign

end Decoupling.LOCC
