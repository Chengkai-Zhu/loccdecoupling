import Decoupling.LOCC.RepairOracleGridLayout

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ σ : State (a × b)) (x : Fin 3 → Fin 2 → Fin 2) :
    oracleGridTensor (fun i ↦ (reliabilityString ρ σ 3 (fun j ↦ x j i)).matrix) =
    oracleRowTensor (fun j ↦ (reliabilityString ρ σ 2 (x j)).matrix) := by
  rw [oracleGridTensor_string, oracleRowTensor_string]

#print axioms Decoupling.LOCC.oracleGridTensor_apply
#print axioms Decoupling.LOCC.oracleRowTensor_apply
#print axioms Decoupling.LOCC.oracleGridBlocks_submatrix
#print axioms Decoupling.LOCC.oracleGridTensor_string
#print axioms Decoupling.LOCC.oracleRowTensor_string
#print axioms Decoupling.LOCC.oracleRowTensor_iid
