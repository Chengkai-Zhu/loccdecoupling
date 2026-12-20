import Decoupling.LOCC.RepairOraclePhase

open QIT Matrix
namespace Decoupling.LOCC

variable {a b : Type} [DecidableEq a] [DecidableEq b] (P : CMatrix (a × b))
  (n : ℕ)

example (u v : a × b) :
    repairOraclePhase n P (none,u) (none,v) = (1 : CMatrix (a × b)) u v := by
  simp [repairOraclePhase_apply]

example (k : Fin n) (u v : a × b) :
    repairOraclePhase n P (some k,u) (some k,v) = (1 - (2 : ℂ) • P) u v := by
  simp [repairOraclePhase_apply]

example [Fintype a] [Fintype b] (X : Type) [Fintype X] [DecidableEq X]
    (hP : P.IsHermitian) (hi : P * P = P) (M : CMatrix ((Option (Fin n) × a × b) × X)) :
    (unitaryChannel (repairOraclePhaseLift n X P)
      (repairOraclePhaseLift_mem_unitaryGroup n X hP hi)).map M =
      repairOraclePhaseLift n X P * M * (repairOraclePhaseLift n X P)ᴴ :=
  unitaryChannel_map _ _ _

#print axioms repairOraclePhase_apply
#print axioms repairOraclePhase_hermitian
#print axioms repairOraclePhase_sq
#print axioms repairOraclePhase_unitary
#print axioms repairOraclePhase_mem_unitaryGroup
#print axioms repairOraclePhaseLift_apply
#print axioms repairOraclePhaseLift_unitary
#print axioms repairOraclePhaseLift_mem_unitaryGroup

end Decoupling.LOCC
