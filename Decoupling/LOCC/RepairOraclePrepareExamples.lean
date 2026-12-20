import Decoupling.LOCC.RepairOraclePrepare

open QIT Matrix
namespace Decoupling.LOCC

variable {a b I : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype I] [DecidableEq I] (ρ : State I) (X : CMatrix (a × b))

example : ∑ i, oracleBlock ((oraclePrepare a b ρ).map X) i i = X := by
  simp_rw [oraclePrepare_map]
  rw [← Finset.sum_smul]
  change ρ.matrix.trace • X = X
  rw [ρ.trace_eq_one, one_smul]

example (k : ℕ) (Φ : Channel ((I × a) × b) (a × b)) (h : BellRealizable k Φ) :
    BellRealizable k (Φ.comp (oraclePrepare a b ρ)) := by
  simpa using (oraclePrepare_realizable a b ρ).thenChannel h

#print axioms oraclePrepare_realizable
#print axioms oraclePrepare_map

end Decoupling.LOCC
