import Decoupling.LOCC.RepairOracleGridParallel

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example {F : Channel (a × b) (a × b)} {k : ℕ} (h : BellRealizable k F) :
    ∃ G : Channel (TensorPower a 3 × TensorPower b 3) (TensorPower a 3 × TensorPower b 3),
      BellRealizable (3*k) G ∧ ∀ Y : Fin 3 → CMatrix (a × b),
        G.map (RepairRankCut.tensor Y) = RepairRankCut.tensor (fun i ↦ F.map (Y i)) :=
  oracleGridParallel h 3

#print axioms Decoupling.LOCC.oracleGridPair
#print axioms Decoupling.LOCC.oracleGridParallel
