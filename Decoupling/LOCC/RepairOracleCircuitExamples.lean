import Decoupling.LOCC.RepairOracleCircuit

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

example {n : ℕ} (hn : 0 < n) (P : CMatrix (a × b)) (hp : P.IsHermitian) (hi : P*P=P)
    (ht : 0 < t) (hb : t ≤ Fintype.card (Fin n)) :
    ∃ (M : CMatrix ((Option (Fin n) × TensorPower a n) × TensorPower b n))
      (hu : M ∈ Matrix.unitaryGroup _ ℂ),
      BellRealizable (RepairGrover.phaseCost (Fintype.card (Fin n)) t * repairOracleBudget b n)
        (unitaryChannel M hu) ∧
      ∀ x, OracleAction M (repairPattern P x) (RepairGrover.detect ht hb (repairMarked x)) :=
  (RepairGrover.detect_uses ht hb).physical hn hp hi
#print axioms repairMarked
#print axioms repairOracle_action
#print axioms RepairGrover.Uses.physical
end
end Decoupling.LOCC
