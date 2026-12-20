import Decoupling.LOCC.RepairOracleSingle

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

open RepairGrover

example (ρ : State (a × b)) (P : CMatrix (a × b))
    (hp : P.IsHermitian) (hi : P * P = P) (hρ : P * ρ.matrix = ρ.matrix) :
    ∃ C : Channel (TensorPower a 4 × TensorPower b 4) (TensorPower a 4 × TensorPower b 4),
      BellRealizable (iterations 4 1 * repairOracleBudget b 4 + repairTeleportationCost a b) C ∧
      ∀ σ : State (a × b), P * σ.matrix = 0 → ∀ x : Fin 4 → Fin 2, bellFlagCount x ≤ 1 →
        C.applyState (reliabilityString ρ σ 4 x) = ρ.tensorPowerBipartite 4 :=
  repairOracle_single (by decide) ρ hp hi hρ
#print axioms repairOracle_single
end
end Decoupling.LOCC
