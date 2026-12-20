import Decoupling.LOCC.RepairOracleLaw
import Decoupling.LOCC.RepairOracleTileCost

/-! # Operational invariant and budget for one layer of repair -/

open QIT
namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A physical protocol with price at most r per site and a whole-block
failure weight bounded by p. -/
def OracleBlock (ρ σ μ : State (a × b)) (n : ℕ) (p r : ℝ) : Prop :=
  ∃ (k : ℕ) (F : Channel (TensorPower a n × TensorPower b n)
    (TensorPower a n × TensorPower b n)),
    (k : ℝ) ≤ r*n ∧ BellRealizable k F ∧
      OracleLaw ρ σ n p (F.map (μ.tensorPowerBipartite n).matrix)

/-- The search queries and one exact local-pair replacement. -/
def oracleStepBudget (a b : Type) [Fintype a] [Fintype b] (B : ℕ) : ℕ :=
  RepairGrover.iterations B 1 * repairOracleBudget b B + repairTeleportationCost a b

end
end Decoupling.LOCC
