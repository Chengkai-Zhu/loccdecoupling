import Decoupling.LOCC.RepairOracleBlock

open QIT
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {ρ σ μ : State (a × b)} {n : ℕ} {p r : ℝ}

example (h : OracleBlock ρ σ μ n p r) : 0 ≤ p := by
  obtain ⟨k,F,hk,hF,hl⟩ := h
  have ht := hl.error
  linarith [traceNorm_nonneg
    (F.map (μ.tensorPowerBipartite n).matrix - (ρ.tensorPowerBipartite n).matrix)]

example (a b : Type) [Fintype a] [Fintype b] :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 2 ≤ B →
      0 ≤ (oracleStepBudget a b B : ℝ) / B ∧
      (oracleStepBudget a b B : ℝ) / B ≤ C / (B : ℝ) ^ (1/4 : ℝ) :=
  repairOracleTileCost a b

#print axioms OracleBlock
#print axioms oracleStepBudget

end Decoupling.LOCC
