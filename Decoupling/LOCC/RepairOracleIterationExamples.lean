import Decoupling.LOCC.RepairOracleIteration
import Decoupling.LOCC.MixedRay

open QIT
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ σ : State (a × b))
    (step : ∀ (μ : State (a × b)) (q B : ℕ) (p r : ℝ), 0 < B →
      OracleBlock ρ σ μ q p r →
      OracleBlock ρ σ μ (q*B) ((B:ℝ)^2*p^2) (r+(oracleStepBudget a b B : ℝ)/B)) :
    MixedRayRepair ρ σ := by
  intro η hη δ hδ
  obtain ⟨t,ht,h⟩ := oracleIteration ρ σ step _ (half_pos hη)
  obtain ⟨p,hp,hpt⟩ := mixedSmallFraction 1 (lt_min hδ ht)
  rw [Nat.cast_one, mul_one, lt_min_iff] at hpt
  exact ⟨p,hp,hpt.1,η/2,half_lt_self hη,h p hpt.2.le⟩

#print axioms OracleBlock.start
#print axioms OracleBlock.toStep
#print axioms oracleIteration

end Decoupling.LOCC
