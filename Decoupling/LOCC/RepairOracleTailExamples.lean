import Decoupling.LOCC.RepairOracleTail

open Filter
open scoped Topology
namespace Decoupling.LOCC

/-- A recurrence inequality suffices, even when the actual error is smaller
than the bound at some layers. -/
example {L : ℕ} {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (h₀ : u 0 ≤ repairTailDelta L)
    (hstep : ∀ j, u (j+1) ≤ (repairTailB L j : ℝ)^2 * u j ^ 2) :
    Tendsto (fun j ↦ (repairTailQ L (j+1) : ℝ)^2 * u j) atTop (𝓝 0) := by
  exact squeeze_zero (fun j ↦ mul_nonneg (sq_nonneg _) (hu j))
    (fun j ↦ mul_le_mul_of_nonneg_left (repairTailP_dominate hu le_rfl hstep j) (sq_nonneg _))
    (repairTailP_tendsto (hu 0) h₀)

#print axioms repairTailB_pos
#print axioms repairTailB_ge_two
#print axioms repairTailB_succ
#print axioms repairTailQ_zero
#print axioms repairTailQ_succ
#print axioms repairTailQ_pos
#print axioms repairTailQ_mono
#print axioms repairTailP_zero
#print axioms repairTailP_succ
#print axioms repairTailP_nonneg
#print axioms repairTailDelta_pos
#print axioms repairTailP_bound
#print axioms repairTailP_le_one
#print axioms repairTailP_tendsto
#print axioms repairTailP_dominate
#print axioms repairTailQ_mul_tendsto
#print axioms repairTail_cost
#print axioms repairTail_schedule

end Decoupling.LOCC
