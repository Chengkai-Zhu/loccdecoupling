import Decoupling.LOCC.RepairOracleTailIndex
import Decoupling.LOCC.RepairOracleTileCost

open Filter
open scoped Topology
namespace Decoupling.LOCC

/-- One schedule prices the physical queries for all finite lengths, before
the input error and the final block length are fixed. -/
example (a b : Type) [Fintype a] [Fintype b] {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, 0 < L ∧
      (∀ M, ∑ k ∈ Finset.range (repairTailIndex L M),
        ((RepairGrover.iterations (repairTailB L k) 1 * repairOracleBudget b (repairTailB L k)
          + repairTeleportationCost a b : ℕ) : ℝ) / repairTailB L k < η) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, 0 ≤ p → p ≤ δ →
        Tendsto (fun M : ℕ ↦ (M : ℝ) * repairTailP L p (repairTailIndex L M) +
          (repairTailQ L (repairTailIndex L M) : ℝ) / M) atTop (𝓝 0) := by
  obtain ⟨C, hC, hf⟩ := repairOracleTileCost a b
  obtain ⟨L, hL, hsum, δ, hδ, h⟩ := repairTail_schedule
    (fun B ↦ ((RepairGrover.iterations B 1 * repairOracleBudget b B +
      repairTeleportationCost a b : ℕ) : ℝ) / B) hC hf hη
  refine ⟨L, hL, fun M ↦ hsum (repairTailIndex L M), δ, hδ, fun p hp hsmall ↦ ?_⟩
  simpa only [add_zero] using
    (repairTailIndex_mul_tendsto hL hp (h p hp hsmall).2).add (repairTailIndex_div_tendsto L)

#print axioms repairTailQ_ge
#print axioms repairTailIndex_le
#print axioms repairTailIndex_spec
#print axioms repairTailIndex_tendsto
#print axioms repairTailIndex_mul_tendsto
#print axioms repairTailIndex_div_tendsto
#print axioms repairTailIndex_mod_tendsto

end Decoupling.LOCC
