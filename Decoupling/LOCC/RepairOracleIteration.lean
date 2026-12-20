import Decoupling.LOCC.RepairOracleBlock
import Decoupling.LOCC.RepairOracleTile
import Decoupling.LOCC.RepairOracleTailIndex

/-! # From a single repair layer to an asymptotic repair protocol

The layer widths and the noise threshold depend only on the desired rate
and the local dimensions. For any admissible noise level the selected
layers give vanishing error even after tiling at every output length.
-/

open Filter QIT
open scoped Topology
namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem OracleBlock.start (ρ σ : State (a × b)) (p : unitInterval) :
    OracleBlock ρ σ (convexMix p p.2.1 p.2.2 ρ σ) 1 p 0 := by
  let A := Channel.idChannel (TensorPower a 1)
  let B := Channel.idChannel (TensorPower b 1)
  have h (M : CMatrix (TensorPower a 1 × TensorPower b 1)) : (A.prod B).map M = M := by
    ext u v
    change MatrixMap.kron A.map B.map M u v = _
    unfold A B
    rw [MatrixMap.kron_idChannel_apply_slice, Channel.idChannel_map_eq_linearMap_id]
    rfl
  refine ⟨0, _, by simp, BellRealizable.localChannels A B, ?_⟩
  rw [h]
  exact OracleLaw.start ρ σ p

theorem OracleBlock.toStep {ρ σ μ : State (a × b)} {n : ℕ} {p r : ℝ}
    (h : OracleBlock ρ σ μ n p r) :
    ∃ k : ℕ, (k : ℝ) ≤ r*n ∧ ConversionStep k (2*p)
      (μ.tensorPowerBipartite n) (ρ.tensorPowerBipartite n) := by
  obtain ⟨k, F, hk, hF, hl⟩ := h
  exact ⟨k, hk, F, hF, hl.error⟩

theorem oracleIteration (ρ σ : State (a × b))
    (step : ∀ (μ : State (a × b)) (q B : ℕ) (p r : ℝ), 0 < B →
      OracleBlock ρ σ μ q p r →
      OracleBlock ρ σ μ (q*B) ((B:ℝ)^2*p^2) (r+(oracleStepBudget a b B : ℝ)/B))
    (g : ℝ) (hg : 0 < g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : unitInterval, (p:ℝ) ≤ δ →
      MixedRepair (convexMix p p.2.1 p.2.2 ρ σ) ρ g := by
  let f := fun B : ℕ ↦ (oracleStepBudget a b B : ℝ) / B
  obtain ⟨C,hC,hf⟩ := repairOracleTileCost a b
  obtain ⟨L,hL,hsum,δ,hδ,hbound⟩ := repairTail_schedule f hC hf hg
  refine ⟨δ,hδ,fun p hp ↦ ?_⟩
  let μ := convexMix p p.2.1 p.2.2 ρ σ
  have hh (j : ℕ) : OracleBlock ρ σ μ (repairTailQ L j) (repairTailP L p j)
      (∑ i ∈ Finset.range j, f (repairTailB L i)) := by
    induction j with
    | zero =>
      rw [repairTailQ_zero, repairTailP_zero, Finset.range_zero, Finset.sum_empty]
      exact OracleBlock.start ρ σ p
    | succ j ih =>
      rw [repairTailQ_succ, repairTailP_succ, Finset.sum_range_succ]
      exact step μ _ _ _ _ (repairTailB_pos L j) ih
  choose K hK hs using fun m ↦ (hh (repairTailIndex L m)).toStep
  refine repairOracleTile μ ρ g hg (fun m ↦ repairTailQ L (repairTailIndex L m)) K
    (fun m ↦ 2 * repairTailP L p (repairTailIndex L m))
    (fun _ ↦ repairTailQ_pos L _) (fun m ↦ (hK m).trans ?_)
    (repairTailIndex_div_tendsto L) ?_ hs
  · exact mul_le_mul_of_nonneg_right (hsum _).le (Nat.cast_nonneg _)
  · have hlim := repairTailIndex_mul_tendsto hL p.2.1 (hbound _ p.2.1 hp).2
    simpa only [mul_left_comm (2 : ℝ), mul_zero] using hlim.const_mul 2

end
end Decoupling.LOCC
