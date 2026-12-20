import Decoupling.LOCC.RepairOracleGeneral

/-! # A bound at every positive length for orthogonal mixtures

One choice of scale L works for every orthogonal pair in the given
laboratories. The Bell cap, the error and the admissible noise threshold
are independent of the particular pair. -/
open QIT Matrix
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n q B : ℕ} {ρ σ : State (a × b)} {p : ℝ}
open scoped ComplexOrder

private theorem finiteOracleBlock (ρ σ : State (a × b)) (ho : ρ.matrix * σ.matrix = 0)
    (p : unitInterval) (L j : ℕ) :
    OracleBlock ρ σ (convexMix p p.2.1 p.2.2 ρ σ) (repairTailQ L j) (repairTailP L p j)
      (∑ i ∈ Finset.range j, (oracleStepBudget a b (repairTailB L i) : ℝ) / repairTailB L i) := by
  induction j with
  | zero =>
    rw [repairTailQ_zero, repairTailP_zero, Finset.range_zero, Finset.sum_empty]
    exact OracleBlock.start ρ σ p
  | succ j ih =>
    rw [repairTailQ_succ, repairTailP_succ, Finset.sum_range_succ]
    exact oracleLayer ρ σ (repairSupport_pos ρ).isHermitian (repairSupport_idem ρ)
      (repairSupport_fixes ρ).1 (repairSupport_mul_eq_zero ρ σ ho)
      _ _ _ _ _ (repairTailB_pos L j) ih

private theorem tileError {L M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (p : unitInterval) (hp : (p : ℝ) ≤ repairTailDelta L) :
    (M : ℝ) * (2 * repairTailP L p (repairTailIndex L M)) ≤
      (1/2 : ℝ) ^ repairTailIndex L M := by
  let j := repairTailIndex L M
  have hq : (M:ℝ) ≤ (repairTailQ L (j+1):ℝ)^2 := by
    exact_mod_cast (repairTailIndex_spec hL hM).2.le
  have ht := (mul_le_mul_of_nonneg_right hq (repairTailP_nonneg L p.2.1 j)).trans
    (repairTailP_bound p.2.1 hp j)
  rw [pow_succ] at ht
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- The final register cost beyond ⌈gM⌉ is bounded by √M times the
one-copy replacement cost. At level j the full trace-norm error is ≤ 2⁻ʲ. -/
theorem oracleRepair_finite (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (g : ℝ) (hg : 0 < g) :
    ∃ L : ℕ, 0 < L ∧ ∀ ρ σ : State (a × b), ρ.matrix * σ.matrix = 0 →
      ∀ p : unitInterval, (p:ℝ) ≤ repairTailDelta L → ∀ M : ℕ, 0 < M →
      let j := repairTailIndex L M
      ConversionStep (⌈g*M⌉₊ + repairTailQ L j * repairTeleportationCost a b)
        ((1/2 : ℝ)^j) ((convexMix p p.2.1 p.2.2 ρ σ).tensorPowerBipartite M)
          (ρ.tensorPowerBipartite M) := by
  let f (B : ℕ) := (oracleStepBudget a b B : ℝ) / B
  obtain ⟨C,hC,hf⟩ := repairOracleTileCost a b
  obtain ⟨L,hL,hsum,_⟩ := repairTail_schedule f hC hf hg
  refine ⟨L,hL,fun ρ σ ho p hp M hM ↦ ?_⟩
  let j := repairTailIndex L M
  obtain ⟨k,hk,hs⟩ := (finiteOracleBlock ρ σ ho p L j).toStep
  obtain ⟨A,hA,he⟩ := repairOracleTile_finite _ _ hg M (repairTailQ_pos L j)
    (hk.trans (mul_le_mul_of_nonneg_right (hsum j).le (Nat.cast_nonneg _))) hs
  exact ⟨A,hA,he.trans (tileError hL hM p hp)⟩

end
end Decoupling.LOCC
