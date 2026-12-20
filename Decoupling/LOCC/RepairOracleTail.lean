import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Dyadic schedule for repeated repair

First choose the initial block size to make the sum of per-copy costs small.
Then choose a noise threshold for that schedule. The error estimate controls
the square of the *next* block size times the current error, so it applies
also at lengths lying strictly between two successive cutoffs.
-/
open Filter
open scoped Topology

namespace Decoupling.LOCC
noncomputable section

/-- Number of independent input blocks combined at layer j. -/
def repairTailB (L j : ℕ) : ℕ := 2 ^ (L+j)

/-- Number of original systems used for one block after j layers. -/
def repairTailQ (L j : ℕ) : ℕ := ∏ k ∈ Finset.range j, repairTailB L k

/-- Upper bound from requiring a pair of faulty blocks to leave any error. -/
def repairTailP (L : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => p
  | j+1 => (repairTailB L j : ℝ)^2 * repairTailP L p j ^ 2

theorem repairTailB_pos (L j : ℕ) : 0 < repairTailB L j := by
  unfold repairTailB
  positivity

theorem repairTailB_ge_two {L : ℕ} (hL : 0 < L) (j : ℕ) : 2 ≤ repairTailB L j := by
  exact (pow_one 2).symm.le.trans
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) (show 1 ≤ L+j by omega))

theorem repairTailB_succ (L j : ℕ) : repairTailB L (j+1) = 2 * repairTailB L j := by
  rw [repairTailB, repairTailB, ← Nat.add_assoc, pow_succ, Nat.mul_comm]

@[simp] theorem repairTailQ_zero (L : ℕ) : repairTailQ L 0 = 1 := by simp [repairTailQ]

theorem repairTailQ_succ (L j : ℕ) :
    repairTailQ L (j+1) = repairTailQ L j * repairTailB L j :=
  Finset.prod_range_succ _ _

theorem repairTailQ_pos (L j : ℕ) : 0 < repairTailQ L j :=
  Finset.prod_pos fun k _ ↦ repairTailB_pos L k

theorem repairTailQ_mono (L : ℕ) : Monotone (repairTailQ L) :=
  monotone_nat_of_le_succ fun j ↦ by
    rw [repairTailQ_succ]
    exact Nat.le_mul_of_pos_right _ (repairTailB_pos L j)

@[simp] theorem repairTailP_zero (L : ℕ) (p : ℝ) : repairTailP L p 0 = p := rfl

theorem repairTailP_succ (L : ℕ) (p : ℝ) (j : ℕ) :
    repairTailP L p (j+1) = (repairTailB L j : ℝ)^2 * repairTailP L p j ^ 2 := rfl

theorem repairTailP_nonneg (L : ℕ) {p : ℝ} (hp : 0 ≤ p) (j : ℕ) :
    0 ≤ repairTailP L p j := by
  cases j with
  | zero => exact hp
  | succ j => rw [repairTailP_succ]; positivity

/-- Threshold for the initial block error, fixed before the number of layers. -/
def repairTailDelta (L : ℕ) : ℝ := 1 / (32 * (repairTailB L 0 : ℝ)^4)

theorem repairTailDelta_pos (L : ℕ) : 0 < repairTailDelta L := by
  have := repairTailB_pos L 0
  unfold repairTailDelta
  positivity

private def scaledError (L : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  16 * (repairTailQ L j : ℝ)^2 * (repairTailB L j : ℝ)^4 * repairTailP L p j

private theorem scaledError_succ (L : ℕ) (p : ℝ) (j : ℕ) :
    scaledError L p (j+1) ≤ scaledError L p j ^ 2 := by
  have hq : (1 : ℝ) ≤ repairTailQ L j := by exact_mod_cast repairTailQ_pos L j
  have he : (repairTailQ L j : ℝ)^2 * scaledError L p (j+1) = scaledError L p j ^ 2 := by
    unfold scaledError
    rw [repairTailQ_succ, repairTailB_succ, repairTailP_succ]
    push_cast
    ring
  rw [← he]
  apply le_mul_of_one_le_left _ (one_le_pow₀ hq)
  unfold scaledError
  rw [repairTailP_succ]
  positivity

private theorem scaledError_bound {L : ℕ} {p : ℝ} (hp : 0 ≤ p) (hδ : p ≤ repairTailDelta L)
    (j : ℕ) : scaledError L p j ≤ (1/2 : ℝ)^(j+1) := by
  induction j with
  | zero =>
    have h := repairTailB_pos L 0
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * (repairTailB L 0 : ℝ)^4)).mp hδ
    simp only [scaledError, repairTailQ_zero, repairTailP_zero, Nat.cast_one, one_pow]
    linarith
  | succ j ih =>
    refine (scaledError_succ L p j).trans ?_
    have hnn : 0 ≤ scaledError L p j := by
      have := repairTailP_nonneg L hp j
      unfold scaledError
      positivity
    refine (pow_le_pow_left₀ hnn ih 2).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- The stronger, next-block estimate needed for arbitrary output lengths. -/
theorem repairTailP_bound {L : ℕ} {p : ℝ} (hp : 0 ≤ p) (hδ : p ≤ repairTailDelta L)
    (j : ℕ) : (repairTailQ L (j+1) : ℝ)^2 * repairTailP L p j ≤ (1/2 : ℝ)^(j+1) := by
  refine le_trans ?_ (scaledError_bound hp hδ j)
  unfold scaledError
  refine mul_le_mul_of_nonneg_right ?_ (repairTailP_nonneg L hp j)
  have hb : (1 : ℝ) ≤ repairTailB L j := by exact_mod_cast repairTailB_pos L j
  rw [repairTailQ_succ, Nat.cast_mul, mul_pow, mul_assoc 16]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (show 2 ≤ 4 by norm_num))
    (sq_nonneg _)).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem repairTailP_le_one {L : ℕ} {p : ℝ} (hp : 0 ≤ p) (hδ : p ≤ repairTailDelta L)
    (j : ℕ) : repairTailP L p j ≤ 1 := by
  have hq : (1 : ℝ) ≤ repairTailQ L (j+1) := by exact_mod_cast repairTailQ_pos L (j+1)
  exact (le_mul_of_one_le_left (repairTailP_nonneg L hp j) (one_le_pow₀ hq)).trans
    ((repairTailP_bound hp hδ j).trans (pow_le_one₀ (by norm_num) (by norm_num)))

theorem repairTailP_tendsto {L : ℕ} {p : ℝ} (hp : 0 ≤ p) (hδ : p ≤ repairTailDelta L) :
    Tendsto (fun j ↦ (repairTailQ L (j+1) : ℝ)^2 * repairTailP L p j) atTop (𝓝 0) := by
  exact squeeze_zero (fun j ↦ mul_nonneg (sq_nonneg _) (repairTailP_nonneg L hp j))
    (repairTailP_bound hp hδ)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1))

theorem repairTailP_dominate {L : ℕ} {p : ℝ} {u : ℕ → ℝ}
    (hu : ∀ j, 0 ≤ u j) (h₀ : u 0 ≤ p)
    (hstep : ∀ j, u (j+1) ≤ (repairTailB L j : ℝ)^2 * u j ^ 2) (j : ℕ) :
    u j ≤ repairTailP L p j := by
  induction j with
  | zero => exact h₀
  | succ j ih =>
    exact (hstep j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hu j) ih 2) (sq_nonneg _))

theorem repairTailQ_mul_tendsto {L : ℕ} {p : ℝ} (hp : 0 ≤ p) (hδ : p ≤ repairTailDelta L) :
    Tendsto (fun j ↦ (repairTailQ L j : ℝ) * repairTailP L p j) atTop (𝓝 0) := by
  refine squeeze_zero (fun j ↦ mul_nonneg (Nat.cast_nonneg _) (repairTailP_nonneg L hp j))
    (fun j ↦ mul_le_mul_of_nonneg_right ?_ (repairTailP_nonneg L hp j))
    (repairTailP_tendsto hp hδ)
  have hq := repairTailQ_mono L (Nat.le_succ j)
  exact_mod_cast hq.trans (Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) _)

/-- The entire infinite series of prices can be made strictly smaller than η. -/
theorem repairTail_cost (f : ℕ → ℝ) {C η : ℝ} (_hC : 0 < C)
    (hf : ∀ B : ℕ, 2 ≤ B → 0 ≤ f B ∧ f B ≤ C / (B : ℝ) ^ (1/4 : ℝ)) (hη : 0 < η) :
    ∃ L : ℕ, 0 < L ∧ Summable (fun j ↦ f (repairTailB L j)) ∧
      ∑' j, f (repairTailB L j) < η := by
  let r := ((2 : ℝ) ^ (1/4 : ℝ))⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul C).mul_const (1-r)⁻¹
  rw [mul_zero, zero_mul] at ht
  obtain ⟨L, hL, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually (Iio_mem_nhds hη))).exists
  have hnn (j : ℕ) := (hf _ (repairTailB_ge_two hL j)).1
  have hbound (j : ℕ) : f (repairTailB L j) ≤ C * r ^ L * r ^ j := by
    refine (hf _ (repairTailB_ge_two hL j)).2.trans_eq ?_
    unfold repairTailB r
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (↑(L+j) : ℝ), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      div_eq_mul_inv, ← inv_pow, pow_add, mul_assoc]
  have hg := (hasSum_geometric_of_lt_one hr hr').mul_left (C * r ^ L)
  have hs := Summable.of_nonneg_of_le hnn hbound hg.summable
  exact ⟨L, hL, hs, (hs.tsum_le_tsum hbound hg.summable).trans_lt
    (hg.tsum_eq.trans_lt hsmall)⟩

/-- Uniform finite-layer budgets and a common initial-noise threshold. -/
theorem repairTail_schedule (f : ℕ → ℝ) {C η : ℝ} (hC : 0 < C)
    (hf : ∀ B : ℕ, 2 ≤ B → 0 ≤ f B ∧ f B ≤ C / (B : ℝ) ^ (1/4 : ℝ)) (hη : 0 < η) :
    ∃ L : ℕ, 0 < L ∧ (∀ j, ∑ k ∈ Finset.range j, f (repairTailB L k) < η) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, 0 ≤ p → p ≤ δ → (∀ j, repairTailP L p j ≤ 1) ∧
        Tendsto (fun j ↦ (repairTailQ L (j+1) : ℝ)^2 * repairTailP L p j) atTop (𝓝 0) := by
  obtain ⟨L, hL, hs, ht⟩ := repairTail_cost f hC hf hη
  refine ⟨L, hL, fun j ↦ ?_, repairTailDelta L, repairTailDelta_pos L,
    fun _ hp hδ ↦ ⟨repairTailP_le_one hp hδ, repairTailP_tendsto hp hδ⟩⟩
  exact (hs.sum_le_tsum (Finset.range j)
    (fun k _ ↦ (hf _ (repairTailB_ge_two hL k)).1)).trans_lt ht

end
end Decoupling.LOCC
