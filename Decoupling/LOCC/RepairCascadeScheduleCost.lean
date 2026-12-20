import Decoupling.LOCC.RepairCascadeSchedule
import Decoupling.LOCC.RepairOracleTailIndex

/-!
# Integer budgets for a cascade with fixed replacement cost

Use the geometrically increasing arities from the repair tail. The integer
cost recurrence includes a fresh replacement budget for every column. Its
cost per original copy is the partial sum of the layer prices.
-/

open Filter
open scoped Topology

namespace Decoupling.LOCC

noncomputable section

private def cascadeCost (f : ℕ → ℕ) (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => repairTailB L i * cascadeCost f L i + repairTailQ L i * f (repairTailB L i)

private theorem cascadeCost_eq (f : ℕ → ℕ) (L i : ℕ) :
    (cascadeCost f L i : ℝ) =
      (∑ j ∈ Finset.range i, (f (repairTailB L j) : ℝ) / repairTailB L j) * repairTailQ L i := by
  induction i with
  | zero => simp [cascadeCost]
  | succ i ih =>
    rw [cascadeCost, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ih, Finset.sum_range_succ,
      repairTailQ_succ, Nat.cast_mul]
    have hb : (repairTailB L i : ℝ) ≠ 0 := by exact_mod_cast (repairTailB_pos L i).ne'
    field_simp

/-- A quarter-power bound on the price per site supplies an entire schedule. -/
theorem exists_repairCascadeSchedule_of_bound (f : ℕ → ℕ) {C g : ℝ}
    (hC : 0 < C) (hf : ∀ B : ℕ, 2 ≤ B → (f B : ℝ) / B ≤ C / (B : ℝ)^(1/4:ℝ))
    (hg : 0 < g) : Nonempty (RepairCascadeSchedule f g) := by
  obtain ⟨L, hL, hsum, δ, hδ, ht⟩ :=
    repairTail_schedule (fun B => (f B:ℝ) / B) hC (fun B hB => ⟨by positivity, hf B hB⟩) hg
  have hlim := (ht δ hδ.le le_rfl).2
  refine ⟨{
    B := repairTailB L
    m := repairTailQ L
    c := cascadeCost f L
    q := repairTailP L δ
    stage := repairTailIndex L
    B_ge := repairTailB_ge_two hL
    m_zero := repairTailQ_zero L
    m_succ := fun i => (repairTailQ_succ L i).trans (Nat.mul_comm _ _)
    m_pos := repairTailQ_pos L
    c_zero := rfl
    c_succ := fun _ => rfl
    cost_le := fun i => (cascadeCost_eq f L i).trans_le
      (mul_le_mul_of_nonneg_right (hsum i).le (Nat.cast_nonneg _))
    q_pos := ?_
    q_succ := fun i => (repairTailP_succ L δ i).symm.le
    size_grows := tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (repairTailQ_ge hL i))
      tendsto_id
    error_decay := by simpa only [mul_comm] using hlim
    stage_bounds := fun _ hN => repairTailIndex_spec hL hN
    size_vanish := repairTailIndex_div_tendsto L
    error_vanish := repairTailIndex_mul_tendsto hL hδ.le hlim
  }⟩
  intro i
  induction i with
  | zero => exact hδ
  | succ i ih =>
    rw [repairTailP_succ]
    exact mul_pos (pow_pos (Nat.cast_pos.mpr (repairTailB_pos L i)) _) (pow_pos ih _)

/-- The constant k may be any fixed cost per column, independently of the layer size. -/
theorem exists_repairCascadeSchedule (b : Type) [Fintype b] (k : ℕ)
    {g : ℝ} (hg : 0 < g) :
    Nonempty (RepairCascadeSchedule
      (fun B => RepairGrover.iterations B 1 * repairOracleBudget b B + k) g) := by
  obtain ⟨C, hC, h⟩ := repairOracleTileCost PUnit b
  refine exists_repairCascadeSchedule_of_bound _ (show 0 < C + k by positivity) ?_ hg
  intro B hB
  have h1 : 1 ≤ (B:ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have ht := Real.rpow_le_self_of_one_le h1 (by norm_num : (1/4:ℝ) ≤ 1)
  have hk := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k)
    (show 0 < (B:ℝ)^(1/4:ℝ) by positivity) ht
  have hc := (h B hB).2
  rw [Nat.cast_add, add_div] at hc
  rw [Nat.cast_add, add_div, add_div]
  exact add_le_add ((le_add_of_nonneg_right (by positivity)).trans hc) hk

end
end Decoupling.LOCC
