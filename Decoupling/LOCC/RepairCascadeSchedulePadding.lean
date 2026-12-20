import Decoupling.LOCC.RepairCascadeSchedule

/-!
# Rounding a requested output length up to complete blocks

The number of extra sites is less than one block. Both the fractional
padding cost and the union bound for the block errors tend to zero.
-/

open Filter
open scoped Topology

namespace Decoupling.LOCC.RepairCascadeSchedule

noncomputable section

variable {f : ℕ → ℕ} {g : ℝ} (s : RepairCascadeSchedule f g)

/-- Minimal number of complete blocks covering an output of length N. -/
def blocks (N : ℕ) : ℕ := ⌈(N:ℝ) / s.m (s.stage N)⌉₊

theorem blocks_bounds (N : ℕ) :
    N ≤ s.blocks N * s.m (s.stage N) ∧
    s.blocks N * s.m (s.stage N) < N + s.m (s.stage N) := by
  have hm : 0 < (s.m (s.stage N):ℝ) := Nat.cast_pos.mpr (s.m_pos _)
  have hl := (div_le_iff₀ hm).mp (Nat.le_ceil ((N:ℝ) / s.m (s.stage N)))
  have hu := (mul_lt_mul_of_pos_right
    (Nat.ceil_lt_add_one (show 0 ≤ (N:ℝ) / s.m (s.stage N) by positivity)) hm)
  rw [add_mul, div_mul_cancel₀ _ hm.ne', one_mul] at hu
  unfold blocks
  exact_mod_cast And.intro hl hu

theorem blocks_le (N : ℕ) : s.blocks N ≤ N := by
  apply Nat.ceil_le.mpr
  exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast s.m_pos (s.stage N))

theorem blocks_error_vanish :
    Tendsto (fun N => (s.blocks N:ℝ) * s.q (s.stage N)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => mul_nonneg (Nat.cast_nonneg _) (s.q_pos _).le)
    (fun N => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (s.blocks_le N)) (s.q_pos _).le)
    s.error_vanish

theorem padding_vanish :
    Tendsto (fun N => ((s.blocks N * s.m (s.stage N) - N : ℕ) : ℝ) / N) atTop (𝓝 0) := by
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) s.size_vanish
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (by have h := (s.blocks_bounds N).2; omega)

/-- Any fixed cost per padded site has vanishing rate. -/
theorem padding_cost_vanish (k : ℕ) :
    Tendsto (fun N => (((s.blocks N * s.m (s.stage N) - N) * k : ℕ) : ℝ) / N)
      atTop (𝓝 0) := by
  simpa only [Nat.cast_mul, div_mul_eq_mul_div, zero_mul] using s.padding_vanish.mul_const (k:ℝ)

end
end Decoupling.LOCC.RepairCascadeSchedule
