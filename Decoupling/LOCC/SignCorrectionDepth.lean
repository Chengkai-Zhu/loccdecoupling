import Decoupling.LOCC.SignCorrectionExact

/-!
# Counting rotation stages with the inclusive weak cutoff

Follow the wrong-sign path from stage zero. Each weak attempt doubles the
angle on failure. Teleportation first occurs strictly above the cutoff.
These counts concern rotation stages. Each stage may use several local
instrument nodes in the compiled protocol.
-/

namespace Decoupling.LOCC.SingleRotation

/-- The weak requests are exactly the initial segment of length `groupOf x`. -/
theorem weak_stage_iff {x : ℝ} (hx : x ≠ 0) (j : ℕ) :
    |correctionAngle j x| ≤ 1 / 2 ↔ j < groupOf x := by
  rw [correctionAngle, abs_mul, abs_of_pos (pow_pos (by norm_num) j),
    groupOf, ← Nat.succ_le_iff, Nat.le_floor_iff' (Nat.succ_ne_zero _),
    Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast,
    pow_succ, le_div_iff₀ (by norm_num), le_div_iff₀ (abs_pos.mpr hx)]
  rw [mul_right_comm]

private theorem strict_stage_iff {x : ℝ} (hx : x ≠ 0) (j : ℕ) :
    |correctionAngle j x| < 1 / 2 ↔ j < ⌈Real.logb 2 (1 / (2 * |x|))⌉₊ := by
  rw [correctionAngle, abs_mul, abs_of_pos (pow_pos (by norm_num) j), Nat.lt_ceil,
    Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast,
    lt_div_iff₀ (by norm_num), lt_div_iff₀ (by positivity), mul_comm 2 |x|, mul_assoc]

/-- Count the terminal teleportation as one rotation stage. The inclusive
cutoff adds one more weak attempt exactly when doubling hits 1/2. -/
theorem rotation_stage_count_eq {x : ℝ} (hx : x ≠ 0) :
    let n := ⌈Real.logb 2 (1 / (2 * |x|))⌉₊
    groupOf x + 1 = n + if |correctionAngle n x| = 1 / 2 then 2 else 1 := by
  let n := ⌈Real.logb 2 (1 / (2 * |x|))⌉₊
  have hlo : n ≤ groupOf x := by
    by_contra! h
    have hw := (strict_stage_iff hx (groupOf x)).mpr h
    exact (lt_irrefl _) ((weak_stage_iff hx _).mp hw.le)
  have hhi : groupOf x ≤ n + 1 := groupOf_le_ceil_log hx
  have hcut : 1 / 2 ≤ |correctionAngle n x| :=
    le_of_not_gt fun h ↦ (lt_irrefl n) ((strict_stage_iff hx n).mp h)
  change groupOf x + 1 = n + if |correctionAngle n x| = 1 / 2 then 2 else 1
  split
  · rename_i he
    have := (weak_stage_iff hx n).mp he.le
    omega
  · rename_i hn
    have : ¬ n < groupOf x :=
      fun h ↦ hn (le_antisymm ((weak_stage_iff hx n).mpr h) hcut)
    omega

/-- The first high-angle request is at index `groupOf x`. Including that
request gives the worst-case count of rotation stages. -/
theorem rotation_stage_bound {x : ℝ} (hx : x ≠ 0) :
    (∀ j < groupOf x, |correctionAngle j x| ≤ 1 / 2) ∧
    1 / 2 < |correctionAngle (groupOf x) x| ∧
    groupOf x + 1 ≤ ⌈Real.logb 2 (1 / (2 * |x|))⌉₊ + 2 :=
  ⟨fun j ↦ (weak_stage_iff hx j).mpr,
    lt_of_not_ge fun h ↦ (lt_irrefl _) ((weak_stage_iff hx _).mp h),
    Nat.succ_le_succ (groupOf_le_ceil_log hx)⟩

end Decoupling.LOCC.SingleRotation
