import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

open scoped Topology

open Filter

namespace Decoupling.Probability

noncomputable section

/-!
# Shifted integer budgets and moderate-deviation denominators

Elementary real-analysis bookkeeping for the shifted thresholds `b + 1` that occur in
the flagged tail bounds (`Decoupling.Flagged.Tails`, `Decoupling.LOCC.FlaggedOperational`)
and for the denominator `4 * v * n` of the moderate-deviation exponent
`b^2 / (4 * n * v * log 2)`.  All statements are independent of the deviation
principles: they only concern the convergence of explicit real sequences of natural
budgets.  Terms at `n = 0` are harmless because all limits are taken along `atTop`.
-/

/-- Adding one to an integer budget preserves the linear density `bₙ / n`. -/
theorem tendsto_succ_div_nat {β : ℝ} {b : ℕ → ℕ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 β) := by
  have hone : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsum : Tendsto
      (fun n : ℕ => (b n : ℝ) / (n : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 (β + 0)) :=
    hb.add hone
  rw [add_zero] at hsum
  have heq : (fun n : ℕ => (b n : ℝ) / (n : ℝ) + (1 : ℝ) / (n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    filter_upwards with n
    simp only [Nat.cast_add, Nat.cast_one]
    rw [add_div]
  exact (tendsto_congr' heq).mp hsum

/-- The linear density perturbation caused by adding one to the budget vanishes. -/
theorem tendsto_succ_div_nat_sub_div_nat (b : ℕ → ℕ) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) / (n : ℝ) - (b n : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  have hone : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have heq : (fun n : ℕ => (1 : ℝ) / (n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) / (n : ℝ) - (b n : ℝ) / (n : ℝ)) := by
    filter_upwards with n
    simp only [Nat.cast_add, Nat.cast_one]
    rw [add_div, add_sub_cancel_left]
  exact (tendsto_congr' heq).mp hone

/-- If `bₙ² / n → 0`, then also `bₙ / n → 0`. -/
theorem tendsto_div_nat_of_sq_div_nat {b : ℕ → ℕ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hone : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hbound : Tendsto
      (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using hb.add hone
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ : ℕ => (0 : ℝ))
    (h := fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ) + (1 : ℝ) / (n : ℝ))
    tendsto_const_nhds hbound ?_ ?_
  · filter_upwards with n
    exact div_nonneg (by positivity) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (by nlinarith [sq_nonneg ((b n : ℝ) - 1 / 2)]) hnpos.le

/-- If `bₙ² / n → 0`, then `(bₙ + 1)² / n → 0`. -/
theorem tendsto_succ_sq_div_nat_of_sq_div_nat {b : ℕ → ℕ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_div_nat_of_sq_div_nat hb
  have hone : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hrest : Tendsto
      (fun n : ℕ => 2 * ((b n : ℝ) / (n : ℝ)) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (hdiv.const_mul 2).add hone
  have hsum : Tendsto
      (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ) +
        (2 * ((b n : ℝ) / (n : ℝ)) + (1 : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using hb.add hrest
  have heq : (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ) +
        (2 * ((b n : ℝ) / (n : ℝ)) + (1 : ℝ) / (n : ℝ))) =ᶠ[atTop]
      (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hnpos.ne']
    ring
  exact (tendsto_congr' heq).mp hsum

/-- If `bₙ² / n → ∞`, then `bₙ → ∞`. -/
theorem tendsto_atTop_of_sq_div_nat_atTop {b : ℕ → ℕ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => (b n : ℝ)) atTop atTop := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2) atTop atTop := by
    have hmul : Tendsto
        (fun n : ℕ => ((b n : ℝ) ^ 2 / (n : ℝ)) * (n : ℝ)) atTop atTop :=
      hb.atTop_mul_atTop₀ hnat
    have heq : (fun n : ℕ => ((b n : ℝ) ^ 2 / (n : ℝ)) * (n : ℝ)) =ᶠ[atTop]
        (fun n : ℕ => (b n : ℝ) ^ 2) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      field_simp [hnpos.ne']
    exact (tendsto_congr' heq).mp hmul
  have hroot : Tendsto (fun n : ℕ => √((b n : ℝ) ^ 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hsq
  have heq : (fun n : ℕ => √((b n : ℝ) ^ 2)) =ᶠ[atTop] (fun n : ℕ => (b n : ℝ)) := by
    filter_upwards with n
    exact Real.sqrt_sq (by positivity)
  exact (tendsto_congr' heq).mp hroot

/-- If `bₙ² / n → ∞`, then `(bₙ + 1)² / n → ∞`. -/
theorem tendsto_succ_sq_div_nat_atTop {b : ℕ → ℕ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ hb
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle : (b n : ℝ) ≤ ((b n + 1 : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_one]
    linarith
  have hsq : (b n : ℝ) ^ 2 ≤ ((b n + 1 : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  exact div_le_div_of_nonneg_right hsq hnpos.le

/-- Under `bₙ² / n → ∞`, adding one to the budget does not change the asymptotic ratio of
its square: `(bₙ + 1)² / bₙ² → 1`. -/
theorem tendsto_succ_sq_div_sq {b : ℕ → ℕ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (b n : ℝ) ^ 2) atTop (𝓝 1) := by
  have hb_atTop : Tendsto (fun n : ℕ => (b n : ℝ)) atTop atTop :=
    tendsto_atTop_of_sq_div_nat_atTop hb
  have hinv : Tendsto (fun n : ℕ => (b n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hb_atTop
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim : Tendsto (fun n : ℕ => (1 + (b n : ℝ)⁻¹) ^ 2) atTop (𝓝 1) := by
    simpa using (hone.add hinv).pow 2
  have heq : (fun n : ℕ => (1 + (b n : ℝ)⁻¹) ^ 2) =ᶠ[atTop]
      (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (b n : ℝ) ^ 2) := by
    filter_upwards [hb_atTop.eventually_ge_atTop 1] with n hn
    have hbpos : (0 : ℝ) < (b n : ℝ) := lt_of_lt_of_le zero_lt_one hn
    have hbne : (b n : ℝ) ≠ 0 := hbpos.ne'
    have hb2 : (b n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hbne
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hbne, hb2]
  exact (tendsto_congr' heq).mp hlim

/-- Rescaling the denominator by a nonzero constant divides the finite limit by that
constant: if `bₙ² / n → β` then `bₙ² / (c * n) → β / c`. -/
theorem tendsto_sq_div_mul_n {b : ℕ → ℕ} {β c : ℝ} (hc : c ≠ 0)
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (c * (n : ℝ))) atTop (𝓝 (β / c)) := by
  have h := hb.const_mul c⁻¹
  have heq : (fun n : ℕ => c⁻¹ * ((b n : ℝ) ^ 2 / (n : ℝ))) =ᶠ[atTop]
      (fun n : ℕ => (b n : ℝ) ^ 2 / (c * (n : ℝ))) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcn : c * (n : ℝ) ≠ 0 := mul_ne_zero hc hnpos.ne'
    field_simp [hc, hnpos.ne', hcn]
  have hlim : c⁻¹ * β = β / c := by
    rw [div_eq_mul_inv, mul_comm β c⁻¹]
  rw [hlim] at h
  exact (tendsto_congr' heq).mp h

/-- Rescaling the denominator by a positive constant preserves divergence to infinity. -/
theorem tendsto_sq_div_mul_n_atTop {b : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (c * (n : ℝ))) atTop atTop := by
  have h := hb.const_mul_atTop (inv_pos.mpr hc)
  have heq : (fun n : ℕ => c⁻¹ * ((b n : ℝ) ^ 2 / (n : ℝ))) =ᶠ[atTop]
      (fun n : ℕ => (b n : ℝ) ^ 2 / (c * (n : ℝ))) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcn : c * (n : ℝ) ≠ 0 := mul_ne_zero hc.ne' hnpos.ne'
    field_simp [hc.ne', hnpos.ne', hcn]
  exact (tendsto_congr' heq).mp h

/-- Positive rescaling of the denominator turns a finite limit `β` for `bₙ² / (c * n)` into
the limit `c * β` for `bₙ² / n`. -/
theorem tendsto_sq_div_mul_n_iff {b : ℕ → ℕ} {β c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (c * (n : ℝ))) atTop (𝓝 β) ↔
      Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 (c * β)) := by
  constructor
  · intro h
    have h' := h.const_mul c
    have heq : (fun n : ℕ => c * ((b n : ℝ) ^ 2 / (c * (n : ℝ)))) =ᶠ[atTop]
        (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hcn : c * (n : ℝ) ≠ 0 := mul_ne_zero hc.ne' hnpos.ne'
      field_simp [hc.ne', hnpos.ne', hcn]
    exact (tendsto_congr' heq).mp h'
  · intro h
    have h' := tendsto_sq_div_mul_n (b := b) (c := c) (β := c * β) hc.ne' h
    have hlim : (c * β) / c = β := by
      field_simp [hc.ne']
    simpa [hlim] using h'

/-- Positive rescaling of the denominator preserves divergence of `bₙ²` to infinity. -/
theorem tendsto_sq_div_mul_n_atTop_iff {b : ℕ → ℕ} {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (c * (n : ℝ))) atTop atTop ↔
      Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop := by
  constructor
  · intro h
    have h' := h.const_mul_atTop hc
    have heq : (fun n : ℕ => c * ((b n : ℝ) ^ 2 / (c * (n : ℝ)))) =ᶠ[atTop]
        (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hcn : c * (n : ℝ) ≠ 0 := mul_ne_zero hc.ne' hnpos.ne'
      field_simp [hc.ne', hnpos.ne', hcn]
    exact (tendsto_congr' heq).mp h'
  · intro h
    exact tendsto_sq_div_mul_n_atTop hc h

/-- With `0 < v`, the rescaled denominator `4 * v * n` shifts a finite limit by `4 * v`:
`bₙ² / (4 * v * n) → β` iff `bₙ² / n → 4 * v * β`. -/
theorem tendsto_sq_div_four_mul_n_iff (v : ℝ) (hv : 0 < v) (b : ℕ → ℕ) (β : ℝ) :
    Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (4 * v * (n : ℝ))) atTop (𝓝 β) ↔
      Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 (4 * v * β)) :=
  tendsto_sq_div_mul_n_iff (b := b) (c := 4 * v) (β := β) (mul_pos (show (0 : ℝ) < 4 by norm_num) hv)

/-- With `0 < v`, `bₙ² / (4 * v * n) → 0` iff `bₙ² / n → 0`. -/
theorem tendsto_sq_div_four_mul_n_nhds_zero_iff (v : ℝ) (hv : 0 < v) (b : ℕ → ℕ) :
    Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (4 * v * (n : ℝ))) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_sq_div_mul_n_iff (b := b) (c := 4 * v) (β := 0)
    (mul_pos (show (0 : ℝ) < 4 by norm_num) hv)
  simpa only [mul_zero] using h

/-- With `0 < v`, `bₙ² / (4 * v * n) → ∞` iff `bₙ² / n → ∞`. -/
theorem tendsto_sq_div_four_mul_n_atTop_iff (v : ℝ) (hv : 0 < v) (b : ℕ → ℕ) :
    Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (4 * v * (n : ℝ))) atTop atTop ↔
      Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop :=
  tendsto_sq_div_mul_n_atTop_iff (b := b) (c := 4 * v) (mul_pos (show (0 : ℝ) < 4 by norm_num) hv)

/-- If `bₙ² / n → 0`, then `(bₙ + 1)² / (4 * v * n) → 0` for `0 < v`. -/
theorem tendsto_succ_sq_div_four_mul_n (v : ℝ) (hv : 0 < v) {b : ℕ → ℕ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (4 * v * (n : ℝ))) atTop (𝓝 0) := by
  have h := tendsto_succ_sq_div_nat_of_sq_div_nat hb
  have h' := tendsto_sq_div_mul_n (b := fun n : ℕ => b n + 1) (c := 4 * v) (β := 0)
    (mul_pos (show (0 : ℝ) < 4 by norm_num) hv).ne' h
  simpa only [zero_div] using h'

/-- If `bₙ² / n → ∞`, then `(bₙ + 1)² / (4 * v * n) → ∞` for `0 < v`. -/
theorem tendsto_succ_sq_div_four_mul_n_atTop (v : ℝ) (hv : 0 < v) {b : ℕ → ℕ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (4 * v * (n : ℝ))) atTop atTop := by
  have h := tendsto_succ_sq_div_nat_atTop hb
  exact tendsto_sq_div_mul_n_atTop (b := fun n : ℕ => b n + 1) (c := 4 * v)
    (mul_pos (show (0 : ℝ) < 4 by norm_num) hv) h

/-- With `0 < v`, `(bₙ + 1)² / (4 * v * n) → 0` iff `bₙ² / n → 0`. -/
theorem tendsto_succ_sq_div_four_mul_n_nhds_zero_iff (v : ℝ) (hv : 0 < v) (b : ℕ → ℕ) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (4 * v * (n : ℝ))) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  constructor
  · intro h
    have hshift : Tendsto
        (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
      have h' := (tendsto_sq_div_mul_n_iff (b := fun n : ℕ => b n + 1) (c := 4 * v) (β := 0)
        (mul_pos (show (0 : ℝ) < 4 by norm_num) hv)).mp h
      simpa only [mul_zero] using h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℕ => (0 : ℝ))
      (h := fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ))
      tendsto_const_nhds hshift ?_ ?_
    · filter_upwards with n
      exact div_nonneg (by positivity) (by positivity)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hle : (b n : ℝ) ≤ ((b n + 1 : ℕ) : ℝ) := by
        simp only [Nat.cast_add, Nat.cast_one]
        linarith
      have hsq : (b n : ℝ) ^ 2 ≤ ((b n + 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle 2
      exact div_le_div_of_nonneg_right hsq hnpos.le
  · intro h
    exact tendsto_succ_sq_div_four_mul_n v hv h

/-- With `0 < v`, `(bₙ + 1)² / (4 * v * n) → ∞` iff `bₙ² / n → ∞`. -/
theorem tendsto_succ_sq_div_four_mul_n_atTop_iff (v : ℝ) (hv : 0 < v) (b : ℕ → ℕ) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (4 * v * (n : ℝ))) atTop atTop ↔
      Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop := by
  constructor
  · intro h
    have hshift : Tendsto
        (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)) atTop atTop :=
      (tendsto_sq_div_mul_n_atTop_iff (b := fun n : ℕ => b n + 1) (c := 4 * v)
        (mul_pos (show (0 : ℝ) < 4 by norm_num) hv)).mp h
    have hbplus : Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_atTop_of_sq_div_nat_atTop (b := fun n : ℕ => b n + 1) hshift
    have hlower : Tendsto
        (fun n : ℕ => (1 / 4 : ℝ) * (((b n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)))
        atTop atTop :=
      hshift.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
    refine tendsto_atTop_mono' atTop ?_ hlower
    filter_upwards [eventually_gt_atTop 0, hbplus.eventually_ge_atTop 2] with n hn hb2
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hb1 : (1 : ℝ) ≤ (b n : ℝ) := by
      have h2 : (2 : ℝ) ≤ ((b n + 1 : ℕ) : ℝ) := hb2
      simp only [Nat.cast_add, Nat.cast_one] at h2
      linarith
    have hle2 : (b n : ℝ) + 1 ≤ 2 * (b n : ℝ) := by linarith
    have hsq : ((b n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (b n : ℝ) ^ 2 := by
      have h2 : ((b n + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (b n : ℝ)) ^ 2 := by
        simp only [Nat.cast_add, Nat.cast_one]
        exact pow_le_pow_left₀ (by positivity) hle2 2
      nlinarith [h2]
    have hdiv := div_le_div_of_nonneg_right hsq hnpos.le
    calc
      (1 / 4 : ℝ) * (((b n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ))
          ≤ (1 / 4 : ℝ) * (4 * (b n : ℝ) ^ 2 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ = (b n : ℝ) ^ 2 / (n : ℝ) := by
        field_simp [hnpos.ne']
  · intro h
    exact tendsto_succ_sq_div_four_mul_n_atTop v hv h

/-- Under `bₙ² / n → ∞` and `0 < v`, the shifted and unshifted moderate-deviation ratios
with denominator `4 * v * n` are asymptotically equal:
`((bₙ + 1)² / (4 * v * n)) / (bₙ² / (4 * v * n)) → 1`. -/
theorem tendsto_succ_sq_div_four_mul_n_div_sq_div_four_mul_n (v : ℝ) (hv : 0 < v)
    {b : ℕ → ℕ} (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => (((b n + 1 : ℕ) : ℝ) ^ 2 / (4 * v * (n : ℝ))) /
        ((b n : ℝ) ^ 2 / (4 * v * (n : ℝ)))) atTop (𝓝 1) := by
  have h4 := tendsto_succ_sq_div_sq hb
  have hc : (4 : ℝ) * v ≠ 0 := (mul_pos (show (0 : ℝ) < 4 by norm_num) hv).ne'
  have heq : (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (b n : ℝ) ^ 2) =ᶠ[atTop]
      (fun n : ℕ => (((b n + 1 : ℕ) : ℝ) ^ 2 / (4 * v * (n : ℝ))) /
        ((b n : ℝ) ^ 2 / (4 * v * (n : ℝ)))) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hd : (4 : ℝ) * v * (n : ℝ) ≠ 0 := mul_ne_zero hc hnpos.ne'
    rw [div_div_div_cancel_right₀ hd]
  exact (tendsto_congr' heq).mp h4

end

end Decoupling.Probability
