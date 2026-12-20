import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer schedules for the conversion rate (Eq. `sm:eq:convert-rate`)

Fix the marginal block before increasing the repetition count. A budget with
only an eventual upper bound on its slope suffices. The ceiling of the square
root makes the distillation length diverge even for zero Bell demand. The
floor in the second step handles every sufficiently large source length.

These are resource and rate estimates. Constructing the LOCC channels that
use the resources is separate.
-/

open Filter
open scoped Topology

namespace Decoupling.LOCC
noncomputable section

/-- Additional source copies reserved for distillation in a block of `N` repetitions. -/
def distillLength (B : ℕ → ℕ) (d : ℝ) (N : ℕ) : ℕ :=
  ⌈(B N : ℝ) / d⌉₊ + ⌈Real.sqrt N⌉₊

/-- The second summand handles bounded, oscillating and zero budgets alike. -/
theorem distillLength_atTop (B : ℕ → ℕ) (d : ℝ) :
    Tendsto (distillLength B d) atTop atTop := by
  have h : Tendsto (fun N : ℕ ↦ ⌈Real.sqrt N⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_atTop_mono (fun N ↦ Nat.le_add_left _ _) h

/-- Rounding up supplies enough Bell pairs for any eventual distillation yield at rate `d`. -/
theorem distillLength_covers (B : ℕ → ℕ) {d : ℝ} (hd : 0 < d) {yieldPairs : ℕ → ℕ}
    (hy : ∀ᶠ k : ℕ in atTop, d * (k : ℝ) ≤ (yieldPairs k : ℝ)) :
    ∀ᶠ N in atTop, B N ≤ yieldPairs (distillLength B d N) := by
  filter_upwards [(distillLength_atTop B d).eventually hy] with N hN
  have h : (B N : ℝ) / d ≤ (distillLength B d N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  exact (Nat.cast_le (α := ℝ)).mp (((div_le_iff₀' hd).mp h).trans hN)

/-- The ceiling error of the distillation length is bounded by two extra copies. -/
theorem distillLength_lt (B : ℕ → ℕ) {d : ℝ} (hd : 0 < d) (N : ℕ) :
    (distillLength B d N : ℝ) < B N / d + Real.sqrt N + 2 := by
  simp only [distillLength, Nat.cast_add]
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (B N : ℝ) / d by positivity),
    Nat.ceil_lt_add_one (Real.sqrt_nonneg (N : ℝ))]

/-- Sublinear overhead after ceiling both terms of the distillation length. -/
theorem distillLength_overhead (B : ℕ → ℕ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun N : ℕ ↦ ((distillLength B d N : ℝ) - B N / d) / N) atTop (𝓝 0) := by
  have hs : Tendsto (fun N : ℕ ↦ Real.sqrt N / (N : ℝ)) atTop (𝓝 0) := by
    have hi : Tendsto (fun N : ℕ ↦ (Real.sqrt N)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Real.sqrt_div_self] using hi
  have hi : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun N : ℕ ↦ (Real.sqrt N + 2) / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, add_mul, mul_zero, add_zero] using hs.add (hi.const_mul 2)
  refine squeeze_zero (fun N ↦ ?_) (fun N ↦ ?_) hu
  · exact div_nonneg (sub_nonneg.mpr ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr (Nat.le_add_right _ _)))) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right (by linarith [distillLength_lt B hd N]) (Nat.cast_nonneg _)

/-- Source length of the block, including all copies consumed by distillation. -/
def conversionInputs (m : ℕ) (B : ℕ → ℕ) (d : ℝ) (N : ℕ) : ℕ :=
  m * N + distillLength B d N

/-- Eventual upper slope transfers through integer rounding. This also applies when
the actual budget is strictly smaller than the analytic upper estimate. -/
theorem conversionInputs_eventually_le {m : ℕ} {B : ℕ → ℕ} {d β c : ℝ} (hd : 0 < d)
    (hB : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, (B N : ℝ) ≤ (β + ε) * N)
    (hc : (m : ℝ) + β / d < c) :
    ∀ᶠ N in atTop, (conversionInputs m B d N : ℝ) ≤ c * N := by
  let η := (c - ((m : ℝ) + β / d)) / 2
  have hη : 0 < η := by unfold η; linarith
  filter_upwards [hB (η * d) (mul_pos hη hd),
    (distillLength_overhead B hd).eventually (Iio_mem_nhds hη),
    eventually_gt_atTop 0] with N hN herr hpos
  have hn : (0 : ℝ) < N := by exact_mod_cast hpos
  have h₁ : (B N : ℝ) / d ≤ (β / d + η) * N := by
    apply (div_le_iff₀ hd).mpr
    convert hN using 1
    field_simp
  have h₂ := (div_lt_iff₀ hn).mp herr
  have heq : c = (m : ℝ) + β / d + η + η := by unfold η; ring
  simp only [conversionInputs, Nat.cast_add, Nat.cast_mul]
  rw [heq]
  linarith

/-- Repetition count at arbitrary input length `l`, with slack in the per-block price `c`. -/
def conversionRepetitions (c : ℝ) (l : ℕ) : ℕ := ⌊c⁻¹ * (l : ℝ)⌋₊

theorem conversionRepetitions_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (conversionRepetitions c) atTop atTop :=
  tendsto_nat_floor_mul_atTop _ (inv_pos.mpr hc)

/-- The chosen integer number of repetitions fits inside every sufficiently large input. -/
theorem conversionRepetitions_fit {c : ℝ} (hc : 0 < c) {cost : ℕ → ℕ}
    (hcost : ∀ᶠ N in atTop, (cost N : ℝ) ≤ c * N) :
    ∀ᶠ l in atTop, cost (conversionRepetitions c l) ≤ l := by
  filter_upwards [(conversionRepetitions_atTop hc).eventually hcost] with l hl
  have hf : (conversionRepetitions c l : ℝ) ≤ c⁻¹ * l :=
    Nat.floor_le (by positivity)
  have h : (cost (conversionRepetitions c l) : ℝ) ≤ l :=
    hl.trans ((mul_le_mul_of_nonneg_left hf hc.le).trans_eq (mul_inv_cancel_left₀ hc.ne' _))
  exact_mod_cast h

/-- The floor loses no asymptotic rate for the fixed block. -/
theorem conversionRepetitions_rate (q : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun l : ℕ ↦ ((q * conversionRepetitions c l : ℕ) : ℝ) / l)
      atTop (𝓝 ((q : ℝ) / c)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (inv_pos.mpr hc).le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [conversionRepetitions, Function.comp_def, Nat.cast_mul, mul_div_assoc,
    div_eq_mul_inv, mul_assoc] using h.const_mul (q : ℝ)

end
end Decoupling.LOCC
