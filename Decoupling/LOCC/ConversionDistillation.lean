import Decoupling.LOCC.ConversionSchedule
import Decoupling.LOCC.DistillableEntanglement

/-!
# Distilling the resources for a fixed marginal block

The source provides the Bell pairs. We select actual zero-external-budget
distillation trees and allow arbitrary input lengths. The resulting trees may
output surplus pairs. This step does not yet implement the subsequent repair
channel or assert a global conversion rate.
-/

open scoped ENNReal Topology
open Filter QIT

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Every real rate strictly below the distillable entanglement supplies any
integer demand `B N` on the prescribed padded lengths, with vanishing error. -/
theorem exists_distillation_for_budget (ρ : State (a × b)) (B : ℕ → ℕ) {d : ℝ}
    (hd : 0 < d) (hED : ENNReal.ofReal d < distillableEntanglement ρ) :
    ∃ (y : ℕ → ℕ) (P : ∀ N : ℕ, MultiRoundLOCC
      (TensorPower a (distillLength B d N) × BellHalf 0)
      (TensorPower b (distillLength B d N) × BellHalf 0) (BellHalf (y N)) (BellHalf (y N))),
      Tendsto (fun N ↦ distillError 0 (y N) (P N)
        (ρ.tensorPowerBipartite (distillLength B d N))) atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, B N ≤ y N := by
  unfold distillableEntanglement at hED
  obtain ⟨r, hr, hdr⟩ := lt_sSup_iff.mp hED
  obtain ⟨y, P, herr, hy⟩ := (show achievableDistillRate ρ r from hr)
  refine ⟨fun N ↦ y (distillLength B d N), fun N ↦ P (distillLength B d N),
    herr.comp (distillLength_atTop B d), distillLength_covers B hd (yieldPairs := y) ?_⟩
  filter_upwards [hy] with n hn
  apply (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg (y n))).mp
  rw [ENNReal.ofReal_mul hd.le, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact (mul_le_mul_of_nonneg_right hdr.le zero_le).trans hn

/-- Fixed-block scheduling in Eq. `sm:eq:convert-rate`. For any positive rate
strictly below the displayed bound, both the source length constraint and the
output count hold eventually at *every* input length. The auxiliary outputs
are distilled by the trees above. No uniformity across marginal blocks is used. -/
theorem exists_conversion_schedule (ρ : State (a × b)) {m q : ℕ} (hm : 0 < m)
    {d κ r : ℝ} (hd : 0 < d) (hED : ENNReal.ofReal d < distillableEntanglement ρ)
    (hκ : 0 ≤ κ) (hr : 0 < r) (hrate : r < q / ((m : ℝ) + q * κ / d))
    (B : ℕ → ℕ) (hB : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, (B N : ℝ) ≤ (q * κ + ε) * N) :
    ∃ (N y : ℕ → ℕ) (P : ∀ l : ℕ, MultiRoundLOCC
        (TensorPower a (distillLength B d (N l)) × BellHalf 0)
        (TensorPower b (distillLength B d (N l)) × BellHalf 0)
        (BellHalf (y l)) (BellHalf (y l))),
      Tendsto N atTop atTop ∧
      Tendsto (fun l ↦ distillError 0 (y l) (P l)
        (ρ.tensorPowerBipartite (distillLength B d (N l)))) atTop (𝓝 0) ∧
      ∀ᶠ l in atTop, conversionInputs m B d (N l) ≤ l ∧
        B (N l) ≤ y l ∧ r * l ≤ ((q * N l : ℕ) : ℝ) := by
  have hs : 0 < (m : ℝ) + q * κ / d := by positivity
  have hlt : (m : ℝ) + q * κ / d < q / r :=
    (lt_div_iff₀' hr).mpr ((lt_div_iff₀ hs).mp hrate)
  obtain ⟨c, hsc, hcr⟩ := exists_between hlt
  have hc := hs.trans hsc
  have hrc : r < q / c := (lt_div_iff₀ hc).mpr ((lt_div_iff₀' hr).mp hcr)
  have hN := conversionRepetitions_atTop hc
  obtain ⟨y, P, herr, hy⟩ := exists_distillation_for_budget ρ B hd hED
  refine ⟨conversionRepetitions c, fun l ↦ y (conversionRepetitions c l),
    fun l ↦ P (conversionRepetitions c l), hN, herr.comp hN, ?_⟩
  filter_upwards [conversionRepetitions_fit hc (conversionInputs_eventually_le hd hB hsc),
    hN.eventually hy, (conversionRepetitions_rate q hc).eventually (Ioi_mem_nhds hrc),
    eventually_gt_atTop 0] with l hfit hsup hq hl
  exact ⟨hfit, hsup, ((lt_div_iff₀ (Nat.cast_pos.mpr hl : (0 : ℝ) < l)).mp hq).le⟩

end
end Decoupling.LOCC
