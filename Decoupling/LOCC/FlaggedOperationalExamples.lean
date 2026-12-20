import Decoupling.LOCC.FlaggedOperational

/-! # Regression suite for `Decoupling.LOCC.FlaggedOperational` -/
open scoped BigOperators ComplexOrder MatrixOrder unitInterval NNReal ProbabilityTheory Topology

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.LOCC

open Decoupling.Probability

noncomputable section

/-- See `iidOperationalError_flagged_eq_zero_iff`. -/
example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (n b : ℕ) : iidOperationalError n b (flaggedQutritState p) = 0 ↔ n ≤ b :=
  iidOperationalError_flagged_eq_zero_iff p hp0 hp1 n b

/-- See `tendsto_iidOperationalError_flagged_clt`. -/
example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (u : ℝ) (hu : 0 ≤ u) (b : ℕ → ℕ) (hb : Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop (𝓝 u)) : Tendsto (fun n => iidOperationalError n (b n) (flaggedQutritState p)) atTop (𝓝 (2 * (gaussianReal 0 (signedVariance p)).real (Ioi u))) :=
  tendsto_iidOperationalError_flagged_clt p hp0 hp1 u hu b hb

/-- See `tendsto_iidOperationalError_flagged_clt_cdf`. -/
example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (u : ℝ) (hu : 0 ≤ u) (b : ℕ → ℕ) (hb : Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop (𝓝 u)) : Tendsto (fun n => iidOperationalError n (b n) (flaggedQutritState p)) atTop (𝓝 (2 * (1 - standardNormalCDF (u / √(2 * (p : ℝ) * (1 - p)))))) :=
  tendsto_iidOperationalError_flagged_clt_cdf p hp0 hp1 u hu b hb

/-- See `tendsto_iidOperationalError_flagged_clt_cdf_of_eq_half`. -/
example (p : unitInterval) (hp : (p : ℝ) = 1 / 2) (u : ℝ) (hu : 0 ≤ u) (b : ℕ → ℕ) (hb : Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop (𝓝 u)) : Tendsto (fun n => iidOperationalError n (b n) (flaggedQutritState p)) atTop (𝓝 (2 * (1 - standardNormalCDF (√2 * u)))) :=
  tendsto_iidOperationalError_flagged_clt_cdf_of_eq_half p hp u hu b hb

/-- See `tendsto_iidOperationalError_flagged_zero_iff`. -/
example (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (b : ℕ → ℕ) : Tendsto (fun n => iidOperationalError n (b n) (flaggedQutritState p)) atTop (𝓝 0) ↔ Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop atTop :=
  tendsto_iidOperationalError_flagged_zero_iff p hp0 hp1 b

/-- See `iidOperationalError_flagged_le_two_independentTail`. -/
example (p : unitInterval) (n b : ℕ) :
    iidOperationalError n b (flaggedQutritState p) ≤
      2 * Decoupling.Flagged.independentTailGE n (p : ℝ) (b + 1) :=
  iidOperationalError_flagged_le_two_independentTail p n b

/-- See `two_mul_one_sub_zpow_mul_independentTail_le_iidOperationalError`. -/
example (p : unitInterval) (n b s : ℕ) (hs : 1 ≤ s) :
    2 * (1 - (2 : ℝ) ^ (-(s : ℤ))) * Decoupling.Flagged.independentTailGE n (p : ℝ) (b + s) ≤
      iidOperationalError n b (flaggedQutritState p) :=
  two_mul_one_sub_zpow_mul_independentTail_le_iidOperationalError p n b s hs

/-- Numeric regression: one flagged pair at `p = 1/2` with no Bell pair. The
optimal conditional scores are `3/4` for the input count `0` (the target weight
is `1/2` on each count and the gain on count `1` is only `1/2`) and `1` for the
input count `1`; the operational error is `2 · (1/2) · (1/4) = 1/4`. -/
example : iidOperationalError 1 0 (flaggedQutritState ⟨1 / 2, by norm_num, by norm_num⟩) = 1 / 4 := by
  classical
  rw [iidOperationalError_eq_flaggedError]
  have hpc : ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ) = 1 / 2 := rfl
  rw [hpc]
  have hscore : ∀ (j : Fin 2) (q : Fin 2 → ℝ),
      Decoupling.Flagged.conditionalScore 1 (1 / 2 : ℝ) 0 j q =
        min (1 / 2 : ℝ) (Decoupling.Flagged.gain (j : ℕ) 0 0 * q 0) +
          min (1 / 2 : ℝ) (Decoupling.Flagged.gain (j : ℕ) 0 1 * q 1) := by
    intro j q
    unfold Decoupling.Flagged.conditionalScore
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    norm_num [Decoupling.Flagged.binomialWeight]
  have hg0 : Decoupling.Flagged.gain 0 0 0 = 1 ∧ Decoupling.Flagged.gain 0 0 1 = 1 / 2 := by
    constructor <;> norm_num [Decoupling.Flagged.gain]
  have hg1 : Decoupling.Flagged.gain 1 0 0 = 1 ∧ Decoupling.Flagged.gain 1 0 1 = 1 := by
    constructor <;> norm_num [Decoupling.Flagged.gain]
  have hq' : (fun _ : Fin 2 => 1 / 2) ∈ Decoupling.Flagged.ProbabilitySimplex 1 := by
    norm_num [Decoupling.Flagged.ProbabilitySimplex, Fin.sum_univ_two]
  have hopt1 : Decoupling.Flagged.conditionalOptimum 1 (1 / 2 : ℝ) 0 1 = 1 := by
    apply le_antisymm
    · exact Decoupling.Flagged.conditionalOptimum_le_one 1 (1 / 2 : ℝ) 0 1
    · have hle := Decoupling.Flagged.le_conditionalOptimum 1 (1 / 2 : ℝ) 0 1 hq'
      rw [hscore 1 _] at hle
      simp only [Fin.val_one] at hle
      rw [hg1.1, hg1.2] at hle
      calc 1 = min (1 / 2 : ℝ) (1 * (1 / 2)) + min (1 / 2 : ℝ) (1 * (1 / 2)) := by
            norm_num [min_def]
        _ ≤ _ := hle
  have hopt0 : Decoupling.Flagged.conditionalOptimum 1 (1 / 2 : ℝ) 0 0 = 3 / 4 := by
    apply le_antisymm
    · apply Decoupling.Flagged.conditionalOptimum_le
      intro q hq
      have hmem : (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1 := by
        simpa [Decoupling.Flagged.ProbabilitySimplex] using hq
      have hq0 : 0 ≤ q 0 := hmem.1 0
      have hq1 : 0 ≤ q 1 := hmem.1 1
      have hsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hmem.2
      rw [hscore 0 q]
      simp only [Fin.val_zero]
      rw [hg0.1, hg0.2, one_mul]
      have hle : min (1 / 2 : ℝ) (1 / 2 * q 1) ≤ 1 / 2 * q 1 := min_le_right _ _
      by_cases h : q 0 ≤ 1 / 2
      · rw [min_eq_right h]
        nlinarith
      · rw [min_eq_left (by linarith)]
        nlinarith
    · have hle := Decoupling.Flagged.le_conditionalOptimum 1 (1 / 2 : ℝ) 0 0 hq'
      rw [hscore 0 _] at hle
      simp only [Fin.val_zero] at hle
      rw [hg0.1, hg0.2] at hle
      calc 3 / 4 = min (1 / 2 : ℝ) (1 * (1 / 2)) + min (1 / 2 : ℝ) (1 / 2 * (1 / 2)) := by
            norm_num [min_def]
        _ ≤ _ := hle
  rw [Decoupling.Flagged.flaggedError, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  norm_num [Decoupling.Flagged.binomialWeight, hopt0, hopt1]

end

end Decoupling.LOCC
