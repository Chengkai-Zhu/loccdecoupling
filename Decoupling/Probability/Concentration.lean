import Decoupling.Flagged.Asymptotics
import Decoupling.Probability.GaussianTail
import Mathlib.Analysis.SpecificLimits.Basic

open scoped BigOperators NNReal ProbabilityTheory unitInterval Topology

open Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-- The signed count sum has mean zero. -/
theorem integral_signedCountSum (p : unitInterval) (n : ℕ) :
    ∫ ω, signedCountSum p n ω ∂countMeasure p = 0 := by
  unfold signedCountSum
  rw [integral_finsetSum]
  · simp [integral_signedIncrement]
  · intro i hi
    exact (memLp_signedIncrement p i).integrable one_le_two

/-- Independence gives the exact variance of the first `n` signed increments. -/
theorem variance_signedCountSum (p : unitInterval) (n : ℕ) :
    Var[signedCountSum p n; countMeasure p] =
      (n : ℝ) * (2 * (p : ℝ) * (1 - p)) := by
  have hpair : Set.Pairwise (↑(Finset.range n) : Set ℕ)
      (fun i j => signedIncrement p i ⟂ᵢ[countMeasure p] signedIncrement p j) := by
    intro i hi j hj hij
    exact (iIndepFun_signedIncrement p).indepFun hij
  have h := IndepFun.variance_sum
    (μ := countMeasure p) (X := signedIncrement p) (s := Finset.range n)
    (fun i hi => memLp_signedIncrement p i) hpair
  have hfun : signedCountSum p n = ∑ i ∈ Finset.range n, signedIncrement p i := by
    funext ω
    simp [signedCountSum]
  rw [hfun]
  simpa [variance_signedIncrement] using h

/-- Chebyshev's inequality for the exact independent-count tail. -/
theorem independentTailGE_le_variance_div_sq (p : unitInterval) (n t : ℕ) (ht : 0 < t) :
    Flagged.independentTailGE n (p : ℝ) t ≤
      (n : ℝ) * (2 * (p : ℝ) * (1 - p)) / (t : ℝ) ^ 2 := by
  have htreal : 0 < (t : ℝ) := by exact_mod_cast ht
  have hmem : MemLp (signedCountSum p n) 2 (countMeasure p) := by
    unfold signedCountSum
    exact memLp_finsetSum (Finset.range n) (fun i hi => memLp_signedIncrement p i)
  have hcheb := meas_ge_le_variance_div_sq hmem htreal
  rw [integral_signedCountSum, variance_signedCountSum] at hcheb
  have hsubset : {ω | (t : ℝ) ≤ signedCountSum p n ω} ⊆
      {ω | (t : ℝ) ≤ |signedCountSum p n ω - 0|} := by
    intro ω hω
    simp only [mem_ofPred_eq, sub_zero]
    exact hω.trans (le_abs_self _)
  have hle := (measure_mono hsubset).trans hcheb
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have hv : 0 ≤ 2 * (p : ℝ) * (1 - p) :=
    mul_nonneg (mul_nonneg (by norm_num) p.2.1) (sub_nonneg.mpr p.2.2)
  rw [ENNReal.toReal_ofReal
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hv) (sq_nonneg _))] at hreal
  rw [independentTailGE_eq_measure_signedCountSum]
  exact hreal

/-- Raising the threshold can only decrease the signed-count upper tail. -/
theorem independentTailGE_antitone (p : unitInterval) (n : ℕ) {s t : ℕ} (hst : s ≤ t) :
    Flagged.independentTailGE n (p : ℝ) t ≤ Flagged.independentTailGE n (p : ℝ) s := by
  rw [independentTailGE_eq_measure_signedCountSum,
    independentTailGE_eq_measure_signedCountSum]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  exact (by exact_mod_cast hst : (s : ℝ) ≤ (t : ℝ)).trans hω

/-- A fixed real multiple of `√n`, rounded down, has the expected square-root-scale limit. -/
theorem tendsto_natFloor_mul_sqrt_div_sqrt (M : ℝ) (hM : 0 < M) :
    Tendsto (fun n : ℕ => ((⌊M * √(n : ℝ)⌋₊ : ℕ) : ℝ) / √(n : ℝ)) atTop (𝓝 M) := by
  have hroot : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun n : ℕ => M * √(n : ℝ)) atTop atTop := hroot.const_mul_atTop hM
  have hfloor := (tendsto_nat_floor_div_atTop (R := ℝ)).comp hx
  have h := hfloor.const_mul M
  rw [mul_one] at h
  have heq : (fun n : ℕ => M * (((⌊M * √(n : ℝ)⌋₊ : ℕ) : ℝ) / (M * √(n : ℝ)))) =ᶠ[atTop]
      (fun n => ((⌊M * √(n : ℝ)⌋₊ : ℕ) : ℝ) / √(n : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hroot0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
    field_simp
  exact (tendsto_congr' heq).mp h

/-- Super-square-root budgets drive the finite variational flagged error to zero. -/
theorem tendsto_flaggedError_of_budget_div_sqrt_atTop (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (b : ℕ → ℕ)
    (hb : Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop atTop) :
    Tendsto (fun n => Flagged.flaggedError n (p : ℝ) (b n)) atTop (𝓝 0) := by
  let v : ℝ := 2 * (p : ℝ) * (1 - p)
  have hv : 0 ≤ v := mul_nonneg (mul_nonneg (by norm_num) p.2.1) (sub_nonneg.mpr p.2.2)
  have hinv : Tendsto (fun n => ((b n : ℝ) / √(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hb
  have hmajor : Tendsto
      (fun n => 2 * (v * (((b n : ℝ) / √(n : ℝ))⁻¹) ^ 2)) atTop (𝓝 0) := by
    simpa using (hinv.pow 2).const_mul v |>.const_mul (2 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ : ℕ => (0 : ℝ))
    (h := fun n => 2 * (v * (((b n : ℝ) / √(n : ℝ))⁻¹) ^ 2))
    tendsto_const_nhds hmajor
  · filter_upwards with n
    exact Flagged.flaggedError_nonneg hp0.le hp1.le
  · filter_upwards [eventually_gt_atTop 0, hb.eventually_ge_atTop 1] with n hn hr
    have hroot : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hbreal : 0 < (b n : ℝ) := by
      apply (div_pos_iff_of_pos_right hroot).mp
      exact zero_lt_one.trans_le hr
    calc
      Flagged.flaggedError n (p : ℝ) (b n) ≤
          2 * Flagged.independentTailGE n (p : ℝ) (b n + 1) :=
        Flagged.flaggedError_le_two_independentTail hp0.le hp1.le
      _ ≤ 2 * ((n : ℝ) * v / ((b n + 1 : ℕ) : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
        exact independentTailGE_le_variance_div_sq p n (b n + 1) (Nat.succ_pos _)
      _ ≤ 2 * (v * (((b n : ℝ) / √(n : ℝ))⁻¹) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
        rw [inv_div, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        have hden : (b n : ℝ) ^ 2 ≤ ((b n + 1 : ℕ) : ℝ) ^ 2 := by
          have hle : (b n : ℝ) ≤ ((b n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (b n)
          nlinarith
        calc
          (n : ℝ) * v / ((b n + 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) * v / (b n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hv)
              (sq_pos_of_pos hbreal) hden
          _ = v * ((n : ℝ) / (b n : ℝ) ^ 2) := by ring

/-- If the variational flagged error tends to zero, the budget must grow faster than `√n`. -/
theorem budget_div_sqrt_atTop_of_tendsto_flaggedError (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (b : ℕ → ℕ)
    (he : Tendsto (fun n => Flagged.flaggedError n (p : ℝ) (b n)) atTop (𝓝 0)) :
    Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop atTop := by
  by_contra hb
  rw [tendsto_atTop] at hb
  push Not at hb
  obtain ⟨C, hC⟩ := hb
  let M : ℝ := max (C + 1) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCM : C < M := (lt_add_one C).trans_le (le_max_left _ _)
  let c : ℕ → ℕ := fun n => ⌊M * √(n : ℝ)⌋₊
  have hc : Tendsto (fun n => (c n : ℝ) / √(n : ℝ)) atTop (𝓝 M) := by
    simpa [c] using tendsto_natFloor_mul_sqrt_div_sqrt M hM
  have hroot : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hone : Tendsto (fun n : ℕ => (1 : ℝ) / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hroot
  let L : ℝ := (gaussianReal 0 (signedVariance p)).real (Set.Ioi M)
  have hF : Tendsto (fun n => Flagged.independentTailGE n (p : ℝ) (c n + 1)) atTop (𝓝 L) := by
    have h := tendsto_independentTailGE_of_tendsto_budget
      p hp0 hp1 c (fun _ => 1) M hc (by simpa using hone)
    simpa [L] using h
  have hL : 0 < L := gaussianReal_real_Ioi_pos M _ (signedVariance_ne_zero p hp0 hp1)
  have hL2 : L / 2 < L := by linarith
  have hL20 : 0 < L / 2 := by linarith
  have hsmall := he.eventually_lt_const hL20
  have hlarge := hF.eventually_const_lt hL2
  have hfreq := (hC.and_eventually (eventually_gt_atTop 0)).and_eventually (hsmall.and hlarge)
  obtain ⟨n, ⟨⟨hnC, hn⟩, hnsmall, hnlarge⟩⟩ := hfreq.exists
  have hroot0 : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hbc : b n ≤ c n := by
    change b n ≤ ⌊M * √(n : ℝ)⌋₊
    exact Nat.le_floor ((div_lt_iff₀ hroot0).mp (hnC.trans hCM)).le
  have htail := independentTailGE_antitone p n (Nat.add_le_add_right hbc 1)
  have hlow : Flagged.independentTailGE n (p : ℝ) (b n + 1) ≤
      Flagged.flaggedError n (p : ℝ) (b n) := by
    have h := Flagged.two_mul_one_sub_zpow_mul_independentTail_le_flaggedError
      (n := n) (p := (p : ℝ)) (b := b n) (s := 1) hp0.le hp1.le (le_refl 1)
    norm_num at h
    exact h
  linarith

/-- Exact zero-error threshold for the finite flagged variational expression. -/
theorem tendsto_flaggedError_zero_iff (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (b : ℕ → ℕ) :
    Tendsto (fun n => Flagged.flaggedError n (p : ℝ) (b n)) atTop (𝓝 0) ↔
      Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop atTop := by
  constructor
  · exact budget_div_sqrt_atTop_of_tendsto_flaggedError p hp0 hp1 b
  · exact tendsto_flaggedError_of_budget_div_sqrt_atTop p hp0 hp1 b

end

end Decoupling.Probability
