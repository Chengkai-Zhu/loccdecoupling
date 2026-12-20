import Decoupling.Probability.IndependentCounts
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Portmanteau

open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval Topology

open Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-- The variance parameter of the limiting Gaussian law. -/
def signedVariance (p : unitInterval) : ℝ≥0 :=
  (2 * (p : ℝ) * (1 - p)).toNNReal

@[fun_prop]
lemma measurable_signedValue : Measurable signedValue := by
  unfold signedValue
  fun_prop

@[fun_prop]
lemma measurable_signedIncrement (p : unitInterval) (i : ℕ) :
    Measurable (signedIncrement p i) := by
  unfold signedIncrement
  fun_prop

@[fun_prop]
lemma measurable_signedCountSum (p : unitInterval) (n : ℕ) :
    Measurable (signedCountSum p n) := by
  unfold signedCountSum
  fun_prop

lemma hasLaw_signedIncrement (p : unitInterval) (i : ℕ) :
    HasLaw (signedIncrement p i) ((coordinateMeasure p).map signedValue)
      (countMeasure p) where
  aemeasurable := (measurable_signedIncrement p i).aemeasurable
  map_eq := by
    change (countMeasure p).map (signedValue ∘ fun ω : Bits => ω i) = _
    rw [← Measure.map_map measurable_signedValue (measurable_pi_apply i)]
    unfold countMeasure
    rw [Measure.infinitePi_map_eval]

theorem iIndepFun_signedIncrement (p : unitInterval) :
    iIndepFun (signedIncrement p) (countMeasure p) := by
  exact iIndepFun_infinitePi
    (P := fun _ : ℕ => coordinateMeasure p)
    (X := fun _ x => signedValue x) (fun _ => measurable_signedValue)

theorem identDistrib_signedIncrement (p : unitInterval) (i : ℕ) :
    IdentDistrib (signedIncrement p i) (signedIncrement p 0)
      (countMeasure p) (countMeasure p) where
  aemeasurable_fst := (hasLaw_signedIncrement p i).aemeasurable
  aemeasurable_snd := (hasLaw_signedIncrement p 0).aemeasurable
  map_eq := by rw [(hasLaw_signedIncrement p i).map_eq, (hasLaw_signedIncrement p 0).map_eq]

lemma memLp_signedIncrement (p : unitInterval) (i : ℕ) :
    MemLp (signedIncrement p i) 2 (countMeasure p) := by
  apply MemLp.of_bound (measurable_signedIncrement p i).aestronglyMeasurable 1
  filter_upwards with ω
  unfold signedIncrement signedValue
  split_ifs <;> norm_num

private def pairDifference (jk : ℕ × ℕ) : ℝ :=
  (jk.2 : ℝ) - (jk.1 : ℝ)

private lemma signedIncrement_zero_eq_pairDifference (p : unitInterval) (ω : Bits) :
    signedIncrement p 0 ω = pairDifference
      (leftCount p 1 ω, rightCount p 1 ω) := by
  rw [pairDifference, ← signedCountSum_eq_sub]
  simp [signedCountSum]

private lemma hasLaw_signedIncrement_zero (p : unitInterval) :
    HasLaw (signedIncrement p 0)
      ((Bin(1, p).prod Bin(1, p)).map pairDifference) (countMeasure p) := by
  have h := (hasLaw_map (X := pairDifference)
    (P := Bin(1, p).prod Bin(1, p)) (by fun_prop)).fun_comp (hasLaw_countPair p 1)
  exact h.congr (ae_of_all _ fun ω => signedIncrement_zero_eq_pairDifference p ω)

private lemma integrable_pairDifference (p : unitInterval) :
    Integrable pairDifference (Bin(1, p).prod Bin(1, p)) := by
  have hj : Integrable (fun jk : ℕ × ℕ => (jk.1 : ℝ))
      (Bin(1, p).prod Bin(1, p)) :=
    (integrable_binomial (fun j : ℕ => (j : ℝ))).comp_fst _
  have hk : Integrable (fun jk : ℕ × ℕ => (jk.2 : ℝ))
      (Bin(1, p).prod Bin(1, p)) :=
    (integrable_binomial (fun k : ℕ => (k : ℝ))).comp_snd _
  exact hk.sub hj

private lemma integrable_pairDifference_sq (p : unitInterval) :
    Integrable (fun jk => pairDifference jk ^ 2) (Bin(1, p).prod Bin(1, p)) := by
  have hj : Integrable (fun j : ℕ => (j : ℝ)) Bin(1, p) := integrable_binomial _
  have hk : Integrable (fun k : ℕ => (k : ℝ)) Bin(1, p) := integrable_binomial _
  have hj2 : Integrable (fun jk : ℕ × ℕ => (jk.1 : ℝ) ^ 2)
      (Bin(1, p).prod Bin(1, p)) :=
    (integrable_binomial (fun j : ℕ => (j : ℝ) ^ 2)).comp_fst _
  have hk2 : Integrable (fun jk : ℕ × ℕ => (jk.2 : ℝ) ^ 2)
      (Bin(1, p).prod Bin(1, p)) :=
    (integrable_binomial (fun k : ℕ => (k : ℝ) ^ 2)).comp_snd _
  have hjk : Integrable (fun jk : ℕ × ℕ => (jk.1 : ℝ) * (jk.2 : ℝ))
      (Bin(1, p).prod Bin(1, p)) := hj.mul_prod hk
  have h := (hk2.add hj2).sub (hjk.const_mul 2)
  apply h.congr
  filter_upwards with jk
  change (jk.2 : ℝ) ^ 2 + (jk.1 : ℝ) ^ 2 - 2 * ((jk.1 : ℝ) * (jk.2 : ℝ)) = _
  unfold pairDifference
  ring

private lemma integral_pairDifference (p : unitInterval) :
    ∫ jk, pairDifference jk ∂(Bin(1, p).prod Bin(1, p)) = 0 := by
  rw [integral_prod _ (integrable_pairDifference p)]
  simp_rw [binomial_one_eq_bernoulliMeasure, integral_bernoulliMeasure]
  unfold pairDifference
  ring

private lemma integral_pairDifference_sq (p : unitInterval) :
    ∫ jk, pairDifference jk ^ 2 ∂(Bin(1, p).prod Bin(1, p)) =
      2 * (p : ℝ) * (1 - p) := by
  rw [integral_prod _ (integrable_pairDifference_sq p)]
  simp_rw [binomial_one_eq_bernoulliMeasure, integral_bernoulliMeasure]
  unfold pairDifference
  ring

/-- Every signed increment has mean zero. -/
theorem integral_signedIncrement (p : unitInterval) (i : ℕ) :
    ∫ ω, signedIncrement p i ω ∂countMeasure p = 0 := by
  calc
    _ = ∫ ω, signedIncrement p 0 ω ∂countMeasure p :=
      (identDistrib_signedIncrement p i).integral_eq
    _ = ∫ jk, pairDifference jk ∂(Bin(1, p).prod Bin(1, p)) := by
      have h := (hasLaw_signedIncrement_zero p).integral_comp
        (f := fun x : ℝ => x) (by fun_prop)
      rw [integral_map (by fun_prop) (by fun_prop)] at h
      simpa only [Function.comp_apply] using h
    _ = 0 := integral_pairDifference p

/-- Every signed increment has variance `2*p*(1-p)`. -/
theorem variance_signedIncrement (p : unitInterval) (i : ℕ) :
    Var[signedIncrement p i; countMeasure p] = 2 * (p : ℝ) * (1 - p) := by
  rw [variance_of_integral_eq_zero (measurable_signedIncrement p i).aemeasurable
    (integral_signedIncrement p i)]
  calc
    _ = ∫ ω, signedIncrement p 0 ω ^ 2 ∂countMeasure p :=
      ((identDistrib_signedIncrement p i).comp
        (u := fun x : ℝ => x ^ 2) (by fun_prop)).integral_eq
    _ = ∫ jk, pairDifference jk ^ 2 ∂(Bin(1, p).prod Bin(1, p)) := by
      have h := (hasLaw_signedIncrement_zero p).integral_comp
        (f := fun x : ℝ => x ^ 2) (by fun_prop)
      rw [integral_map (by fun_prop) (by fun_prop)] at h
      simpa only [Function.comp_apply] using h
    _ = _ := integral_pairDifference_sq p

/-- The normalized signed count converges in distribution to its Gaussian limit. -/
theorem tendstoInDistribution_signedCountSum (p : unitInterval) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * signedCountSum p n ω) atTop id
      (fun _ => countMeasure p) (gaussianReal 0 (signedVariance p)) := by
  have hvar : signedVariance p =
      Var[signedIncrement p 0; countMeasure p].toNNReal := by
    rw [variance_signedIncrement]
    rfl
  rw [hvar]
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := signedIncrement p) (Y := id) (P := countMeasure p)
    (P' := gaussianReal 0 Var[signedIncrement p 0; countMeasure p].toNNReal)
    HasLaw.id (memLp_signedIncrement p 0) (iIndepFun_signedIncrement p)
    (fun i => identDistrib_signedIncrement p i)
  simpa [signedCountSum, integral_signedIncrement] using h

theorem signedVariance_ne_zero (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) : signedVariance p ≠ 0 := by
  rw [signedVariance, ne_eq, Real.toNNReal_eq_zero]
  nlinarith

private lemma continuous_gaussianUpperTail (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Continuous (fun x => (gaussianReal 0 (signedVariance p)).real (Ioi x)) := by
  let _ : NullSingletonClass (gaussianReal 0 (signedVariance p)) :=
    nullSingletonClass_gaussianReal (signedVariance_ne_zero p hp0 hp1)
  let μ : Measure ℝ := gaussianReal 0 (signedVariance p)
  have hcdf : Continuous (cdf μ) := by
    rw [continuous_iff_continuousAt]
    intro x
    apply (cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
    have hz : ENNReal.ofReal (cdf μ x - Function.leftLim (cdf μ) x) = 0 := by
      rw [← (cdf μ).measure_singleton, measure_cdf, measure_singleton]
    have hle : cdf μ x - Function.leftLim (cdf μ) x ≤ 0 := by
      simpa only [ENNReal.ofReal_eq_zero] using hz
    have hge : 0 ≤ cdf μ x - Function.leftLim (cdf μ) x :=
      sub_nonneg.mpr ((cdf μ).mono.leftLim_le le_rfl)
    have hleft : Function.leftLim (cdf μ) x = cdf μ x := by linarith
    exact hleft.trans ((cdf μ).rightLim_eq x).symm
  have htail : (fun x => μ.real (Ioi x)) = fun x => 1 - cdf μ x := by
    funext x
    calc
      μ.real (Ioi x) = μ.real (Iic x)ᶜ := by rw [compl_Iic]
      _ = μ.real univ - μ.real (Iic x) := measureReal_compl measurableSet_Iic
      _ = 1 - cdf μ x := by simp [cdf_eq_real]
  change Continuous (fun x => μ.real (Ioi x))
  rw [htail]
  fun_prop

private lemma tendsto_normalized_tail_gt (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (c : ℝ) :
    Tendsto
      (fun n : ℕ => (countMeasure p).real
        {ω | c < (√(n : ℝ))⁻¹ * signedCountSum p n ω}) atTop
      (𝓝 ((gaussianReal 0 (signedVariance p)).real (Ioi c))) := by
  let _ : NullSingletonClass (gaussianReal 0 (signedVariance p)) :=
    nullSingletonClass_gaussianReal (signedVariance_ne_zero p hp0 hp1)
  have ht := (tendstoInDistribution_signedCountSum p).tendsto
  have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    ht (E := Ioi c) (by simp)
  simp only [Measure.map_id] at hp
  have hr := (ENNReal.tendsto_toReal
    (measure_ne_top (gaussianReal 0 (signedVariance p)) (Ioi c))).comp hp
  have hm (n : ℕ) : Measurable
      (fun ω : Bits => (√(n : ℝ))⁻¹ * signedCountSum p n ω) := by
    fun_prop
  have hmap (n : ℕ) :
      (countMeasure p).map (fun ω : Bits => (√(n : ℝ))⁻¹ * signedCountSum p n ω)
          (Ioi c) =
        (countMeasure p) {ω | c < (√(n : ℝ))⁻¹ * signedCountSum p n ω} :=
    Measure.map_apply (hm n) measurableSet_Ioi
  apply hr.congr'
  filter_upwards with n
  simp only [measureReal_def]
  change (((countMeasure p).map
    (fun ω : Bits => (√(n : ℝ))⁻¹ * signedCountSum p n ω)) (Ioi c)).toReal = _
  rw [hmap]

private lemma tendsto_normalized_tail_moving (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (a : ℕ → ℝ) (u : ℝ)
    (ha : Tendsto a atTop (𝓝 u)) :
    Tendsto
      (fun n : ℕ => (countMeasure p).real
        {ω | a n ≤ (√(n : ℝ))⁻¹ * signedCountSum p n ω}) atTop
      (𝓝 ((gaussianReal 0 (signedVariance p)).real (Ioi u))) := by
  let L : ℝ → ℝ := fun x => (gaussianReal 0 (signedVariance p)).real (Ioi x)
  let Z : ℕ → Bits → ℝ := fun n ω => (√(n : ℝ))⁻¹ * signedCountSum p n ω
  let F : ℝ → ℕ → ℝ := fun c n => (countMeasure p).real {ω | c < Z n ω}
  have hcont : ContinuousAt L u := (continuous_gaussianUpperTail p hp0 hp1).continuousAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by positivity)
  let d := δ / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hplusDist : dist (u + d) u < δ := by
    rw [Real.dist_eq]
    simp only [add_sub_cancel_left, abs_of_pos hd]
    dsimp [d]
    linarith
  have hminusDist : dist (u - d) u < δ := by
    rw [Real.dist_eq]
    simp only [sub_sub_cancel_left, abs_neg, abs_of_pos hd]
    dsimp [d]
    linarith
  have hplus := hbound hplusDist
  have hminus := hbound hminusDist
  rw [Real.dist_eq, abs_lt] at hplus hminus
  have hplusLower : L u - ε < L (u + d) := by linarith
  have hminusUpper : L (u - d) < L u + ε := by linarith
  have hlo : Tendsto (F (u + d)) atTop (𝓝 (L (u + d))) :=
    tendsto_normalized_tail_gt p hp0 hp1 (u + d)
  have hhi : Tendsto (F (u - d)) atTop (𝓝 (L (u - d))) :=
    tendsto_normalized_tail_gt p hp0 hp1 (u - d)
  filter_upwards [ha.eventually_lt_const (lt_add_of_pos_right u hd),
    ha.eventually_const_lt (sub_lt_self u hd),
    hlo.eventually_const_lt hplusLower,
    hhi.eventually_lt_const hminusUpper] with n hnaUpper hnaLower hnLower hnUpper
  have hlow : F (u + d) n ≤ (countMeasure p).real {ω | a n ≤ Z n ω} := by
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    exact le_of_lt (hnaUpper.trans hω)
  have hupp : (countMeasure p).real {ω | a n ≤ Z n ω} ≤ F (u - d) n := by
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    exact hnaLower.trans_le hω
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Moving integer thresholds with a negligible additive offset have the Gaussian tail limit. -/
theorem tendsto_independentTailGE_of_tendsto_budget (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (b s : ℕ → ℕ) (u : ℝ)
    (hb : Tendsto (fun n => (b n : ℝ) / √(n : ℝ)) atTop (𝓝 u))
    (hs : Tendsto (fun n => (s n : ℝ) / √(n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => Flagged.independentTailGE n (p : ℝ) (b n + s n)) atTop
      (𝓝 ((gaussianReal 0 (signedVariance p)).real (Ioi u))) := by
  have ha : Tendsto (fun n => ((b n + s n : ℕ) : ℝ) / √(n : ℝ)) atTop (𝓝 u) := by
    simpa [Nat.cast_add, add_div] using hb.add hs
  have h := tendsto_normalized_tail_moving p hp0 hp1
    (fun n => ((b n + s n : ℕ) : ℝ) / √(n : ℝ)) u ha
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [independentTailGE_eq_measure_signedCountSum]
  congr 1
  ext ω
  have hroot : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  change (((b n + s n : ℕ) : ℝ) / √(n : ℝ) ≤
    (√(n : ℝ))⁻¹ * signedCountSum p n ω) ↔
      ((b n + s n : ℕ) : ℝ) ≤ signedCountSum p n ω
  rw [inv_mul_eq_div, div_le_div_iff_of_pos_right hroot]

/-- The fourth-root offset is negligible compared with `√n`. -/
theorem tendsto_nat_sqrt_sqrt_div_sqrt :
    Tendsto (fun n => (Nat.sqrt (Nat.sqrt n) : ℝ) / √(n : ℝ)) atTop (𝓝 0) := by
  have hroot : Tendsto (fun n : ℕ => √(√(n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hinv : Tendsto (fun n : ℕ => (√(√(n : ℝ)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hroot
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : ℕ => (0 : ℝ))
    (h := fun n : ℕ => (√(√(n : ℝ)))⁻¹) tendsto_const_nhds hinv
  · intro n
    positivity
  · intro n
    have hbound : (Nat.sqrt (Nat.sqrt n) : ℝ) ≤ √(√(n : ℝ)) := by
      calc
        (Nat.sqrt (Nat.sqrt n) : ℝ) ≤ √(Nat.sqrt n : ℝ) := Real.nat_sqrt_le_real_sqrt
        _ ≤ √(√(n : ℝ)) := Real.sqrt_le_sqrt Real.nat_sqrt_le_real_sqrt
    calc
      (Nat.sqrt (Nat.sqrt n) : ℝ) / √(n : ℝ) ≤ √(√(n : ℝ)) / √(n : ℝ) :=
        div_le_div_of_nonneg_right hbound (Real.sqrt_nonneg _)
      _ = (√(√(n : ℝ)))⁻¹ := by
        by_cases hn : n = 0
        · simp [hn]
        · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
          have hr : 0 < √(√(n : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hnpos)
          conv_lhs =>
            rhs
            rw [show √(n : ℝ) = √(√(n : ℝ)) * √(√(n : ℝ)) from
              (Real.mul_self_sqrt (Real.sqrt_nonneg (n : ℝ))).symm]
          field_simp

end

end Decoupling.Probability
