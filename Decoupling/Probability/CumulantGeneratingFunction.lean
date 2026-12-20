import Decoupling.LOCC.FlaggedOperational

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-- The moment generating function in terms of `v = p (1 - p)`. -/
def rateMGF (v : ℝ) (t : ℝ) : ℝ := 1 + v * (Real.exp t + Real.exp (-t) - 2)

/-- The cumulant generating function. -/
def ratePsi (v : ℝ) (t : ℝ) : ℝ := Real.log (rateMGF v t)

/-- The derivative of the cumulant generating function. -/
def ratePsiDeriv (v : ℝ) (t : ℝ) : ℝ :=
  v * (Real.exp t - Real.exp (-t)) / rateMGF v t

/-- The second derivative of the cumulant generating function. -/
def ratePsiSecond (v : ℝ) (t : ℝ) : ℝ :=
  (v * (1 - 2 * v) * (Real.exp t + Real.exp (-t)) + 4 * v ^ 2) / rateMGF v t ^ 2

private lemma two_le_exp_add_exp_neg (t : ℝ) : 2 ≤ Real.exp t + Real.exp (-t) := by
  have hprod : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have ht : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hnt : Real.exp (-t) = Real.exp (-(t / 2)) * Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [ht, hnt]
  nlinarith [sq_nonneg (Real.exp (t / 2) - Real.exp (-(t / 2)))]

/-- R1 -/
theorem rateMGF_pos {v : ℝ} (hv : 0 < v) (t : ℝ) : 0 < rateMGF v t := by
  have hnonneg : 0 ≤ v * (Real.exp t + Real.exp (-t) - 2) :=
    mul_nonneg hv.le (by linarith [two_le_exp_add_exp_neg t])
  unfold rateMGF
  linarith

/-- R2 -/
theorem rateMGF_zero (v : ℝ) : rateMGF v 0 = 1 := by
  norm_num [rateMGF]

/-- R3 -/
theorem ratePsi_nonneg {v : ℝ} (hv : 0 < v) (t : ℝ) : 0 ≤ ratePsi v t := by
  apply Real.log_nonneg
  have hnonneg : 0 ≤ v * (Real.exp t + Real.exp (-t) - 2) :=
    mul_nonneg hv.le (by linarith [two_le_exp_add_exp_neg t])
  unfold rateMGF
  linarith

/-- R4 -/
theorem ratePsiDeriv_zero (v : ℝ) : ratePsiDeriv v 0 = 0 := by
  norm_num [ratePsiDeriv]

/-- R5 -/
theorem ratePsiSecond_pos {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) (t : ℝ) :
    0 < ratePsiSecond v t := by
  have hv12 : 0 < 1 - 2 * v := by linarith
  unfold ratePsiSecond
  apply div_pos
  · have h₁ : 0 < v * (1 - 2 * v) * (Real.exp t + Real.exp (-t)) := by positivity
    have h₂ : 0 < 4 * v ^ 2 := by positivity
    exact add_pos h₁ h₂
  · exact pow_pos (rateMGF_pos hv0 t) 2

/-- R6: the tilted mean is the derivative of the cumulant generating function. -/
theorem hasDerivAt_ratePsi {v : ℝ} (hv : 0 < v) (t : ℝ) :
    HasDerivAt (ratePsi v) (ratePsiDeriv v t) t := by
  have hsum : HasDerivAt (fun x : ℝ => Real.exp x + Real.exp (-x) - 2)
      (Real.exp t - Real.exp (-t)) t := by
    convert ((Real.hasDerivAt_exp t).add (hasDerivAt_neg t).exp).sub_const 2 using 1
    ring
  have hM : HasDerivAt (rateMGF v)
      (v * (Real.exp t - Real.exp (-t))) t := by
    unfold rateMGF
    exact (hsum.const_mul v).const_add 1
  change HasDerivAt (fun x : ℝ => Real.log (rateMGF v x))
    (v * (Real.exp t - Real.exp (-t)) / rateMGF v t) t
  exact hM.log (rateMGF_pos hv t).ne'

/-- R7 -/
theorem hasDerivAt_ratePsiDeriv {v : ℝ} (hv : 0 < v) (t : ℝ) :
    HasDerivAt (ratePsiDeriv v) (ratePsiSecond v t) t := by
  have hdiff : HasDerivAt (fun x : ℝ => Real.exp x - Real.exp (-x))
      (Real.exp t + Real.exp (-t)) t := by
    convert (Real.hasDerivAt_exp t).sub (hasDerivAt_neg t).exp using 1
    ring
  have hsum : HasDerivAt (fun x : ℝ => Real.exp x + Real.exp (-x) - 2)
      (Real.exp t - Real.exp (-t)) t := by
    convert ((Real.hasDerivAt_exp t).add (hasDerivAt_neg t).exp).sub_const 2 using 1
    ring
  have hN : HasDerivAt (fun x : ℝ => v * (Real.exp x - Real.exp (-x)))
      (v * (Real.exp t + Real.exp (-t))) t := by
    exact hdiff.const_mul v
  have hM : HasDerivAt (rateMGF v)
      (v * (Real.exp t - Real.exp (-t))) t := by
    unfold rateMGF
    exact (hsum.const_mul v).const_add 1
  change HasDerivAt (fun x : ℝ => v * (Real.exp x - Real.exp (-x)) / rateMGF v x)
    (ratePsiSecond v t) t
  convert hN.div hM (rateMGF_pos hv t).ne' using 1
  unfold ratePsiSecond
  field_simp [(rateMGF_pos hv t).ne']
  unfold rateMGF
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  ring

/-- R8: the mean under the tilt increases strictly from `0` to `1`. -/
theorem strictMono_ratePsiDeriv {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) :
    StrictMono (ratePsiDeriv v) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_ratePsiDeriv hv0 x).deriv]
  exact ratePsiSecond_pos hv0 hv2 x

/-- R9 -/
theorem ratePsiDeriv_le_one {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) (t : ℝ) :
    ratePsiDeriv v t ≤ 1 := by
  rw [ratePsiDeriv, div_le_one (rateMGF_pos hv0 t)]
  have hprod : 0 ≤ v * Real.exp (-t) := mul_nonneg hv0.le (Real.exp_pos _).le
  unfold rateMGF
  nlinarith

private lemma rateMGF_mul_exp_neg (v t : ℝ) :
    rateMGF v t * Real.exp (-t) =
      Real.exp (-t) + v * (1 + Real.exp (-t) * Real.exp (-t) - 2 * Real.exp (-t)) := by
  have hprod : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add]
    simp
  unfold rateMGF
  linear_combination v * hprod

private lemma scaled_rateMGF_pos {v : ℝ} (hv : 0 < v) (t : ℝ) :
    0 < Real.exp (-t) +
      v * (1 + Real.exp (-t) * Real.exp (-t) - 2 * Real.exp (-t)) := by
  rw [← rateMGF_mul_exp_neg]
  exact mul_pos (rateMGF_pos hv t) (Real.exp_pos _)

private lemma tendsto_scaled_rateMGF (v : ℝ) :
    Tendsto (fun t : ℝ => Real.exp (-t) +
      v * (1 + Real.exp (-t) * Real.exp (-t) - 2 * Real.exp (-t))) atTop (𝓝 v) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero
  have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hinner : Tendsto
      (fun t : ℝ => 1 + Real.exp (-t) * Real.exp (-t) - 2 * Real.exp (-t)) atTop
      (𝓝 1) := by
    have hi := (hconst.add (h.mul h)).sub (h.const_mul 2)
    norm_num at hi
    exact hi
  have hsum := h.add (hinner.const_mul v)
  norm_num at hsum
  exact hsum

/-- R10 -/
theorem tendsto_ratePsiDeriv {v : ℝ} (hv : 0 < v) :
    Tendsto (ratePsiDeriv v) atTop (𝓝 1) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero
  have hF : Tendsto (fun t : ℝ => v * (1 - Real.exp (-t) * Real.exp (-t))) atTop
      (𝓝 v) := by
    have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hf := (hconst.sub (h.mul h)).const_mul v
    norm_num at hf
    exact hf
  have hlim0 := hF.div (tendsto_scaled_rateMGF v) hv.ne'
  rw [div_self hv.ne'] at hlim0
  have hlim : Tendsto
      (fun t : ℝ => v * (1 - Real.exp (-t) * Real.exp (-t)) /
        (Real.exp (-t) + v * (1 + Real.exp (-t) * Real.exp (-t) - 2 * Real.exp (-t))))
      atTop (𝓝 1) := by
    exact hlim0.congr' (Eventually.of_forall fun _ => rfl)
  have hfun : ratePsiDeriv v =
      (fun t : ℝ => v * (1 - Real.exp (-t) * Real.exp (-t)) /
        (Real.exp (-t) + v * (1 + Real.exp (-t) * Real.exp (-t) - 2 * Real.exp (-t)))) := by
    funext t
    have hM := (rateMGF_pos hv t).ne'
    have hG := (scaled_rateMGF_pos hv t).ne'
    unfold ratePsiDeriv
    apply (div_eq_div_iff hM hG).2
    rw [← rateMGF_mul_exp_neg]
    have hprod : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add]
      simp
    have hNF : v * (Real.exp t - Real.exp (-t)) * Real.exp (-t) =
        v * (1 - Real.exp (-t) * Real.exp (-t)) := by
      linear_combination v * hprod
    calc
      v * (Real.exp t - Real.exp (-t)) * (rateMGF v t * Real.exp (-t)) =
          rateMGF v t * (v * (Real.exp t - Real.exp (-t)) * Real.exp (-t)) := by ring
      _ = rateMGF v t * (v * (1 - Real.exp (-t) * Real.exp (-t))) := by rw [hNF]
      _ = v * (1 - Real.exp (-t) * Real.exp (-t)) * rateMGF v t := by ring
  rw [← hfun] at hlim
  exact hlim

/-- R11 -/
theorem tendsto_ratePsi_sub {v : ℝ} (hv : 0 < v) :
    Tendsto (fun t => ratePsi v t - t) atTop (𝓝 (Real.log v)) := by
  have hlog := (tendsto_scaled_rateMGF v).log hv.ne'
  have hfun : (fun t => ratePsi v t - t) =
      (fun t : ℝ => Real.log (Real.exp (-t) +
        v * (1 + Real.exp (-t) * Real.exp (-t) - 2 * Real.exp (-t)))) := by
    funext t
    rw [← rateMGF_mul_exp_neg]
    rw [Real.log_mul (rateMGF_pos hv t).ne' (Real.exp_pos _).ne']
    unfold ratePsi
    rw [Real.log_exp]
    ring
  rw [hfun]
  exact hlog

/-- R12 -/
theorem exists_ratePsiDeriv_eq {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) : ∃ t, 0 < t ∧ ratePsiDeriv v t = y := by
  obtain ⟨T, hyT, hT0⟩ :=
    (((tendsto_order.1 (tendsto_ratePsiDeriv hv0)).1 y hy1).and
      (eventually_gt_atTop (0 : ℝ))).exists
  have hdiff : Differentiable ℝ (ratePsiDeriv v) := fun x =>
    (hasDerivAt_ratePsiDeriv hv0 x).differentiableAt
  have hy_mem : y ∈ Set.Icc (ratePsiDeriv v 0) (ratePsiDeriv v T) := by
    rw [ratePsiDeriv_zero]
    exact ⟨hy0.le, hyT.le⟩
  obtain ⟨t, _, hty⟩ :=
    intermediate_value_Icc hT0.le hdiff.continuous.continuousOn hy_mem
  refine ⟨t, ?_, hty⟩
  apply (strictMono_ratePsiDeriv hv0 hv2).lt_iff_lt.mp
  rw [ratePsiDeriv_zero, hty]
  exact hy0

/-- R30 -/
theorem ratePsiSecond_zero (v : ℝ) : ratePsiSecond v 0 = 2 * v := by
  norm_num [ratePsiSecond, rateMGF]
  ring

/-- R31 -/
theorem continuous_ratePsiSecond {v : ℝ} (hv : 0 < v) : Continuous (ratePsiSecond v) := by
  unfold ratePsiSecond rateMGF
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro x
    exact pow_ne_zero 2 (rateMGF_pos hv x).ne'

end

end Decoupling.Probability
