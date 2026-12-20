import Decoupling.Probability.CumulantGeneratingFunction
import Decoupling.Probability.BinaryEntropy

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-! ## The Legendre rate function -/

/-- The natural-log Legendre transform of the cumulant generating function,
with the maximizing tilt restricted to `t ≥ 0`. -/
def rateFunction (v : ℝ) (β : ℝ) : ℝ :=
  sSup ((Set.Ici 0).image (fun t => t * β - ratePsi v t))

private lemma rateMGF_zero_aux (v : ℝ) : rateMGF v 0 = 1 := by
  norm_num [rateMGF]

private lemma ratePsi_zero_aux (v : ℝ) : ratePsi v 0 = 0 := by
  simp [ratePsi, rateMGF_zero_aux]

private lemma ratePsiDeriv_zero_aux (v : ℝ) : ratePsiDeriv v 0 = 0 := by
  norm_num [ratePsiDeriv]

/-- The derivative of the explicit moment generating function. -/
private lemma hasDerivAt_rateMGF_aux (v : ℝ) (t : ℝ) :
    HasDerivAt (rateMGF v) (v * (Real.exp t - Real.exp (-t))) t := by
  have he₂ : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
    convert (hasDerivAt_neg' t).exp using 1
    all_goals ring
  have h : HasDerivAt (fun x : ℝ => Real.exp x + Real.exp (-x) - 2)
      (Real.exp t - Real.exp (-t)) t := by
    convert ((Real.hasDerivAt_exp t).add he₂).sub_const 2 using 1
  simpa only [rateMGF] using! (h.const_mul v).const_add 1

/-- The derivative of `ratePsi` wherever the moment generating function is nonzero. -/
private lemma hasDerivAt_ratePsi_of_ne_aux (v : ℝ) {t : ℝ} (ht : rateMGF v t ≠ 0) :
    HasDerivAt (ratePsi v) (ratePsiDeriv v t) t := by
  change HasDerivAt (fun y => Real.log (rateMGF v y)) (ratePsiDeriv v t) t
  exact (hasDerivAt_rateMGF_aux v t).log ht

/-- The second derivative at zero, for every real parameter. -/
private lemma hasDerivAt_ratePsiDeriv_zero_aux (v : ℝ) :
    HasDerivAt (ratePsiDeriv v) (2 * v) 0 := by
  have hn : HasDerivAt (fun t : ℝ => v * (Real.exp t - Real.exp (-t))) (2 * v) 0 := by
    have h := (Real.hasDerivAt_exp (0 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).neg.exp)
    convert h.const_mul v using 1
    all_goals norm_num
    all_goals ring
  have hd : HasDerivAt (rateMGF v) 0 0 := by
    convert hasDerivAt_rateMGF_aux v 0 using 1
    all_goals norm_num
  have h := hn.fun_div hd (by simp [rateMGF_zero_aux])
  change HasDerivAt (fun y : ℝ => v * (Real.exp y - Real.exp (-y)) / rateMGF v y) (2 * v) 0
  convert h using 1
  all_goals norm_num [rateMGF_zero_aux]

/-- The first-order little-o expansion of the derivative at zero. -/
private lemma ratePsiDeriv_isLittleO_aux (v : ℝ) :
    (fun t => ratePsiDeriv v t - 2 * v * t) =o[𝓝 0] fun t => t := by
  have h := (hasDerivAt_ratePsiDeriv_zero_aux v).isLittleO
  simpa only [ratePsiDeriv_zero_aux, sub_zero, smul_eq_mul, zero_mul, zero_sub, neg_zero,
    add_zero, mul_comm] using h

/-- R13: the expansion of the cumulant generating function at zero. -/
theorem tendsto_ratePsi_div {v : ℝ} :
    Tendsto (fun t => (ratePsi v t - v * t ^ 2) / t ^ 2) (𝓝 0) (𝓝 0) := by
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), rateMGF v t ≠ 0 :=
    (hasDerivAt_rateMGF_aux v 0).continuousAt.eventually_ne (by simp [rateMGF_zero_aux])
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hne
  let s : Set ℝ := Metric.ball 0 ε
  have hs : s ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ hε
  have hderiv : ∀ x ∈ s, HasDerivWithinAt
      (fun t => ratePsi v t - v * t ^ 2) (ratePsiDeriv v x - 2 * v * x) s x := by
    intro x hx
    have hp : HasDerivAt (fun t : ℝ => v * t ^ 2) (2 * v * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul v using 1
      norm_num
      ring
    exact ((hasDerivAt_ratePsi_of_ne_aux v (hball hx)).sub hp).hasDerivWithinAt
  have hsmall : (fun t => ratePsiDeriv v t - 2 * v * t) =o[𝓝[s] 0]
      fun t => (t - 0) ^ 1 := by
    simpa using (ratePsiDeriv_isLittleO_aux v).mono nhdsWithin_le_nhds
  have h := (convex_ball (0 : ℝ) ε).isLittleO_pow_succ_real (Metric.mem_ball_self hε) hderiv hsmall
  rw [nhdsWithin_eq_nhds.mpr hs] at h
  have h' : (fun t => ratePsi v t - v * t ^ 2) =o[𝓝 0] fun t => t ^ 2 := by
    simpa [ratePsi_zero_aux] using h
  exact h'.tendsto_div_nhds_zero

/-- R14: the expansion of its derivative at zero. -/
theorem tendsto_ratePsiDeriv_div {v : ℝ} :
    Tendsto (fun t => (ratePsiDeriv v t - 2 * v * t) / t) (𝓝 0) (𝓝 0) := by
  exact (ratePsiDeriv_isLittleO_aux v).tendsto_div_nhds_zero

/-- The objective is strictly maximized at a tilt with the matching derivative. -/
private lemma rateObjective_lt_aux {v β : ℝ}
    (hderiv : ∀ t, HasDerivAt (ratePsi v) (ratePsiDeriv v t) t)
    (hstrict : StrictMono (ratePsiDeriv v)) {t : ℝ}
    (h : ratePsiDeriv v t = β) {s : ℝ} (hst : s ≠ t) :
    s * β - ratePsi v s < t * β - ratePsi v t := by
  rcases lt_or_gt_of_ne hst with hst | hst
  · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (ratePsi v) (ratePsiDeriv v) hst
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (fun x _ => hderiv x)
    have hslope : (ratePsi v t - ratePsi v s) / (t - s) < β := by
      rw [← hceq, ← h]
      exact hstrict hc.2
    have hd := (div_lt_iff₀ (sub_pos.mpr hst)).mp hslope
    linarith
  · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (ratePsi v) (ratePsiDeriv v) hst
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (fun x _ => hderiv x)
    have hslope : β < (ratePsi v s - ratePsi v t) / (s - t) := by
      rw [← hceq, ← h]
      exact hstrict hc.1
    have hd := (lt_div_iff₀ (sub_pos.mpr hst)).mp hslope
    linarith

/-- R15: the rate function at the tilt that matches the slope. -/
theorem rateFunction_eq_of_ratePsiDeriv_eq {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {t : ℝ} (ht : 0 < t)
    (h : ratePsiDeriv v t = β)  (hpos : ∀ t, 0 < rateMGF v t) (hderiv : ∀ t, HasDerivAt (ratePsi v) (ratePsiDeriv v t) t)
    (hstrict : StrictMono (ratePsiDeriv v)): rateFunction v β = t * β - ratePsi v t := by
  have _ := hv0
  have _ := hv2
  have _ := hβ0
  have _ := hβ1
  have _ := hpos t
  unfold rateFunction
  apply IsGreatest.csSup_eq
  refine ⟨⟨t, ht.le, rfl⟩, ?_⟩
  rintro y ⟨s, _, rfl⟩
  by_cases hst : s = t
  · subst s
    exact le_rfl
  · exact (rateObjective_lt_aux hderiv hstrict h hst).le

/-- The elementary lower bound `exp t + exp (-t) ≥ 2`. -/
private lemma two_le_exp_add_exp_neg_aux (t : ℝ) : 2 ≤ Real.exp t + Real.exp (-t) := by
  have hp : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hn : Real.exp (-t / 2) ^ 2 = Real.exp (-t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hprod : Real.exp (t / 2) * Real.exp (-t / 2) = 1 := by
    rw [← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero]
  nlinarith [sq_nonneg (Real.exp (t / 2) - Real.exp (-t / 2))]

private lemma one_le_rateMGF_aux {v : ℝ} (hv : 0 ≤ v) (t : ℝ) : 1 ≤ rateMGF v t := by
  have h := mul_nonneg hv (sub_nonneg.mpr (two_le_exp_add_exp_neg_aux t))
  dsimp [rateMGF]
  linarith

private lemma ratePsi_nonneg_aux {v : ℝ} (hv : 0 ≤ v) (t : ℝ) : 0 ≤ ratePsi v t :=
  Real.log_nonneg (one_le_rateMGF_aux hv t)

/-- R16 -/
theorem rateFunction_zero {v : ℝ} (hv : 0 ≤ v) : rateFunction v 0 = 0 := by
  unfold rateFunction
  apply IsGreatest.csSup_eq
  refine ⟨⟨0, (by simp : (0 : ℝ) ∈ Set.Ici 0), by simp [ratePsi_zero_aux]⟩, ?_⟩
  rintro y ⟨t, _, rfl⟩
  simp only [mul_zero, zero_sub, neg_nonpos]
  exact ratePsi_nonneg_aux hv t

/-- R17 -/
theorem rateFunction_pos {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)  (hpos : ∀ t, 0 < rateMGF v t) (hderiv : ∀ t, HasDerivAt (ratePsi v) (ratePsiDeriv v t) t)
    (hstrict : StrictMono (ratePsiDeriv v))
    (hivt : ∀ {y : ℝ}, 0 < y → y < 1 → ∃ t, 0 < t ∧ ratePsiDeriv v t = y): 0 < rateFunction v β := by
  obtain ⟨t, ht, h⟩ := hivt hβ0 hβ1
  rw [rateFunction_eq_of_ratePsiDeriv_eq hv0 hv2 hβ0 hβ1 ht h hpos hderiv hstrict]
  have hlt := rateObjective_lt_aux hderiv hstrict h (s := 0) (ne_of_lt ht)
  simpa [ratePsi_zero_aux] using hlt

/-- A linear lower bound for the cumulant generating function. -/
private lemma rateMGF_ge_exp_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) (t : ℝ) :
    v * Real.exp t ≤ rateMGF v t := by
  have h := mul_nonneg hv0.le (Real.exp_nonneg (-t))
  dsimp [rateMGF]
  nlinarith

private lemma log_v_add_t_le_ratePsi_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) (t : ℝ) :
    Real.log v + t ≤ ratePsi v t := by
  have h := Real.log_le_log (mul_pos hv0 (Real.exp_pos t)) (rateMGF_ge_exp_aux hv0 hv2 t)
  rw [Real.log_mul hv0.ne' (Real.exp_ne_zero t), Real.log_exp] at h
  exact h

private lemma rateObjective_le_neg_log_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {β : ℝ} (hβ : β ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    t * β - ratePsi v t ≤ -Real.log v := by
  have hlog := log_v_add_t_le_ratePsi_aux hv0 hv2 t
  have hmul : t * β ≤ t := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hβ ht
  linarith

private lemma bddAbove_rateObjective_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {β : ℝ} (hβ : β ≤ 1) :
    BddAbove ((Set.Ici 0).image (fun t => t * β - ratePsi v t)) := by
  refine ⟨-Real.log v, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  exact rateObjective_le_neg_log_aux hv0 hv2 hβ ht

private lemma rateObjective_le_rateFunction_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {β : ℝ} (hβ : β ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    t * β - ratePsi v t ≤ rateFunction v β :=
  le_csSup (bddAbove_rateObjective_aux hv0 hv2 hβ) ⟨t, ht, rfl⟩

/-- R18 -/
theorem rateFunction_one {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    (hlimlog : Tendsto (fun t => ratePsi v t - t) atTop (𝓝 (Real.log v))): rateFunction v 1 = -Real.log v := by
  apply le_antisymm
  · change sSup ((Set.Ici 0).image (fun t => t * (1 : ℝ) - ratePsi v t)) ≤ -Real.log v
    apply csSup_le (Set.nonempty_Ici.image _)
    rintro y ⟨t, ht, rfl⟩
    simpa only [mul_one] using rateObjective_le_neg_log_aux hv0 hv2 (le_refl 1) ht
  · have hlim : Tendsto (fun t => t * 1 - ratePsi v t) atTop (𝓝 (-Real.log v)) := by
      simpa only [mul_one, neg_sub] using hlimlog.neg
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact rateObjective_le_rateFunction_aux hv0 hv2 (le_refl 1) ht

/-- R19 -/
theorem rateFunction_antitone {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {β γ : ℝ} (hβ0 : 0 ≤ β) (h : β ≤ γ) (hγ : γ ≤ 1) :
    rateFunction v β ≤ rateFunction v γ := by
  have _ := hβ0
  change sSup ((Set.Ici 0).image (fun t => t * β - ratePsi v t)) ≤ rateFunction v γ
  apply csSup_le (Set.nonempty_Ici.image _)
  rintro y ⟨t, ht, rfl⟩
  have hmul : t * β ≤ t * γ := mul_le_mul_of_nonneg_left h ht
  exact (sub_le_sub_right hmul _).trans (rateObjective_le_rateFunction_aux hv0 hv2 hγ ht)

private lemma rateFunction_nonneg_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {β : ℝ} (hβ : β ≤ 1) : 0 ≤ rateFunction v β := by
  have h := rateObjective_le_rateFunction_aux hv0 hv2 hβ (t := 0) le_rfl
  simpa [ratePsi_zero_aux] using h

/-- The Legendre supremum is convex on its corrected domain. -/
private lemma convexOn_rateFunction_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) :
    ConvexOn ℝ (Set.Icc 0 1) (rateFunction v) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro β hβ γ hγ a b ha hb hab
  change sSup ((Set.Ici 0).image
    (fun t => t * (a * β + b * γ) - ratePsi v t)) ≤ a * rateFunction v β + b * rateFunction v γ
  apply csSup_le (Set.nonempty_Ici.image _)
  rintro y ⟨t, ht, rfl⟩
  have hβt := rateObjective_le_rateFunction_aux hv0 hv2 hβ.2 ht
  have hγt := rateObjective_le_rateFunction_aux hv0 hv2 hγ.2 ht
  calc
    t * (a * β + b * γ) - ratePsi v t =
        a * (t * β - ratePsi v t) + b * (t * γ - ratePsi v t) := by
      have hab' : a = 1 - b := by linarith
      rw [hab']
      ring
    _ ≤ a * rateFunction v β + b * rateFunction v γ :=
      add_le_add (mul_le_mul_of_nonneg_left hβt ha) (mul_le_mul_of_nonneg_left hγt hb)

/-- Right continuity at zero follows from convexity and the two endpoint values. -/
private lemma continuousWithinAt_rateFunction_zero_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    (hlimlog : Tendsto (fun t => ratePsi v t - t) atTop (𝓝 (Real.log v))) :
    ContinuousWithinAt (rateFunction v) (Set.Ici 0) 0 := by
  have hconv := convexOn_rateFunction_aux hv0 hv2
  have h0 : rateFunction v 0 = 0 := rateFunction_zero hv0.le
  have h1 : rateFunction v 1 = -Real.log v := rateFunction_one hv0 hv2 hlimlog
  have hupper : ∀ β ∈ Set.Icc (0 : ℝ) 1, rateFunction v β ≤ β * rateFunction v 1 := by
    intro β hβ
    have h := hconv.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
      (show (1 : ℝ) ∈ Set.Icc 0 1 by simp) (sub_nonneg.mpr hβ.2) hβ.1 (by ring)
    simpa [h0] using h
  have hmem : ∀ᶠ β in 𝓝[Set.Ici 0] (0 : ℝ), β ∈ Set.Icc 0 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with β hβ0 hβ1
    exact ⟨hβ0, hβ1.le⟩
  have htend : Tendsto (fun β : ℝ => β * rateFunction v 1) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun β : ℝ => β * rateFunction v 1) 0 :=
      continuousAt_id.mul continuousAt_const
    simpa only [ContinuousWithinAt, zero_mul] using hcont.continuousWithinAt (s := Set.Ici 0)
  change Tendsto (rateFunction v) (𝓝[Set.Ici 0] 0) (𝓝 (rateFunction v 0))
  rw [h0]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℝ => 0) tendsto_const_nhds htend
  · filter_upwards [hmem] with β hβ
    exact rateFunction_nonneg_aux hv0 hv2 hβ.2
  · filter_upwards [hmem] with β hβ
    exact hupper β hβ

/-- Left continuity at one uses the limiting objective and monotonicity. -/
private lemma continuousWithinAt_rateFunction_one_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    (hlimlog : Tendsto (fun t => ratePsi v t - t) atTop (𝓝 (Real.log v))) :
    ContinuousWithinAt (rateFunction v) (Set.Iic 1) 1 := by
  have hmem : ∀ᶠ β in 𝓝[Set.Iic 1] (1 : ℝ), β ∈ Set.Icc 0 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds zero_lt_one)] with β hβ1 hβ0
    exact ⟨hβ0, hβ1⟩
  have hlim : Tendsto (fun t => t * 1 - ratePsi v t) atTop (𝓝 (rateFunction v 1)) := by
    rw [rateFunction_one hv0 hv2 hlimlog]
    simpa only [mul_one, neg_sub] using hlimlog.neg
  change Tendsto (rateFunction v) (𝓝[Set.Iic 1] 1) (𝓝 (rateFunction v 1))
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨t, hbt, ht⟩ := (((tendsto_order.1 hlim).1 b hb).and
      (eventually_ge_atTop (1 : ℝ))).exists
    have htpos : 0 < t := zero_lt_one.trans_le ht
    let d := t * 1 - ratePsi v t - b
    have hd : 0 < d := sub_pos.mpr hbt
    let m := min (1 / 2 : ℝ) (d / (2 * t))
    have hm0 : 0 < m := by
      dsimp [m]
      exact lt_min (by norm_num) (div_pos hd (mul_pos (by norm_num) htpos))
    have hm1 : m ≤ 1 / 2 := min_le_left _ _
    have hmd : m ≤ d / (2 * t) := min_le_right _ _
    let c := 1 - m
    have hc0 : 0 ≤ c := by dsimp [c]; linarith
    have hc1 : c < 1 := by dsimp [c]; linarith
    have hcancel : t * (d / (2 * t)) = d / 2 := by
      field_simp [htpos.ne']
    have htd : t * m ≤ d / 2 := (mul_le_mul_of_nonneg_left hmd htpos.le).trans_eq hcancel
    have hbc : b < t * c - ratePsi v t := by
      have hid : t * c = t * 1 - t * m := by dsimp [c]; ring
      rw [hid]
      dsimp [d] at htd
      linarith
    have hIc : b < rateFunction v c :=
      hbc.trans_le (rateObjective_le_rateFunction_aux hv0 hv2 hc1.le (zero_le_one.trans ht))
    filter_upwards [hmem, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hc1)] with β hβ hβc
    exact hIc.trans_le (rateFunction_antitone hv0 hv2 hc0 hβc hβ.2)
  · intro b hb
    filter_upwards [hmem] with β hβ
    exact (rateFunction_antitone hv0 hv2 hβ.1 hβ.2 le_rfl).trans_lt hb

/-- R20: the rate function is continuous. -/
theorem continuous_rateFunction {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)  (hpos : ∀ t, 0 < rateMGF v t) (hnn : ∀ t, 0 ≤ ratePsi v t)
    (hderiv : ∀ t, HasDerivAt (ratePsi v) (ratePsiDeriv v t) t)
    (hstrict : StrictMono (ratePsiDeriv v)) (hlim : Tendsto (ratePsiDeriv v) atTop (𝓝 1))
    (hlimlog : Tendsto (fun t => ratePsi v t - t) atTop (𝓝 (Real.log v))):
    ContinuousOn (rateFunction v) (Set.Icc 0 1) := by
  have _ := hpos 0
  have _ := hnn 0
  have _ := hderiv 0
  have _ := hstrict
  have _ := hlim
  exact (convexOn_rateFunction_aux hv0 hv2).continuousOn_Icc zero_lt_one
    (continuousWithinAt_rateFunction_zero_aux hv0 hv2 hlimlog)
    (continuousWithinAt_rateFunction_one_aux hv0 hv2 hlimlog)

private lemma rateMGF_pos_aux {v : ℝ} (hv : 0 < v) (t : ℝ) : 0 < rateMGF v t :=
  zero_lt_one.trans_le (one_le_rateMGF_aux hv.le t)

private lemma hasDerivAt_ratePsi_aux {v : ℝ} (hv : 0 < v) (t : ℝ) :
    HasDerivAt (ratePsi v) (ratePsiDeriv v t) t :=
  hasDerivAt_ratePsi_of_ne_aux v (rateMGF_pos_aux hv t).ne'

/-- The explicit second derivative of the cumulant generating function. -/
private lemma hasDerivAt_ratePsiDeriv_aux {v : ℝ} (hv : 0 < v) (t : ℝ) :
    HasDerivAt (ratePsiDeriv v) (ratePsiSecond v t) t := by
  have hn : HasDerivAt (fun x : ℝ => v * (Real.exp x - Real.exp (-x)))
      (v * (Real.exp t + Real.exp (-t))) t := by
    have he₂ : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
      convert (hasDerivAt_neg' t).exp using 1
      all_goals ring
    convert ((Real.hasDerivAt_exp t).sub he₂).const_mul v using 1
    all_goals ring
  have h := hn.fun_div (hasDerivAt_rateMGF_aux v t) (rateMGF_pos_aux hv t).ne'
  change HasDerivAt (fun x : ℝ => v * (Real.exp x - Real.exp (-x)) / rateMGF v x)
    (ratePsiSecond v t) t
  convert h using 1
  dsimp [ratePsiSecond]
  field_simp [(rateMGF_pos_aux hv t).ne']
  dsimp [rateMGF]
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero t]
  ring

private lemma ratePsiSecond_pos_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) (t : ℝ) :
    0 < ratePsiSecond v t := by
  have hc : 0 < v * (1 - 2 * v) := mul_pos hv0 (by linarith)
  have hmul := mul_le_mul_of_nonneg_left (two_le_exp_add_exp_neg_aux t) hc.le
  have hn : 0 < v * (1 - 2 * v) * (Real.exp t + Real.exp (-t)) + 4 * v ^ 2 := by
    nlinarith [sq_pos_of_pos hv0]
  exact div_pos hn (pow_pos (rateMGF_pos_aux hv0 t) 2)

private lemma strictMono_ratePsiDeriv_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) :
    StrictMono (ratePsiDeriv v) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_ratePsiDeriv_aux hv0)
    (ratePsiSecond_pos_aux hv0 hv2)

/-- The tilt derivative tends to one, after dividing by the dominant exponential. -/
private lemma tendsto_ratePsiDeriv_aux {v : ℝ} (hv : 0 < v) :
    Tendsto (ratePsiDeriv v) atTop (𝓝 1) := by
  have heq : ∀ t, ratePsiDeriv v t =
      v * (1 - Real.exp (-t) ^ 2) /
        (Real.exp (-t) + v * (1 + Real.exp (-t) ^ 2 - 2 * Real.exp (-t))) := by
    intro t
    have ht : Real.exp t = (Real.exp (-t))⁻¹ := by
      simpa only [neg_neg] using Real.exp_neg (-t)
    rw [ratePsiDeriv, rateMGF, ht]
    field_simp [Real.exp_ne_zero (-t)]
  have hz : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hinner : Tendsto (fun t : ℝ => 1 + Real.exp (-t) ^ 2 - 2 * Real.exp (-t)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add (hz.pow 2)).sub (tendsto_const_nhds.mul hz)
  have hnum : Tendsto (fun t : ℝ => v * (1 - Real.exp (-t) ^ 2)) atTop (𝓝 v) := by
    have hc : Tendsto (fun _ : ℝ => v) atTop (𝓝 v) := tendsto_const_nhds
    have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using hc.mul (h1.sub (hz.pow 2))
  have hden : Tendsto
      (fun t : ℝ => Real.exp (-t) + v * (1 + Real.exp (-t) ^ 2 - 2 * Real.exp (-t)))
      atTop (𝓝 v) := by
    simpa using hz.add (tendsto_const_nhds.mul hinner)
  have hlim : Tendsto
      (fun t : ℝ => v * (1 - Real.exp (-t) ^ 2) /
        (Real.exp (-t) + v * (1 + Real.exp (-t) ^ 2 - 2 * Real.exp (-t)))) atTop (𝓝 1) := by
    have h := hnum.div hden hv.ne'
    rw [div_self hv.ne'] at h
    apply h.congr'
    exact Eventually.of_forall fun t => rfl
  apply hlim.congr'
  exact Eventually.of_forall fun t => (heq t).symm

/-- Every slope strictly between zero and one has a positive matching tilt. -/
private lemma exists_ratePsiDeriv_eq_aux {v : ℝ} (hv0 : 0 < v) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) : ∃ t, 0 < t ∧ ratePsiDeriv v t = y := by
  obtain ⟨T, hyT, hT0⟩ := (((tendsto_order.1 (tendsto_ratePsiDeriv_aux hv0)).1 y hy1).and
    (eventually_gt_atTop (0 : ℝ))).exists
  have hcont : ContinuousOn (ratePsiDeriv v) (Set.Icc 0 T) := fun x _ =>
    (hasDerivAt_ratePsiDeriv_aux hv0 x).continuousAt.continuousWithinAt
  have hyIcc : y ∈ Set.Icc (ratePsiDeriv v 0) (ratePsiDeriv v T) := by
    rw [ratePsiDeriv_zero_aux]
    exact ⟨hy0.le, hyT.le⟩
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc hT0.le hcont hyIcc
  have htne : t ≠ 0 := by
    intro ht0
    subst t
    rw [ratePsiDeriv_zero_aux] at h
    linarith
  exact ⟨t, lt_of_le_of_ne ht.1 (Ne.symm htne), h⟩

/-- R21: the rate function is strictly increasing. -/
theorem rateFunction_lt {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) {β γ : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < γ) (hγ : γ ≤ 1)  (hpos : ∀ t, 0 < rateMGF v t) (hderiv : ∀ t, HasDerivAt (ratePsi v) (ratePsiDeriv v t) t)
    (hstrict : StrictMono (ratePsiDeriv v))
    (hlimlog : Tendsto (fun t => ratePsi v t - t) atTop (𝓝 (Real.log v))): rateFunction v β < rateFunction v γ := by
  by_cases hβpos : 0 < β
  · have hβ1 : β < 1 := hβ.trans_le hγ
    obtain ⟨t, ht, h⟩ := exists_ratePsiDeriv_eq_aux hv0 hβpos hβ1
    rw [rateFunction_eq_of_ratePsiDeriv_eq hv0 hv2 hβpos hβ1 ht h hpos hderiv hstrict]
    have hmul : t * β < t * γ := mul_lt_mul_of_pos_left hβ ht
    exact (sub_lt_sub_right hmul _).trans_le
      (rateObjective_le_rateFunction_aux hv0 hv2 hγ ht.le)
  · have hβeq : β = 0 := le_antisymm (not_lt.mp hβpos) hβ0
    subst β
    rw [rateFunction_zero hv0.le]
    by_cases hγ1 : γ = 1
    · subst γ
      rw [rateFunction_one hv0 hv2 hlimlog]
      have hv1 : v < 1 := hv2.trans (by norm_num)
      linarith [Real.log_neg hv0 hv1]
    · have hγlt : γ < 1 := lt_of_le_of_ne hγ hγ1
      exact rateFunction_pos hv0 hv2 hβ hγlt hpos hderiv hstrict
        (fun hy0 hy1 => exists_ratePsiDeriv_eq_aux hv0 hy0 hy1)

private lemma binaryEntropy_half_aux : binaryEntropy (1 / 2) = Real.log 2 := by
  have h : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  norm_num [binaryEntropy, h]
  ring

/-- The balanced tilt has the stated derivative. -/
private lemma ratePsiDeriv_quarter_tilt_aux {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ratePsiDeriv (1 / 4) (Real.log ((1 + β) / (1 - β))) = β := by
  let r := (1 + β) / (1 - β)
  have hden : 1 - β ≠ 0 := (sub_pos.mpr hβ1).ne'
  have hr : 0 < r := by
    dsimp [r]
    exact div_pos (by linarith) (sub_pos.mpr hβ1)
  have he : Real.exp (Real.log r) = r := Real.exp_log hr
  have hen : Real.exp (-Real.log r) = r⁻¹ := by rw [Real.exp_neg, he]
  have hmgf : rateMGF (1 / 4) (Real.log r) ≠ 0 :=
    (rateMGF_pos_aux (by norm_num) _).ne'
  change ratePsiDeriv (1 / 4) (Real.log r) = β
  simp only [ratePsiDeriv, rateMGF, he, hen] at hmgf ⊢
  field_simp [hr.ne', hmgf]
  dsimp [r]
  field_simp [hden]
  ring

/-- Evaluation of the balanced objective at its maximizing tilt. -/
private lemma rateObjective_quarter_tilt_aux {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Real.log ((1 + β) / (1 - β)) * β - ratePsi (1 / 4) (Real.log ((1 + β) / (1 - β))) =
      2 * (Real.log 2 - binaryEntropy ((1 + β) / 2)) := by
  let q := (1 + β) / 2
  let t := Real.log ((1 + β) / (1 - β))
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have h1q0 : 0 < 1 - q := sub_pos.mpr hq1
  have hden : 1 - β ≠ 0 := (sub_pos.mpr hβ1).ne'
  have hqr : (1 + β) / (1 - β) = q / (1 - q) := by
    dsimp [q]
    field_simp [hden, h1q0.ne']
    ring_nf
    field_simp [hden]
    ring
  have ht : t = Real.log (q / (1 - q)) := by dsimp [t]; rw [hqr]
  have he : Real.exp t = q / (1 - q) := by
    rw [ht, Real.exp_log (div_pos hq0 h1q0)]
  have hen : Real.exp (-t) = (1 - q) / q := by
    rw [Real.exp_neg, he, inv_div]
  have hmgf : rateMGF (1 / 4) t = (4 * q * (1 - q))⁻¹ := by
    simp only [rateMGF, he, hen]
    field_simp [hq0.ne', h1q0.ne']
    ring
  have hpsi : ratePsi (1 / 4) t = -(Real.log 4 + Real.log q + Real.log (1 - q)) := by
    rw [ratePsi, hmgf, Real.log_inv,
      Real.log_mul (mul_ne_zero (by norm_num) hq0.ne') h1q0.ne',
      Real.log_mul (by norm_num) hq0.ne']
  have htlog : t = Real.log q - Real.log (1 - q) := by
    rw [ht, Real.log_div hq0.ne' h1q0.ne']
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hβq : β = 2 * q - 1 := by dsimp [q]; ring
  change t * β - ratePsi (1 / 4) t = 2 * (Real.log 2 - binaryEntropy q)
  rw [hpsi, htlog, hlog4, hβq]
  dsimp [binaryEntropy]
  ring

/-- R28: the closed form of the rate function at `p = 1/2`. -/
theorem rateFunction_quarter {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    rateFunction (1 / 4) β = 2 * (Real.log 2 - binaryEntropy ((1 + β) / 2)) := by
  by_cases hβpos : 0 < β
  · have hv0 : (0 : ℝ) < 1 / 4 := by norm_num
    have hv2 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
    have hr1 : 1 < (1 + β) / (1 - β) := by
      apply (one_lt_div (sub_pos.mpr hβ1)).2
      linarith
    have ht : 0 < Real.log ((1 + β) / (1 - β)) := Real.log_pos hr1
    rw [rateFunction_eq_of_ratePsiDeriv_eq hv0 hv2 hβpos hβ1 ht
      (ratePsiDeriv_quarter_tilt_aux hβpos hβ1) (rateMGF_pos_aux hv0)
      (hasDerivAt_ratePsi_aux hv0) (strictMono_ratePsiDeriv_aux hv0 hv2)]
    exact rateObjective_quarter_tilt_aux hβ0 hβ1
  · have hβeq : β = 0 := le_antisymm (not_lt.mp hβpos) hβ0
    subst β
    rw [rateFunction_zero (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have h : binaryEntropy ((1 + (0 : ℝ)) / 2) = Real.log 2 := by
      convert binaryEntropy_half_aux using 1
      norm_num
    rw [h]
    ring

/-- R29: the rate function at `p = 1/2` is attained by the stated tilt. -/
theorem rateFunction_quarter_tilt {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ratePsiDeriv (1 / 4) (Real.log ((1 + β) / (1 - β))) = β := by
  exact ratePsiDeriv_quarter_tilt_aux hβ0 hβ1

end

end Decoupling.Probability
