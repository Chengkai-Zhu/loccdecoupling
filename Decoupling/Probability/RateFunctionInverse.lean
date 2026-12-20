import Decoupling.Probability.RateFunction
import Decoupling.Probability.RateFunctionBaseTwo

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-!
# B7: the inverse of the Legendre rate function

Piece B of `SPEC3.lean`: existence, uniqueness, monotonicity and continuity of
the inverse of the natural-log Legendre rate on its range, with the paper's
piecewise convention, plus the base-two version stated with the unfolded
`rateFunction v β / Real.log 2` (piece A owns `rateFunction2`).
-/

/-! ## Discharged hypotheses of the rate function -/

/-- Continuity of the rate function on `[0,1]`, with its hypotheses discharged. -/
private lemma continuousOn_rateFunction_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) :
    ContinuousOn (rateFunction v) (Set.Icc 0 1) :=
  continuous_rateFunction hv0 hv2 (rateMGF_pos hv0) (ratePsi_nonneg hv0)
    (hasDerivAt_ratePsi hv0) (strictMono_ratePsiDeriv hv0 hv2)
    (tendsto_ratePsiDeriv hv0) (tendsto_ratePsi_sub hv0)

/-- Strict increase of the rate function on `[0,1]`, with its hypotheses discharged. -/
private lemma rateFunction_lt_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) {β γ : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < γ) (hγ : γ ≤ 1) : rateFunction v β < rateFunction v γ :=
  rateFunction_lt hv0 hv2 hβ0 hβ hγ (rateMGF_pos hv0) (hasDerivAt_ratePsi hv0)
    (strictMono_ratePsiDeriv hv0 hv2) (tendsto_ratePsi_sub hv0)

/-- The endpoint value at slope one. -/
private lemma rateFunction_one_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) :
    rateFunction v 1 = -Real.log v :=
  rateFunction_one hv0 hv2 (tendsto_ratePsi_sub hv0)

/-- The maximal rate is positive. -/
private lemma neg_log_pos_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) :
    0 < -Real.log v := by
  have hv1 : v < 1 := hv2.trans (by norm_num)
  linarith [Real.log_neg hv0 hv1]

/-- The rate function is strictly monotone on `[0,1]`. -/
private lemma strictMonoOn_rateFunction_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) :
    StrictMonoOn (rateFunction v) (Set.Icc 0 1) :=
  fun _ hβ _ hγ h => rateFunction_lt_aux hv0 hv2 hβ.1 h hγ.2

/-! ## B1–B9: the natural-log inverse -/

/-- B1: existence and uniqueness of the preimage on the range. -/
theorem exists_rateFunction_eq {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ -Real.log v) :
    ∃! β, β ∈ Set.Icc (0 : ℝ) 1 ∧ rateFunction v β = γ := by
  have hcont := continuousOn_rateFunction_aux hv0 hv2
  have hmem : γ ∈ Set.Icc (rateFunction v 0) (rateFunction v 1) := by
    rw [rateFunction_zero hv0.le, rateFunction_one_aux hv0 hv2]
    exact ⟨hγ0, hγ1⟩
  obtain ⟨β, hβ, hβγ⟩ := intermediate_value_Icc zero_le_one hcont hmem
  refine ⟨β, ⟨hβ, hβγ⟩, ?_⟩
  rintro β' ⟨hβ', hβ'γ⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := rateFunction_lt_aux hv0 hv2 hβ'.1 hlt hβ.2
    linarith
  · have h := rateFunction_lt_aux hv0 hv2 hβ.1 hgt hβ'.2
    linarith

/-- B2: the inverse. On the range it is the unique preimage; at or above
`-log v` it is one, as in the paper's piecewise formula for the inverse budget.
The additional zero branch below the range only makes the function total: the
paper's formula is stated for nonnegative exponents. -/
def rateFunctionInv (v γ : ℝ) : ℝ :=
  if h : 0 < v ∧ v < 1 / 2 ∧ 0 ≤ γ ∧ γ ≤ -Real.log v then
    Classical.choose (exists_rateFunction_eq h.1 h.2.1 h.2.2.1 h.2.2.2)
  else if γ < 0 then 0 else 1

/-- The specification of the chosen preimage, spelled out. -/
private lemma exists_rateFunction_eq_choose_spec_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ -Real.log v) :
    (Classical.choose (exists_rateFunction_eq hv0 hv2 hγ0 hγ1) ∈ Set.Icc (0 : ℝ) 1 ∧
      rateFunction v (Classical.choose (exists_rateFunction_eq hv0 hv2 hγ0 hγ1)) = γ) ∧
      ∀ y, (y ∈ Set.Icc (0 : ℝ) 1 ∧ rateFunction v y = γ) →
        y = Classical.choose (exists_rateFunction_eq hv0 hv2 hγ0 hγ1) :=
  Classical.choose_spec (exists_rateFunction_eq hv0 hv2 hγ0 hγ1)

/-- The chosen branch of the inverse on the range. -/
private lemma rateFunctionInv_of_mem_aux {v γ : ℝ}
    (h : 0 < v ∧ v < 1 / 2 ∧ 0 ≤ γ ∧ γ ≤ -Real.log v) :
    rateFunctionInv v γ =
      Classical.choose (exists_rateFunction_eq h.1 h.2.1 h.2.2.1 h.2.2.2) := by
  rw [rateFunctionInv, dite_eq_left h]

/-- The inverse always takes values in `[0,1]` above slope zero. -/
private lemma rateFunctionInv_mem_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) {γ : ℝ}
    (hγ0 : 0 ≤ γ) : rateFunctionInv v γ ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hγ1 : γ ≤ -Real.log v
  · have h : 0 < v ∧ v < 1 / 2 ∧ 0 ≤ γ ∧ γ ≤ -Real.log v := ⟨hv0, hv2, hγ0, hγ1⟩
    rw [rateFunctionInv_of_mem_aux h]
    exact (exists_rateFunction_eq_choose_spec_aux hv0 hv2 hγ0 hγ1).1.1
  · have h : ¬ (0 < v ∧ v < 1 / 2 ∧ 0 ≤ γ ∧ γ ≤ -Real.log v) := fun h => hγ1 h.2.2.2
    have hγ : ¬ γ < 0 := not_lt.mpr hγ0
    rw [rateFunctionInv, dite_eq_right h, ite_eq_right hγ]
    exact ⟨zero_le_one, le_rfl⟩

/-- B3 -/
theorem rateFunction_rateFunctionInv {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ -Real.log v) :
    rateFunction v (rateFunctionInv v γ) = γ := by
  rw [rateFunctionInv_of_mem_aux ⟨hv0, hv2, hγ0, hγ1⟩]
  exact (exists_rateFunction_eq_choose_spec_aux hv0 hv2 hγ0 hγ1).1.2

/-- B4 -/
theorem rateFunctionInv_rateFunction {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    rateFunctionInv v (rateFunction v β) = β := by
  have hγ0 : 0 ≤ rateFunction v β := by
    rw [← rateFunction_zero hv0.le]
    exact rateFunction_antitone hv0 hv2 le_rfl hβ0 hβ1
  have hγ1 : rateFunction v β ≤ -Real.log v := by
    rw [← rateFunction_one_aux hv0 hv2]
    exact rateFunction_antitone hv0 hv2 hβ0 hβ1 le_rfl
  rw [rateFunctionInv_of_mem_aux ⟨hv0, hv2, hγ0, hγ1⟩]
  exact (exists_rateFunction_eq_choose_spec_aux hv0 hv2 hγ0 hγ1).2 β ⟨⟨hβ0, hβ1⟩, rfl⟩ |>.symm

/-- B5 -/
theorem rateFunctionInv_eq_one {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {γ : ℝ} (hγ : -Real.log v ≤ γ) : rateFunctionInv v γ = 1 := by
  have hpos : 0 < -Real.log v := neg_log_pos_aux hv0 hv2
  by_cases hγ1 : γ ≤ -Real.log v
  · have hγ0 : 0 ≤ γ := hpos.le.trans hγ
    have hinv := rateFunction_rateFunctionInv hv0 hv2 hγ0 hγ1
    have hmem := rateFunctionInv_mem_aux hv0 hv2 hγ0
    by_contra hne
    have hlt : rateFunctionInv v γ < 1 := lt_of_le_of_ne hmem.2 hne
    have h := rateFunction_lt_aux hv0 hv2 hmem.1 hlt le_rfl
    rw [rateFunction_one_aux hv0 hv2, hinv] at h
    linarith
  · have h : ¬ (0 < v ∧ v < 1 / 2 ∧ 0 ≤ γ ∧ γ ≤ -Real.log v) := fun h => hγ1 h.2.2.2
    have hγ0 : ¬ γ < 0 := not_lt.mpr (hpos.le.trans hγ)
    rw [rateFunctionInv, dite_eq_right h, ite_eq_right hγ0]

/-- B6 -/
theorem rateFunctionInv_eq_zero {v : ℝ} {γ : ℝ} (hγ : γ < 0) :
    rateFunctionInv v γ = 0 := by
  have h : ¬ (0 < v ∧ v < 1 / 2 ∧ 0 ≤ γ ∧ γ ≤ -Real.log v) :=
    fun h => not_le_of_gt hγ h.2.2.1
  rw [rateFunctionInv, dite_eq_right h, ite_eq_left hγ]

/-- B7 -/
theorem rateFunctionInv_mem {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {γ : ℝ} (hγ0 : 0 ≤ γ) :
    rateFunctionInv v γ ∈ Set.Icc (0 : ℝ) 1 :=
  rateFunctionInv_mem_aux hv0 hv2 hγ0

/-- B8 -/
theorem rateFunctionInv_mono {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {γ₁ γ₂ : ℝ} (h : γ₁ ≤ γ₂) :
    rateFunctionInv v γ₁ ≤ rateFunctionInv v γ₂ := by
  by_cases h1 : γ₁ < 0
  · rw [rateFunctionInv_eq_zero h1]
    by_cases h2 : γ₂ < 0
    · rw [rateFunctionInv_eq_zero h2]
    · exact (rateFunctionInv_mem_aux hv0 hv2 (not_lt.mp h2)).1
  · have hγ₁0 : 0 ≤ γ₁ := not_lt.mp h1
    by_cases h1' : -Real.log v < γ₁
    · rw [rateFunctionInv_eq_one hv0 hv2 h1'.le,
        rateFunctionInv_eq_one hv0 hv2 (h1'.le.trans h)]
    · have hγ₁1 : γ₁ ≤ -Real.log v := not_lt.mp h1'
      by_cases h2' : -Real.log v < γ₂
      · rw [rateFunctionInv_eq_one hv0 hv2 h2'.le]
        exact (rateFunctionInv_mem_aux hv0 hv2 hγ₁0).2
      · have hγ₂1 : γ₂ ≤ -Real.log v := not_lt.mp h2'
        have hγ₂0 : 0 ≤ γ₂ := hγ₁0.trans h
        have hf1 := rateFunction_rateFunctionInv hv0 hv2 hγ₁0 hγ₁1
        have hf2 := rateFunction_rateFunctionInv hv0 hv2 hγ₂0 hγ₂1
        have hm1 := rateFunctionInv_mem_aux hv0 hv2 hγ₁0
        have hm2 := rateFunctionInv_mem_aux hv0 hv2 hγ₂0
        by_contra hlt
        have hlt' : rateFunctionInv v γ₂ < rateFunctionInv v γ₁ := lt_of_not_ge hlt
        have hlt'' := rateFunction_lt_aux hv0 hv2 hm2.1 hlt' hm1.2
        linarith

/-- B9 -/
theorem continuousOn_rateFunctionInv {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) :
    ContinuousOn (rateFunctionInv v) (Set.Icc 0 (-Real.log v)) := by
  have hmono := strictMonoOn_rateFunction_aux hv0 hv2
  intro γ₀ hγ₀
  have hβ₀ : rateFunctionInv v γ₀ ∈ Set.Icc (0 : ℝ) 1 :=
    rateFunctionInv_mem_aux hv0 hv2 hγ₀.1
  have hfβ₀ : rateFunction v (rateFunctionInv v γ₀) = γ₀ :=
    rateFunction_rateFunctionInv hv0 hv2 hγ₀.1 hγ₀.2
  change Tendsto (rateFunctionInv v) (𝓝[Set.Icc 0 (-Real.log v)] γ₀)
    (𝓝 (rateFunctionInv v γ₀))
  rw [tendsto_order]
  constructor
  · intro b hb
    by_cases hb0 : b < 0
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      have hm : 0 ≤ rateFunctionInv v γ := (rateFunctionInv_mem_aux hv0 hv2 hγ.1).1
      linarith
    · have hb0' : 0 ≤ b := not_lt.mp hb0
      let c := (b + rateFunctionInv v γ₀) / 2
      have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · dsimp [c]; linarith [hβ₀.1]
        · dsimp [c]; linarith [hβ₀.2]
      have hcβ : c < rateFunctionInv v γ₀ := by dsimp [c]; linarith
      have hbc : b < c := by dsimp [c]; linarith
      have hfc : rateFunction v c < γ₀ := by
        rw [← hfβ₀]
        exact hmono hc_mem hβ₀ hcβ
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hfc)] with γ hγ hγc
      have hγc' : rateFunction v c < γ := hγc
      have hd_mem := rateFunctionInv_mem_aux hv0 hv2 hγ.1
      have hfd := rateFunction_rateFunctionInv hv0 hv2 hγ.1 hγ.2
      have hcd : c < rateFunctionInv v γ := by
        by_contra hle
        have h1 := hmono.monotoneOn hd_mem hc_mem (not_lt.mp hle)
        linarith
      exact hbc.trans hcd
  · intro b hb
    by_cases hb1 : 1 < b
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      have hm : rateFunctionInv v γ ≤ 1 := (rateFunctionInv_mem_aux hv0 hv2 hγ.1).2
      linarith
    · let c := (rateFunctionInv v γ₀ + b) / 2
      have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · dsimp [c]; linarith [hβ₀.1]
        · dsimp [c]; linarith [hβ₀.2, not_lt.mp hb1]
      have hβc : rateFunctionInv v γ₀ < c := by dsimp [c]; linarith
      have hcb : c < b := by dsimp [c]; linarith
      have hfc : γ₀ < rateFunction v c := by
        rw [← hfβ₀]
        exact hmono hβ₀ hc_mem hβc
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hfc)] with γ hγ hγc
      have hγc' : γ < rateFunction v c := hγc
      have hd_mem := rateFunctionInv_mem_aux hv0 hv2 hγ.1
      have hfd := rateFunction_rateFunctionInv hv0 hv2 hγ.1 hγ.2
      have hdc : rateFunctionInv v γ < c := by
        by_contra hle
        have h1 := hmono.monotoneOn hc_mem hd_mem (not_lt.mp hle)
        linarith
      exact hdc.trans hcb

/-! ## B10–B13: the base-two inverse -/

/-- B10: the base-two inverse. -/
def rateFunction2Inv (v γ : ℝ) : ℝ := rateFunctionInv v (γ * Real.log 2)

/-- B11 -/
theorem rateFunction2_rateFunction2Inv {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ -Real.log v / Real.log 2) :
    rateFunction2 v (rateFunction2Inv v γ) = γ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ0' : 0 ≤ γ * Real.log 2 := mul_nonneg hγ0 hlog2.le
  have hγ1' : γ * Real.log 2 ≤ -Real.log v := by
    have hmul := mul_le_mul_of_nonneg_right hγ1 hlog2.le
    rw [div_mul_cancel₀ _ hlog2.ne'] at hmul
    exact hmul
  rw [rateFunction2Inv, rateFunction2, rateFunction_rateFunctionInv hv0 hv2 hγ0' hγ1',
    mul_div_cancel_right₀ _ hlog2.ne']

/-- B12 -/
theorem rateFunction2Inv_rateFunction2 {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    rateFunction2Inv v (rateFunction2 v β) = β := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [rateFunction2Inv, rateFunction2, div_mul_cancel₀ _ hlog2]
  exact rateFunctionInv_rateFunction hv0 hv2 hβ0 hβ1

/-- B13: the paper's piecewise form of the inverse budget at the analytic level:
`I_p⁻¹(γ)` below the maximal exponent and `1` at or above it. -/
theorem rateFunction2Inv_eq_one {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {γ : ℝ} (hγ : -Real.log v / Real.log 2 ≤ γ) :
    rateFunction2Inv v γ = 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hγ hlog2.le
  rw [div_mul_cancel₀ _ hlog2.ne'] at hmul
  exact rateFunctionInv_eq_one hv0 hv2 hmul

/-- The paper's inverse budget at the analytic level: on the base-two range,
`rateFunction2Inv v γ` is the unique slope in `[0,1]` whose base-two rate is `γ`. -/
theorem existsUnique_rateFunction2_eq {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ -Real.log v / Real.log 2) :
    ∃! β, β ∈ Set.Icc (0 : ℝ) 1 ∧ rateFunction2 v β = γ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨rateFunction2Inv v γ, ⟨?_, rateFunction2_rateFunction2Inv hv0 hv2 hγ0 hγ1⟩, ?_⟩
  · exact rateFunctionInv_mem hv0 hv2 (mul_nonneg hγ0 hlog2.le)
  · rintro β ⟨hβ, hβγ⟩
    have h := rateFunction2Inv_rateFunction2 hv0 hv2 hβ.1 hβ.2
    rw [hβγ] at h
    exact h.symm

end

end Decoupling.Probability
