import Decoupling.LOCC.FlaggedDeviationPrinciples
import Decoupling.LOCC.Reliability
import Decoupling.Probability.RateFunctionInverse

open scoped BigOperators NNReal ENNReal ProbabilityTheory unitInterval Topology ComplexOrder MatrixOrder

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.LOCC

open Decoupling.Probability

noncomputable section

/-!
# The operational inverse-budget formula for the flagged state

This file proves the paper's `sm:eq:inverse-budget` for the flagged state
`ω_p`, at the operational level, from the certified modules:

* the operational reliability-rate definitions (`Decoupling.LOCC.Reliability`),
* the operational large-deviation limit for the flagged state
  (`Decoupling.LOCC.FlaggedDeviationPrinciples`),
* the inverse of the Legendre rate function
  (`Decoupling.Probability.RateFunctionInverse`).

The strategy is the standard one. For the upper bounds we exhibit an admissible
Bell-budget schedule, namely `⌈n β⌉₊` with `β = rateFunctionInv v γ` (or the
trivial schedule `n` above the maximal exponent); for the lower bounds we show
that every admissible schedule has limiting rate at least `β`, by dominating it
eventually by a schedule with strictly smaller limiting rate `y < β` and using
antitonicity of the operational error in the Bell budget.

At the exponent `γ = 0` the schedule `⌈n β⌉₊` is identically zero and is not
admissible (its error does not vanish). The upper bound there is obtained
instead from monotonicity of the reliability rate in `γ` together with the
`γ > 0` case, by letting the exponent tend to zero.
-/

/-! ## Discharged hypotheses of the rate function -/

/-- Strict increase of the rate function on `[0,1]`, with its hypotheses discharged. -/
private lemma rateFunction_lt_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) {β γ : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < γ) (hγ : γ ≤ 1) : rateFunction v β < rateFunction v γ :=
  rateFunction_lt hv0 hv2 hβ0 hβ hγ (rateMGF_pos hv0) (hasDerivAt_ratePsi hv0)
    (strictMono_ratePsiDeriv hv0 hv2) (tendsto_ratePsi_sub hv0)

/-- The endpoint value at slope one, with its hypothesis discharged. -/
private lemma rateFunction_one_aux {v : ℝ} (hv0 : 0 < v) (hv2 : v < 1 / 2) :
    rateFunction v 1 = -Real.log v :=
  rateFunction_one hv0 hv2 (tendsto_ratePsi_sub hv0)

/-! ## The variance parameter of the flagged state -/

private lemma flaggedVar_pos {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < (p : ℝ) * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)

private lemma flaggedVar_lt_half {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (p : ℝ) * (1 - p) < 1 / 2 := by
  nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]

/-! ## Antitonicity of the flagged operational error in the Bell budget -/

private lemma gain_mono_budget {j k b₁ b₂ : ℕ} (h : b₁ ≤ b₂) :
    Decoupling.Flagged.gain j b₁ k ≤ Decoupling.Flagged.gain j b₂ k := by
  unfold Decoupling.Flagged.gain
  refine le_min (min_le_left _ _) ?_
  exact le_trans (min_le_right _ _) (zpow_le_zpow_right₀ (by norm_num) (by omega))

private lemma conditionalScore_mono_budget {n : ℕ} {p : ℝ} {b₁ b₂ : ℕ} (h : b₁ ≤ b₂)
    (j : Fin (n + 1)) {q : Fin (n + 1) → ℝ}
    (hq : q ∈ Decoupling.Flagged.ProbabilitySimplex n) :
    Decoupling.Flagged.conditionalScore n p b₁ j q ≤
      Decoupling.Flagged.conditionalScore n p b₂ j q := by
  unfold Decoupling.Flagged.conditionalScore
  apply Finset.sum_le_sum
  intro k _
  have hq0 : 0 ≤ q k := hq.1 k
  have hg : Decoupling.Flagged.gain j b₁ k * q k ≤ Decoupling.Flagged.gain j b₂ k * q k :=
    mul_le_mul_of_nonneg_right (gain_mono_budget h) hq0
  exact le_min (min_le_left _ _) (le_trans (min_le_right _ _) hg)

private lemma conditionalOptimum_mono_budget {n : ℕ} {p : ℝ} {b₁ b₂ : ℕ} (h : b₁ ≤ b₂)
    (j : Fin (n + 1)) :
    Decoupling.Flagged.conditionalOptimum n p b₁ j ≤
      Decoupling.Flagged.conditionalOptimum n p b₂ j := by
  apply csSup_le (Decoupling.Flagged.scoreSet_nonempty n p b₁ j)
  rintro x ⟨q, hq, rfl⟩
  exact (conditionalScore_mono_budget h j hq).trans
    (Decoupling.Flagged.le_conditionalOptimum n p b₂ j hq)

/-- The variational flagged error is antitone in the Bell budget. -/
private lemma flaggedError_antitone_budget {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) :
    Decoupling.Flagged.flaggedError n p b₂ ≤ Decoupling.Flagged.flaggedError n p b₁ := by
  unfold Decoupling.Flagged.flaggedError
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (Decoupling.Flagged.binomialWeight_nonneg hp0 hp1)
  exact sub_le_sub_left (conditionalOptimum_mono_budget h j) 1

/-- The IID operational error of the flagged state is antitone in the Bell budget. -/
private lemma iidOperationalError_flagged_antitone_budget (p : unitInterval) {b₁ b₂ : ℕ}
    (h : b₁ ≤ b₂) (n : ℕ) :
    iidOperationalError n b₂ (flaggedQutritState p) ≤
      iidOperationalError n b₁ (flaggedQutritState p) := by
  rw [iidOperationalError_eq_flaggedError, iidOperationalError_eq_flaggedError]
  exact flaggedError_antitone_budget (unitInterval.nonneg p) (unitInterval.le_one p) h

/-- A schedule dominated by another one has the smaller error exponent. -/
private lemma errExponent_flagged_le_of_le {p : unitInterval} {b c : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, b n ≤ c n) :
    errExponent (fun n => iidOperationalError n (b n) (flaggedQutritState p)) ≤
      errExponent (fun n => iidOperationalError n (c n) (flaggedQutritState p)) := by
  apply errExponent_antitone
  · exact Eventually.of_forall fun n => iidOperationalError_nonneg n (c n) (flaggedQutritState p)
  · filter_upwards [h] with n hn
    exact iidOperationalError_flagged_antitone_budget p hn n

/-! ## The error exponent of a schedule with a limiting rate -/

/-- For `b n / n → β < 1`, the operational error exponent of the flagged state is the
rate function at `β`. -/
private lemma errExponent_flagged_of_tendsto (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (b : ℕ → ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    errExponent (fun n => iidOperationalError n (b n) (flaggedQutritState p)) =
      ENNReal.ofReal (rateFunction ((p : ℝ) * (1 - p)) β) := by
  have hld := tendsto_iidOperationalError_flagged_neg_log_div_rate p hp0 hp1 b hβ0 hβ1 hb
  have hlt : ∀ᶠ n in atTop, (b n : ℝ) / (n : ℝ) < 1 := (tendsto_order.1 hb).2 1 hβ1
  have hpos : ∀ᶠ n in atTop, 0 < iidOperationalError n (b n) (flaggedQutritState p) := by
    filter_upwards [hlt, eventually_gt_atTop 0] with n hn hnpos
    have hnreal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
    have hbn : (b n : ℝ) < (n : ℝ) := (div_lt_one hnreal).mp hn
    have hbn' : b n < n := by exact_mod_cast hbn
    have hne : iidOperationalError n (b n) (flaggedQutritState p) ≠ 0 := by
      rw [ne_eq, iidOperationalError_flagged_eq_zero_iff p hp0 hp1]
      exact not_le.mpr hbn'
    exact lt_of_le_of_ne (iidOperationalError_nonneg n (b n) (flaggedQutritState p)) (Ne.symm hne)
  have hterm : (fun n => errTerm (iidOperationalError n (b n) (flaggedQutritState p)) n) =ᶠ[atTop]
      fun n => ENNReal.ofReal
        (-Real.log (iidOperationalError n (b n) (flaggedQutritState p)) / (n : ℝ)) := by
    filter_upwards [hpos] with n hn
    simp [errTerm, ne_of_gt hn]
  unfold errExponent
  rw [liminf_congr hterm]
  exact ((ENNReal.continuous_ofReal.tendsto _).comp hld).liminf_eq

/-! ## Limiting rates of the rounded schedules -/

/-- The rounded schedule `⌈n y⌉₊` has limiting rate `y`. -/
private lemma tendsto_ceil_mul_div {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ => (⌈(n : ℝ) * y⌉₊ : ℝ) / (n : ℝ)) atTop (𝓝 y) := by
  have hupper : Tendsto (fun n : ℕ => y + 1 / (n : ℝ)) atTop (𝓝 y) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
    simpa using h0.const_add y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnreal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hnreal, mul_comm]
    exact Nat.le_ceil ((n : ℝ) * y)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnreal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlt : (⌈(n : ℝ) * y⌉₊ : ℝ) < (n : ℝ) * y + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hnreal.le hy)
    have hdiv : (⌈(n : ℝ) * y⌉₊ : ℝ) / (n : ℝ) < ((n : ℝ) * y + 1) / (n : ℝ) :=
      div_lt_div_of_pos_right hlt hnreal
    have heq : ((n : ℝ) * y + 1) / (n : ℝ) = y + 1 / (n : ℝ) := by
      field_simp [hnreal.ne']
    linarith

/-- For `y > 0`, the rounded schedule `⌈n y⌉₊` lies above the square-root scale. -/
private lemma tendsto_ceil_mul_div_sqrt {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ => (⌈(n : ℝ) * y⌉₊ : ℝ) / √(n : ℝ)) atTop atTop := by
  have hinf : Tendsto (fun n : ℕ => y * √(n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hy
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_atTop_mono' atTop ?_ hinf
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnreal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnreal
  rw [le_div_iff₀ hsqrt]
  calc y * √(n : ℝ) * √(n : ℝ) = (n : ℝ) * y := by
        rw [mul_assoc, Real.mul_self_sqrt hnreal.le]
        ring
    _ ≤ (⌈(n : ℝ) * y⌉₊ : ℝ) := Nat.le_ceil _

private lemma budgetRate_eq_ofReal_div (b : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    budgetRate b n = ENNReal.ofReal ((b n : ℝ) / (n : ℝ)) := by
  have hnreal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [budgetRate, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos hnreal]

private lemma tendsto_budgetRate_of_tendsto {b : ℕ → ℕ} {β : ℝ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (budgetRate b) atTop (𝓝 (ENNReal.ofReal β)) := by
  have h : budgetRate b =ᶠ[atTop] fun n => ENNReal.ofReal ((b n : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact budgetRate_eq_ofReal_div b hn
  exact ((ENNReal.continuous_ofReal.tendsto _).comp hb).congr' h.symm

/-! ## A limsup below a bound is eventually below it -/

private lemma eventually_le_of_limsup_lt {u : ℕ → ℝ≥0∞} {x : ℝ≥0∞}
    (h : limsup u atTop < x) : ∀ᶠ n in atTop, u n ≤ x := by
  by_contra h'
  have h2 : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ¬ u n ≤ x := by
    intro N
    by_contra hN
    apply h'
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    by_contra hn'
    exact hN ⟨n, hn, hn'⟩
  have hle : x ≤ limsup u atTop := by
    rw [limsup_eq]
    refine le_sInf fun a ha => ?_
    have ha' : ∀ᶠ n in atTop, u n ≤ a := ha
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ha'
    obtain ⟨n, hnM, hn⟩ := h2 M
    exact (lt_of_not_ge hn).le.trans (hM n hnM)
  exact not_le_of_gt h hle

/-- If the limiting rate of a schedule is strictly below `y`, the schedule is eventually
dominated by `⌈n y⌉₊`. -/
private lemma eventually_le_ceil_of_limsup_lt {b : ℕ → ℕ} {y : ℝ} (hy : 0 < y)
    (h : limsup (budgetRate b) atTop < ENNReal.ofReal y) :
    ∀ᶠ n in atTop, b n ≤ ⌈(n : ℝ) * y⌉₊ := by
  filter_upwards [eventually_le_of_limsup_lt h, eventually_gt_atTop 0] with n hn hnpos
  have hnreal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hq : ENNReal.ofReal ((b n : ℝ) / (n : ℝ)) ≤ ENNReal.ofReal y := by
    rwa [← budgetRate_eq_ofReal_div b hnpos]
  have hq' : (b n : ℝ) / (n : ℝ) ≤ y := (ENNReal.ofReal_le_ofReal_iff hy.le).mp hq
  have hmul : (b n : ℝ) ≤ (n : ℝ) * y := by
    rw [mul_comm]
    exact (div_le_iff₀ hnreal).mp hq'
  exact Nat.cast_le.mp (hmul.trans (Nat.le_ceil _))

/-! ## The lower bound for the reliability rate -/

/-- If every rate below `c` gives an error exponent strictly below `γ`, then every
admissible schedule has limiting rate at least `c`. -/
private lemma le_reliabilityRate_flagged_of_forall (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {γ : ℝ≥0∞} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h : ∀ y : ℝ, 0 ≤ y → y < c →
      ENNReal.ofReal (rateFunction ((p : ℝ) * (1 - p)) y) < γ) :
    ENNReal.ofReal c ≤ reliabilityRate (flaggedQutritState p) γ := by
  apply le_reliabilityRate
  intro schedule hschedule
  by_contra hlt
  have hL : limsup (budgetRate schedule) atTop < ENNReal.ofReal c := lt_of_not_ge hlt
  rcases eq_or_lt_of_le hc0 with rfl | hcpos
  · rw [ENNReal.ofReal_zero] at hL
    exact not_lt_of_ge zero_le hL
  · have hLtop : limsup (budgetRate schedule) atTop ≠ ⊤ :=
      ne_of_lt (lt_of_lt_of_le hL le_top)
    have hLeq : ENNReal.ofReal (limsup (budgetRate schedule) atTop).toReal =
        limsup (budgetRate schedule) atTop := ENNReal.ofReal_toReal hLtop
    have hl : (limsup (budgetRate schedule) atTop).toReal < c := by
      have h1 : ENNReal.ofReal (limsup (budgetRate schedule) atTop).toReal < ENNReal.ofReal c :=
        hLeq.symm ▸ hL
      exact (ENNReal.ofReal_lt_ofReal_iff hcpos).mp h1
    let l := (limsup (budgetRate schedule) atTop).toReal
    have hl0 : 0 ≤ l := ENNReal.toReal_nonneg
    let y : ℝ := (l + c) / 2
    have hy0 : 0 < y := by dsimp [y]; linarith
    have hyc : y < c := by dsimp [y]; linarith
    have hy1 : y < 1 := by dsimp [y]; linarith
    have hLy : limsup (budgetRate schedule) atTop < ENNReal.ofReal y := by
      rw [← hLeq]
      exact (ENNReal.ofReal_lt_ofReal_iff hy0).mpr (by dsimp [y]; linarith)
    have hdom : ∀ᶠ n in atTop, schedule n ≤ ⌈(n : ℝ) * y⌉₊ :=
      eventually_le_ceil_of_limsup_lt hy0 hLy
    have hexp : errExponent (fun n => iidOperationalError n (schedule n) (flaggedQutritState p)) ≤
        ENNReal.ofReal (rateFunction ((p : ℝ) * (1 - p)) y) := by
      refine (errExponent_flagged_le_of_le hdom).trans_eq ?_
      exact errExponent_flagged_of_tendsto p hp0 hp1 (fun n => ⌈(n : ℝ) * y⌉₊) hy0.le hy1
        (tendsto_ceil_mul_div hy0.le)
    exact not_lt_of_ge (hschedule.le_errExponent.trans hexp) (h y hy0.le hyc)

/-! ## The upper bound below the maximal exponent -/

private lemma reliabilityRate_flagged_le_of_pos (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {g : ℝ} (hg0 : 0 < g)
    (hg1 : g < -Real.log ((p : ℝ) * (1 - p))) :
    reliabilityRate (flaggedQutritState p) (ENNReal.ofReal g) ≤
      ENNReal.ofReal (rateFunctionInv ((p : ℝ) * (1 - p)) g) := by
  have hv0 : 0 < (p : ℝ) * (1 - p) := flaggedVar_pos hp0 hp1
  have hv2 : (p : ℝ) * (1 - p) < 1 / 2 := flaggedVar_lt_half hp0 hp1
  let β : ℝ := rateFunctionInv ((p : ℝ) * (1 - p)) g
  have hmem : β ∈ Set.Icc (0 : ℝ) 1 := rateFunctionInv_mem hv0 hv2 hg0.le
  have hβg : rateFunction ((p : ℝ) * (1 - p)) β = g :=
    rateFunction_rateFunctionInv hv0 hv2 hg0.le hg1.le
  have hβpos : 0 < β := by
    rcases eq_or_lt_of_le hmem.1 with h0 | hpos
    · exfalso
      rw [← h0, rateFunction_zero hv0.le] at hβg
      linarith
    · exact hpos
  have hβ1 : β < 1 := by
    rcases eq_or_lt_of_le hmem.2 with h1 | hlt
    · exfalso
      rw [h1, rateFunction_one_aux hv0 hv2] at hβg
      linarith
    · exact hlt
  let b : ℕ → ℕ := fun n => ⌈(n : ℝ) * β⌉₊
  have hb : Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)) atTop (𝓝 β) :=
    tendsto_ceil_mul_div hβpos.le
  have hsq : Tendsto (fun n : ℕ => (b n : ℝ) / √(n : ℝ)) atTop atTop :=
    tendsto_ceil_mul_div_sqrt hβpos
  have hzero : Tendsto (fun n => iidOperationalError n (b n) (flaggedQutritState p)) atTop (𝓝 0) :=
    (tendsto_iidOperationalError_flagged_zero_iff p hp0 hp1 b).mpr hsq
  have hexp : errExponent (fun n => iidOperationalError n (b n) (flaggedQutritState p)) =
      ENNReal.ofReal g := by
    rw [errExponent_flagged_of_tendsto p hp0 hp1 b hβpos.le hβ1 hb, hβg]
  have hadm : ReliabilityAdmissible (flaggedQutritState p) (ENNReal.ofReal g) b :=
    reliabilityAdmissible_of hzero (le_of_eq hexp.symm)
  refine (reliabilityRate_le_of_admissible hadm).trans_eq ?_
  exact (tendsto_budgetRate_of_tendsto hb).limsup_eq

/-! ## I1–I3 -/

/-- I1: below the maximal exponent, the reliability rate is the inverse rate. -/
theorem reliabilityRate_flaggedQutritState_of_lt (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {g : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g < -Real.log ((p : ℝ) * (1 - p))) :
    reliabilityRate (flaggedQutritState p) (ENNReal.ofReal g) =
      ENNReal.ofReal (rateFunctionInv ((p : ℝ) * (1 - p)) g) := by
  have hv0 : 0 < (p : ℝ) * (1 - p) := flaggedVar_pos hp0 hp1
  have hv2 : (p : ℝ) * (1 - p) < 1 / 2 := flaggedVar_lt_half hp0 hp1
  have hmem : rateFunctionInv ((p : ℝ) * (1 - p)) g ∈ Set.Icc (0 : ℝ) 1 :=
    rateFunctionInv_mem hv0 hv2 hg0
  have hβg : rateFunction ((p : ℝ) * (1 - p)) (rateFunctionInv ((p : ℝ) * (1 - p)) g) = g :=
    rateFunction_rateFunctionInv hv0 hv2 hg0 hg1.le
  apply le_antisymm
  · rcases eq_or_lt_of_le hg0 with rfl | hgpos
    · have hinv : rateFunctionInv ((p : ℝ) * (1 - p)) 0 = 0 := by
        have h := rateFunctionInv_rateFunction hv0 hv2 (β := 0) le_rfl zero_le_one
        rwa [rateFunction_zero hv0.le] at h
      rw [hinv, ENNReal.ofReal_zero]
      by_contra hne
      have hpos : 0 < reliabilityRate (flaggedQutritState p) 0 := lt_of_not_ge hne
      obtain ⟨r, _, hrpos, hrlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hpos
      have hr : 0 < r := ENNReal.ofReal_pos.mp hrpos
      let y : ℝ := min (r / 2) (1 / 2)
      have hy0 : 0 < y := lt_min (half_pos hr) (by norm_num)
      have hy1 : y < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hgy0 : 0 < rateFunction ((p : ℝ) * (1 - p)) y := by
        have h := rateFunction_lt_aux hv0 hv2 (β := 0) (γ := y) le_rfl hy0 hy1.le
        rwa [rateFunction_zero hv0.le] at h
      have hgy1 : rateFunction ((p : ℝ) * (1 - p)) y < -Real.log ((p : ℝ) * (1 - p)) := by
        have h := rateFunction_lt_aux hv0 hv2 hy0.le hy1 le_rfl
        rwa [rateFunction_one_aux hv0 hv2] at h
      have hle1 : reliabilityRate (flaggedQutritState p) 0 ≤
          reliabilityRate (flaggedQutritState p)
            (ENNReal.ofReal (rateFunction ((p : ℝ) * (1 - p)) y)) :=
        reliabilityRate_mono zero_le
      have hle2 := reliabilityRate_flagged_le_of_pos p hp0 hp1 hgy0 hgy1
      have hinv' : rateFunctionInv ((p : ℝ) * (1 - p)) (rateFunction ((p : ℝ) * (1 - p)) y) = y :=
        rateFunctionInv_rateFunction hv0 hv2 hy0.le hy1.le
      rw [hinv'] at hle2
      have hle3 : ENNReal.ofReal y ≤ ENNReal.ofReal r :=
        ENNReal.ofReal_le_ofReal (by have : y ≤ r / 2 := min_le_left _ _; linarith)
      exact not_lt_of_ge (hle1.trans (hle2.trans hle3)) hrlt
    · exact reliabilityRate_flagged_le_of_pos p hp0 hp1 hgpos hg1
  · rcases eq_or_lt_of_le hg0 with rfl | hgpos
    · have hinv : rateFunctionInv ((p : ℝ) * (1 - p)) 0 = 0 := by
        have h := rateFunctionInv_rateFunction hv0 hv2 (β := 0) le_rfl zero_le_one
        rwa [rateFunction_zero hv0.le] at h
      rw [hinv, ENNReal.ofReal_zero]
      exact zero_le
    · apply le_reliabilityRate_flagged_of_forall p hp0 hp1 hmem.1 hmem.2
      intro y hy0 hyc
      have hlt : rateFunction ((p : ℝ) * (1 - p)) y <
          rateFunction ((p : ℝ) * (1 - p)) (rateFunctionInv ((p : ℝ) * (1 - p)) g) :=
        rateFunction_lt_aux hv0 hv2 hy0 hyc hmem.2
      rw [hβg] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hgpos).mpr hlt

/-- I2: at or above the maximal exponent (including `⊤`), the reliability rate
is one. -/
theorem reliabilityRate_flaggedQutritState_of_ge (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (γ : ℝ≥0∞)
    (hγ : ENNReal.ofReal (-Real.log ((p : ℝ) * (1 - p))) ≤ γ) :
    reliabilityRate (flaggedQutritState p) γ = 1 := by
  have hv0 : 0 < (p : ℝ) * (1 - p) := flaggedVar_pos hp0 hp1
  have hv2 : (p : ℝ) * (1 - p) < 1 / 2 := flaggedVar_lt_half hp0 hp1
  apply le_antisymm
  · have hzero : ∀ᶠ n in atTop, iidOperationalError n n (flaggedQutritState p) = 0 :=
      Eventually.of_forall fun n =>
        (iidOperationalError_flagged_eq_zero_iff p hp0 hp1 n n).mpr le_rfl
    have hadm : ReliabilityAdmissible (flaggedQutritState p) γ (fun n => n) :=
      reliabilityAdmissible_of_eventually_zero hzero
    refine (reliabilityRate_le_of_admissible hadm).trans_eq ?_
    have h1 : budgetRate (fun n : ℕ => n) =ᶠ[atTop] fun _ => (1 : ℝ≥0∞) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnreal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [budgetRate_eq_ofReal_div (fun m : ℕ => m) hn, div_self hnreal.ne',
        ENNReal.ofReal_one]
    rw [limsup_congr h1]
    exact limsup_const (1 : ℝ≥0∞)
  · rw [← ENNReal.ofReal_one]
    apply le_reliabilityRate_flagged_of_forall p hp0 hp1 zero_le_one le_rfl
    intro y hy0 hy1
    have hlt : rateFunction ((p : ℝ) * (1 - p)) y < rateFunction ((p : ℝ) * (1 - p)) 1 :=
      rateFunction_lt_aux hv0 hv2 hy0 hy1 le_rfl
    rw [rateFunction_one_aux hv0 hv2] at hlt
    have hM : 0 < -Real.log ((p : ℝ) * (1 - p)) :=
      neg_pos.mpr (Real.log_neg hv0 (hv2.trans (by norm_num)))
    exact ((ENNReal.ofReal_lt_ofReal_iff hM).mpr hlt).trans_le hγ

/-- I3: the paper's base-two form. The exponent argument is converted to the
natural-log exponent used by `errExponent`. -/
theorem reliabilityRate_flaggedQutritState_baseTwo (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (γ : ℝ≥0∞) :
    reliabilityRate (flaggedQutritState p) (γ * ENNReal.ofReal (Real.log 2)) =
      if γ < ENNReal.ofReal (-Real.log ((p : ℝ) * (1 - p)) / Real.log 2) then
        ENNReal.ofReal (rateFunction2Inv ((p : ℝ) * (1 - p)) γ.toReal)
      else 1 := by
  have hv0 : 0 < (p : ℝ) * (1 - p) := flaggedVar_pos hp0 hp1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM : 0 < -Real.log ((p : ℝ) * (1 - p)) :=
    neg_pos.mpr (Real.log_neg hv0 ((flaggedVar_lt_half hp0 hp1).trans (by norm_num)))
  by_cases h : γ < ENNReal.ofReal (-Real.log ((p : ℝ) * (1 - p)) / Real.log 2)
  · rw [ite_eq_left h]
    have hγtop : γ ≠ ⊤ := ne_of_lt (lt_of_lt_of_le h le_top)
    have hγeq : γ = ENNReal.ofReal γ.toReal := (ENNReal.ofReal_toReal hγtop).symm
    have hlt : γ.toReal < -Real.log ((p : ℝ) * (1 - p)) / Real.log 2 := by
      have h1 : ENNReal.ofReal γ.toReal <
          ENNReal.ofReal (-Real.log ((p : ℝ) * (1 - p)) / Real.log 2) := by
        rw [ENNReal.ofReal_toReal hγtop]
        exact h
      exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hM hlog2)).mp h1
    have hg1 : γ.toReal * Real.log 2 < -Real.log ((p : ℝ) * (1 - p)) :=
      (lt_div_iff₀ hlog2).mp hlt
    have hg0 : 0 ≤ γ.toReal * Real.log 2 := mul_nonneg ENNReal.toReal_nonneg hlog2.le
    have hlhs : γ * ENNReal.ofReal (Real.log 2) =
        ENNReal.ofReal (γ.toReal * Real.log 2) := by
      calc γ * ENNReal.ofReal (Real.log 2)
          = ENNReal.ofReal γ.toReal * ENNReal.ofReal (Real.log 2) := by rw [← hγeq]
        _ = ENNReal.ofReal (γ.toReal * Real.log 2) :=
            (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
    rw [hlhs, rateFunction2Inv]
    exact reliabilityRate_flaggedQutritState_of_lt p hp0 hp1 hg0 hg1
  · rw [ite_eq_right h]
    have h1 : ENNReal.ofReal (-Real.log ((p : ℝ) * (1 - p)) / Real.log 2) ≤ γ := not_lt.mp h
    refine reliabilityRate_flaggedQutritState_of_ge p hp0 hp1 _ ?_
    have h2 : ENNReal.ofReal (-Real.log ((p : ℝ) * (1 - p))) =
        ENNReal.ofReal (-Real.log ((p : ℝ) * (1 - p)) / Real.log 2) *
          ENNReal.ofReal (Real.log 2) := by
      rw [← ENNReal.ofReal_mul (div_nonneg hM.le hlog2.le)]
      congr 1
      field_simp [hlog2.ne']
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 zero_le

end

end Decoupling.LOCC
