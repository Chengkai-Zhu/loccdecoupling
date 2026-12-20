import Decoupling.Probability.DeviationHypotheses

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-! ## Generic deviation principles under explicit hypotheses -/

/-- Transfer a convergent eventual lower bound to a real `liminf`. -/
private lemma le_liminf_of_tendsto_lower {f g : ℕ → ℝ} {a C : ℝ}
    (hg : Tendsto g atTop (𝓝 a)) (hfg : ∀ᶠ n in atTop, g n ≤ f n)
    (hupper : ∀ᶠ n in atTop, f n ≤ C) : a ≤ Filter.liminf f atTop := by
  rw [← hg.liminf_eq]
  exact liminf_le_liminf hfg hg.isBoundedUnder_ge
    (isCoboundedUnder_ge_of_eventually_le atTop hupper)

/-- Transfer a convergent eventual upper bound to a real `limsup`. -/
private lemma limsup_le_of_tendsto_upper {f g : ℕ → ℝ} {a C : ℝ}
    (hg : Tendsto g atTop (𝓝 a)) (hfg : ∀ᶠ n in atTop, f n ≤ g n)
    (hlower : ∀ᶠ n in atTop, C ≤ f n) : Filter.limsup f atTop ≤ a := by
  rw [← hg.limsup_eq]
  exact limsup_le_limsup hfg (isCoboundedUnder_le_of_eventually_le atTop hlower)
    hg.isBoundedUnder_le

/-- A ratio converging to a limit below one eventually has natural numerator at
most its denominator. -/
private lemma eventually_le_of_tendsto_div_lt_one {b : ℕ → ℕ} {β : ℝ}
    (hb : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 β)) (hβ1 : β < 1) :
    ∀ᶠ n in atTop, b n ≤ n := by
  have hlt : ∀ᶠ n in atTop, (b n : ℝ) / n < 1 := (tendsto_order.1 hb).2 1 hβ1
  filter_upwards [hlt, eventually_ge_atTop 1] with n hbn hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb_lt : (b n : ℝ) < n := (div_lt_one hnR).mp hbn
  exact_mod_cast hb_lt.le

/-- Logarithmic form of the fixed-tilt Markov bound. -/
private lemma markov_neg_log_div_lower {p : ℝ} {n : ℕ} (hn : 0 < n)
    {t b : ℝ} (ht : 0 ≤ t)
    (hmgf : ∀ s, flagSampleMGF p s = rateMGF (p * (1 - p)) s)
    (hmarkov : ∀ (m : ℕ) {s : ℝ}, 0 ≤ s → ∀ c : ℝ,
      flagProb p m (fun ω => c ≤ flagBlockSum ω) ≤
        Real.exp (-s * c) * (flagSampleMGF p s) ^ m)
    (hP : 0 < flagProb p n (fun ω => b ≤ flagBlockSum ω)) :
    t * (b / n) - ratePsi (p * (1 - p)) t ≤
      -Real.log (flagProb p n (fun ω => b ≤ flagBlockSum ω)) / n := by
  have hbound := hmarkov n ht b
  have hRpos : 0 < Real.exp (-t * b) * (flagSampleMGF p t) ^ n := hP.trans_le hbound
  have hpowpos : 0 < (flagSampleMGF p t) ^ n :=
    pos_of_mul_pos_right hRpos (Real.exp_nonneg _)
  have hlog : Real.log (flagProb p n (fun ω => b ≤ flagBlockSum ω)) ≤
      -t * b + (n : ℝ) * ratePsi (p * (1 - p)) t := by
    calc
      Real.log (flagProb p n (fun ω => b ≤ flagBlockSum ω)) ≤
          Real.log (Real.exp (-t * b) * (flagSampleMGF p t) ^ n) :=
        Real.log_le_log hP hbound
      _ = Real.log (Real.exp (-t * b)) + Real.log ((flagSampleMGF p t) ^ n) :=
        Real.log_mul (Real.exp_ne_zero _) hpowpos.ne'
      _ = -t * b + (n : ℝ) * ratePsi (p * (1 - p)) t := by
        rw [Real.log_exp, Real.log_pow, hmgf]
        rfl
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (le_div_iff₀ hnR).mpr
  have hid : (t * (b / (n : ℝ)) - ratePsi (p * (1 - p)) t) * (n : ℝ) =
      t * b - (n : ℝ) * ratePsi (p * (1 - p)) t := by
    field_simp
  rw [hid]
  linarith

/-- The block sum takes integer values. -/
private lemma flagBlockSum_is_int {n : ℕ} (ω : FlagBlock n) :
    ∃ k : ℤ, flagBlockSum ω = (k : ℝ) := by
  let K : ℤ := ∑ i, ((if ω i 1 then (1 : ℤ) else 0) - (if ω i 0 then (1 : ℤ) else 0))
  refine ⟨K, ?_⟩
  dsimp [K]
  simp only [flagBlockSum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h0 : ω i 0 <;> by_cases h1 : ω i 1 <;>
    simp [flagSampleValue, h0, h1]

/-- Exact two-sided bands for integer sums. The non-strict lower endpoint is
shifted by one lattice point. -/
private lemma integer_band {n : ℕ} (hn : 0 < n) (k S : ℤ) (y : ℝ) :
    ((n : ℝ) * (((k + 1 : ℤ) : ℝ) / n) ≤ (S : ℝ) ∧
        (S : ℝ) < (n : ℝ) * (2 * y - (k : ℝ) / n)) ↔
      |(S : ℝ) - (n : ℝ) * y| < (n : ℝ) * y - (k : ℝ) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
  have hlower : (n : ℝ) * (((k + 1 : ℤ) : ℝ) / n) = ((k + 1 : ℤ) : ℝ) := by
    field_simp
  have hupper : (n : ℝ) * (2 * y - (k : ℝ) / n) = 2 * (n : ℝ) * y - (k : ℝ) := by
    field_simp
  rw [hlower, hupper]
  push_cast
  constructor
  · rintro ⟨hkl, hu⟩
    have hkS_int : k + 1 ≤ S := by exact_mod_cast hkl
    have hkS : (k : ℝ) < (S : ℝ) := by
      exact_mod_cast (Int.lt_iff_add_one_le.mpr hkS_int)
    rw [abs_lt]
    constructor <;> nlinarith
  · intro h
    have hkS : (k : ℝ) < (S : ℝ) := by
      have h' := (abs_lt.mp h).1
      nlinarith
    have hkS_int : k < S := by exact_mod_cast hkS
    have hkl_int : k + 1 ≤ S := Int.lt_iff_add_one_le.mp hkS_int
    have hkl : (k : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast hkl_int
    refine ⟨hkl, ?_⟩
    have h' := (abs_lt.mp h).2
    nlinarith

/-- Positivity of the rate MGF for `0 < p < 1`. -/
private lemma rateMGF_pos' {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ) :
    0 < rateMGF (p * (1 - p)) t := by
  have hv : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hexp : (2 : ℝ) ≤ Real.exp t + Real.exp (-t) := by
    nlinarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
  unfold rateMGF
  nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hexp)]

/-- The integer floor of `n * c`, divided by `n`, converges to `c`. -/
private lemma tendsto_floor_mul_div (c : ℝ) :
    Tendsto (fun n : ℕ => ((⌊(n : ℝ) * c⌋ : ℤ) : ℝ) / n) atTop (𝓝 c) := by
  have hlo : Tendsto (fun n : ℕ => c - 1 / (n : ℝ)) atTop (𝓝 c) := by
    have hc : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
    simpa using hc.sub tendsto_one_div_atTop_nhds_zero_nat
  have hhi : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hfloor := Int.lt_floor_add_one ((n : ℝ) * c)
    apply (le_div_iff₀ hnR).mpr
    have hid : (c - 1 / (n : ℝ)) * (n : ℝ) = c * n - 1 := by
      field_simp
    rw [hid]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply (div_le_iff₀ hnR).mpr
    simpa only [mul_comm] using Int.floor_le ((n : ℝ) * c)

/-- Logarithmic form of a change-of-measure lower bound when the tilted band
has probability at least one half. -/
private lemma tilt_neg_log_div_upper {p : ℝ} {n : ℕ} (hn : 0 < n)
    (hp0 : 0 < p) (hp1 : p < 1) {t u : ℝ} (A : FlagBlock n → Prop)
    [DecidablePred A]
    (hmgf : ∀ s, flagSampleMGF p s = rateMGF (p * (1 - p)) s)
    {P : ℝ} (_hP : 0 < P)
    (hQ : (1 / 2 : ℝ) ≤ flagTiltProb p n t A)
    (hbound : (flagSampleMGF p t) ^ n * Real.exp (-t * n * u) *
      flagTiltProb p n t A ≤ P) :
    -Real.log P / (n : ℝ) ≤
      t * u - ratePsi (p * (1 - p)) t + Real.log 2 / (n : ℝ) := by
  have hM : 0 < flagSampleMGF p t := by
    rw [hmgf]
    exact rateMGF_pos' hp0 hp1 t
  have hQpos : 0 < flagTiltProb p n t A := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hQ
  have hfac : 0 ≤ (flagSampleMGF p t) ^ n * Real.exp (-t * n * u) := by positivity
  have hhalf : (flagSampleMGF p t) ^ n * Real.exp (-t * n * u) * (1 / 2 : ℝ) ≤ P :=
    (mul_le_mul_of_nonneg_left hQ hfac).trans hbound
  have hRpos : 0 < (flagSampleMGF p t) ^ n * Real.exp (-t * n * u) * (1 / 2 : ℝ) := by
    positivity
  have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlog : (n : ℝ) * ratePsi (p * (1 - p)) t - t * n * u - Real.log 2 ≤
      Real.log P := by
    have hle : Real.log ((flagSampleMGF p t) ^ n * Real.exp (-t * n * u) *
        (1 / 2 : ℝ)) ≤ Real.log P := Real.log_le_log hRpos hhalf
    calc
      (n : ℝ) * ratePsi (p * (1 - p)) t - t * n * u - Real.log 2 =
          Real.log ((flagSampleMGF p t) ^ n * Real.exp (-t * n * u) * (1 / 2 : ℝ)) := by
        rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ hM.ne') (Real.exp_ne_zero _))
          (by norm_num : (1 / 2 : ℝ) ≠ 0),
          Real.log_mul (pow_ne_zero _ hM.ne') (Real.exp_ne_zero _),
          Real.log_pow, Real.log_exp, hloghalf, hmgf]
        change (n : ℝ) * Real.log (rateMGF (p * (1 - p)) t) - t * n * u - Real.log 2 =
          (n : ℝ) * Real.log (rateMGF (p * (1 - p)) t) +
            (-t * (n : ℝ) * u) + -Real.log 2
        ring
      _ ≤ Real.log P := hle
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ hnR).mpr
  have hid : (t * u - ratePsi (p * (1 - p)) t + Real.log 2 / (n : ℝ)) * (n : ℝ) =
      t * u * n - ratePsi (p * (1 - p)) t * n + Real.log 2 := by
    field_simp
  rw [hid]
  linarith

/-- Bound a Chebyshev error when the variance numerator is nonnegative. -/
private lemma cheb_error_le {S δ a n : ℝ} (hS : 0 ≤ S) (hn : 0 < n)
    (hδ : 0 < δ) (ha : n * δ ≤ a) :
    n * S / a ^ 2 ≤ (S / δ ^ 2) * (1 / n) := by
  have ha_pos : 0 < a := (mul_pos hn hδ).trans_le ha
  have hden : (n * δ) ^ 2 ≤ a ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (add_nonneg ha_pos.le (mul_nonneg hn.le hδ.le))]
  have hnum : 0 ≤ n * S := mul_nonneg hn.le hS
  calc
    n * S / a ^ 2 ≤ n * S / (n * δ) ^ 2 := by
      exact div_le_div_of_nonneg_left hnum (sq_pos_of_pos (mul_pos hn hδ)) hden
    _ = (S / δ ^ 2) * (1 / n) := by
      field_simp

/-- A fixed tilt gives a large-deviation limsup bound with a small two-sided
band around its mean. -/
private lemma limsup_le_of_fixed_tilt (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hpos : ∀ {n t : ℕ}, t ≤ n → 0 < flagProb p n (fun ω => (t : ℝ) ≤ flagBlockSum ω))
    (hmgf : ∀ t, flagSampleMGF p t = rateMGF (p * (1 - p)) t)
    (hchange : ∀ (n : ℕ) {t l u : ℝ}, 0 ≤ t → 0 ≤ l → 0 ≤ u →
      (flagSampleMGF p t) ^ n * Real.exp (-t * n * u) *
          flagTiltProb p n t (fun ω => n * l ≤ flagBlockSum ω ∧ flagBlockSum ω < n * u) ≤
        flagProb p n (fun ω => n * l ≤ flagBlockSum ω ∧ flagBlockSum ω < n * u))
    (hpmono : ∀ (n : ℕ) (A B : FlagBlock n → Prop) [DecidablePred A] [DecidablePred B],
      (∀ ω, A ω → B ω) → flagProb p n A ≤ flagProb p n B)
    (hband : ∀ (n : ℕ) (t : ℝ) {a : ℝ}, 0 < a →
      1 - (n : ℝ) * ratePsiSecond (p * (1 - p)) t / a ^ 2 ≤
        flagTiltProb p n t (fun ω => |flagBlockSum ω - n * ratePsiDeriv (p * (1 - p)) t| < a))
    (b : ℕ → ℕ) {β : ℝ} (hβ1 : β < 1)
    (hb : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 β))
    (hlower : ∃ C : ℝ, ∀ᶠ n in atTop,
      C ≤ -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / (n : ℝ))
    {t y δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (hc : 0 < y - δ) (hβc : β < y - δ)
    (hmean : ratePsiDeriv (p * (1 - p)) t = y) :
    Filter.limsup (fun n => -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / (n : ℝ)) atTop ≤
      t * (y + δ) - ratePsi (p * (1 - p)) t := by
  let k : ℕ → ℤ := fun n => ⌊(n : ℝ) * (y - δ)⌋
  let l : ℕ → ℝ := fun n => ((k n + 1 : ℤ) : ℝ) / n
  let u : ℕ → ℝ := fun n => 2 * y - (k n : ℝ) / n
  let a : ℕ → ℝ := fun n => (n : ℝ) * y - k n
  let A : (n : ℕ) → FlagBlock n → Prop := fun n ω =>
    (n : ℝ) * l n ≤ flagBlockSum ω ∧ flagBlockSum ω < (n : ℝ) * u n
  have hk_upper (n : ℕ) : (k n : ℝ) ≤ (n : ℝ) * (y - δ) := Int.floor_le _
  have hk_lower (n : ℕ) : (n : ℝ) * (y - δ) < (k n : ℝ) + 1 := Int.lt_floor_add_one _
  have hl_gt (n : ℕ) (hn : 0 < n) : y - δ < l n := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    dsimp [l]
    apply (lt_div_iff₀ hnR).mpr
    simpa only [Int.cast_add, Int.cast_one, mul_comm] using hk_lower n
  have hl_pos (n : ℕ) (hn : 0 < n) : 0 < l n := hc.trans (hl_gt n hn)
  have hk_div_le (n : ℕ) (hn : 0 < n) : (k n : ℝ) / n ≤ y - δ := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    apply (div_le_iff₀ hnR).mpr
    simpa only [mul_comm] using hk_upper n
  have ha_lower (n : ℕ) : (n : ℝ) * δ ≤ a n := by
    dsimp [a]
    have h := hk_upper n
    nlinarith
  have ha_pos (n : ℕ) (hn : 0 < n) : 0 < a n := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (mul_pos hnR hδ).trans_le (ha_lower n)
  have hy : 0 < y := by linarith
  have hu_pos (n : ℕ) (hn : 0 < n) : 0 < u n := by
    have h := hk_div_le n hn
    dsimp [u]
    nlinarith
  have hA (n : ℕ) (hn : 0 < n) :
      (fun ω => |flagBlockSum ω - (n : ℝ) * ratePsiDeriv (p * (1 - p)) t| < a n) = A n := by
    funext ω
    apply propext
    obtain ⟨S, hS⟩ := flagBlockSum_is_int ω
    dsimp [A, a, l, u]
    rw [hmean, hS]
    exact (integer_band hn (k n) S y).symm
  have hraw (n : ℕ) (hn : 0 < n) :
      1 - (n : ℝ) * ratePsiSecond (p * (1 - p)) t / (a n) ^ 2 ≤
        flagTiltProb p n t (A n) := by
    have h := hband n t (ha_pos n hn)
    simpa only [hA n hn] using h
  have hq : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ flagTiltProb p n t (A n) := by
    by_cases hS : 0 ≤ ratePsiSecond (p * (1 - p)) t
    · have herr0 : Tendsto (fun n : ℕ =>
          (ratePsiSecond (p * (1 - p)) t / δ ^ 2) * (1 / (n : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
          (ratePsiSecond (p * (1 - p)) t / δ ^ 2)
      have herrsmall : ∀ᶠ (n : ℕ) in atTop,
          (ratePsiSecond (p * (1 - p)) t / δ ^ 2) * (1 / (n : ℝ)) < 1 / 2 :=
        (tendsto_order.1 herr0).2 _ (by norm_num)
      filter_upwards [herrsmall, eventually_ge_atTop 1] with n herr hn
      have hn' : 0 < n := by omega
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
      have he := cheb_error_le hS hnR hδ (ha_lower n)
      have hh := hraw n hn'
      linarith
    · have hS' : ratePsiSecond (p * (1 - p)) t < 0 := lt_of_not_ge hS
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : 0 < n := by omega
      have hnum : (n : ℝ) * ratePsiSecond (p * (1 - p)) t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hS'.le
      have he : (n : ℝ) * ratePsiSecond (p * (1 - p)) t / (a n) ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
      have hh := hraw n hn'
      linarith
  have hklim : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 (y - δ)) := by
    simpa only [k] using tendsto_floor_mul_div (y - δ)
  have hu_lim : Tendsto u atTop (𝓝 (y + δ)) := by
    have hc2 : Tendsto (fun _ : ℕ => 2 * y) atTop (𝓝 (2 * y)) := tendsto_const_nhds
    have hh := hc2.sub hklim
    have heq : 2 * y - (y - δ) = y + δ := by ring
    rw [← heq]
    exact hh
  have hloglim : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.log 2)
  have hg : Tendsto (fun n => t * u n - ratePsi (p * (1 - p)) t + Real.log 2 / (n : ℝ))
      atTop (𝓝 (t * (y + δ) - ratePsi (p * (1 - p)) t)) := by
    simpa using ((hu_lim.const_mul t).sub_const (ratePsi (p * (1 - p)) t)).add hloglim
  have hb_le : ∀ᶠ n in atTop, b n ≤ n := eventually_le_of_tendsto_div_lt_one hb hβ1
  have hbc : ∀ᶠ n in atTop, (b n : ℝ) / n ≤ y - δ :=
    (tendsto_order.1 hb).2 _ hβc |>.mono fun _ h => h.le
  rcases hlower with ⟨C, hC⟩
  apply limsup_le_of_tendsto_upper hg _ hC
  filter_upwards [hb_le, hbc, hq, eventually_ge_atTop 1] with n hbn hbcn hqn hn
  have hn' : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hsub : ∀ ω, A n ω → (b n : ℝ) ≤ flagBlockSum ω := by
    rintro ω ⟨hl, hu⟩
    change (n : ℝ) * l n ≤ flagBlockSum ω at hl
    have hbmul : (b n : ℝ) ≤ (y - δ) * n := (div_le_iff₀ hnR).mp hbcn
    have hcl : (y - δ) * n < l n * n := mul_lt_mul_of_pos_right (hl_gt n hn') hnR
    nlinarith
  have hbound := (hchange n (t := t) (l := l n) (u := u n) ht.le
    (hl_pos n hn').le (hu_pos n hn').le).trans (hpmono n (A n) _ hsub)
  exact tilt_neg_log_div_upper hn' hp0 hp1 (A n) hmgf (hpos hbn) hqn hbound

/-- Algebraic form of the normalized moderate-deviation Markov bound. -/
private lemma md_markov_identity {v B N T psi r : ℝ}
    (hv : v ≠ 0) (hB : B ≠ 0) (hN : N ≠ 0) (_hT : T ≠ 0)
    (hTdef : T = (B / N) / (2 * v))
    (hr : r = (psi - v * T ^ 2) / T ^ 2) :
    (T * (B / N) - psi) / (B ^ 2 / (4 * v * N ^ 2)) = 1 - r / v := by
  rw [hTdef] at hr ⊢
  rw [hr]
  field_simp
  ring

/-- Algebraic form of the normalized moderate-deviation tilt bound. -/
private lemma md_tilt_identity {v B N T U psi r L : ℝ}
    (hv : v ≠ 0) (hB : B ≠ 0) (hN : N ≠ 0) (hT : T ≠ 0)
    (hr : r = (psi - v * T ^ 2) / T ^ 2) :
    (T * U - psi + L / N) / (B ^ 2 / (4 * v * N ^ 2)) =
      4 * v * (T / (B / N)) * (U / (B / N)) - 4 * v ^ 2 * (T / (B / N)) ^ 2 -
        4 * v * r * (T / (B / N)) ^ 2 + 4 * v * L / (B ^ 2 / N) := by
  rw [hr]
  field_simp
  ring

/-- Moderate-deviation Chebyshev error, expressed using `B ^ 2 / N`. -/
private lemma md_cheb_error_le {S lam B N a : ℝ}
    (hS : 0 ≤ S) (hl : 0 < lam) (hB : 0 < B) (hN : 0 < N)
    (ha : lam * B / 4 ≤ a) :
    N * S / a ^ 2 ≤ (16 / lam ^ 2) * (S / (B ^ 2 / N)) := by
  let d : ℝ := (lam / 4) * (B / N)
  have hd : 0 < d := by dsimp [d]; positivity
  have hNd : N * d = lam * B / 4 := by
    dsimp [d]
    field_simp
  have hlead : N * d ≤ a := by rw [hNd]; exact ha
  have h := cheb_error_le hS hN hd hlead
  calc
    N * S / a ^ 2 ≤ (S / d ^ 2) * (1 / N) := h
    _ = (16 / lam ^ 2) * (S / (B ^ 2 / N)) := by
      dsimp [d]
      field_simp
      ring

/-- Moderate growth and `b n ≤ n` imply that the numerator itself tends to infinity. -/
private lemma tendsto_b_cast_atTop {b : ℕ → ℕ}
    (hb0 : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0))
    (hb2 : Tendsto (fun n => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n => (b n : ℝ)) atTop atTop := by
  have hb_le : ∀ᶠ n in atTop, b n ≤ n :=
    eventually_le_of_tendsto_div_lt_one hb0 (by norm_num)
  apply tendsto_atTop_mono' atTop _ hb2
  filter_upwards [hb_le, eventually_ge_atTop 1] with n hbn hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (div_le_iff₀ hnR).mpr
  have hbnR : (b n : ℝ) ≤ n := by exact_mod_cast hbn
  calc
    (b n : ℝ) ^ 2 = (b n : ℝ) * b n := by ring
    _ ≤ (b n : ℝ) * n := mul_le_mul_of_nonneg_left hbnR (Nat.cast_nonneg _)

/-- A fixed relative excess in the moderate-deviation tilt gives an explicit
limsup bound. -/
private lemma limsup_md_le_of_lambda (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hpos : ∀ {n t : ℕ}, t ≤ n → 0 < flagProb p n (fun ω => (t : ℝ) ≤ flagBlockSum ω))
    (hmgf : ∀ t, flagSampleMGF p t = rateMGF (p * (1 - p)) t)
    (hchange : ∀ (n : ℕ) {t l u : ℝ}, 0 ≤ t → 0 ≤ l → 0 ≤ u →
      (flagSampleMGF p t) ^ n * Real.exp (-t * n * u) *
          flagTiltProb p n t (fun ω => n * l ≤ flagBlockSum ω ∧ flagBlockSum ω < n * u) ≤
        flagProb p n (fun ω => n * l ≤ flagBlockSum ω ∧ flagBlockSum ω < n * u))
    (hpmono : ∀ (n : ℕ) (A B : FlagBlock n → Prop) [DecidablePred A] [DecidablePred B],
      (∀ ω, A ω → B ω) → flagProb p n A ≤ flagProb p n B)
    (hband : ∀ (n : ℕ) (t : ℝ) {a : ℝ}, 0 < a →
      1 - (n : ℝ) * ratePsiSecond (p * (1 - p)) t / a ^ 2 ≤
        flagTiltProb p n t (fun ω => |flagBlockSum ω - n * ratePsiDeriv (p * (1 - p)) t| < a))
    (hvar0 : Tendsto (ratePsiSecond (p * (1 - p))) (𝓝 0) (𝓝 (2 * p * (1 - p))))
    (hzero : Tendsto (fun t => (ratePsiDeriv (p * (1 - p)) t - 2 * p * (1 - p) * t) / t) (𝓝 0) (𝓝 0))
    (hpsi : Tendsto (fun t => (ratePsi (p * (1 - p)) t - p * (1 - p) * t ^ 2) / t ^ 2) (𝓝 0) (𝓝 0))
    (b : ℕ → ℕ) (hb0 : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0))
    (hb2 : Tendsto (fun n => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop)
    (hlower : ∃ C : ℝ, ∀ᶠ n in atTop,
      C ≤ -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
        ((b n : ℝ) ^ 2 / (4 * p * (1 - p) * (n : ℝ))))
    {lam : ℝ} (hl : 0 < lam) :
    Filter.limsup (fun n => -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
      ((b n : ℝ) ^ 2 / (4 * p * (1 - p) * (n : ℝ)))) atTop ≤
        4 * (p * (1 - p)) * ((1 + lam) / (2 * (p * (1 - p)))) * (1 + 5 * lam / 4) -
          4 * (p * (1 - p)) ^ 2 * ((1 + lam) / (2 * (p * (1 - p)))) ^ 2 := by
  have hv : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  let q : ℕ → ℝ := fun n => (b n : ℝ) / n
  let t : ℕ → ℝ := fun n => (1 + lam) * q n / (2 * (p * (1 - p)))
  let mu : ℕ → ℝ := fun n => ratePsiDeriv (p * (1 - p)) (t n)
  let d : ℕ → ℝ := fun n => (lam / 4) * q n
  let c : ℕ → ℝ := fun n => mu n - d n
  let k : ℕ → ℤ := fun n => ⌊(n : ℝ) * c n⌋
  let l : ℕ → ℝ := fun n => ((k n + 1 : ℤ) : ℝ) / n
  let u : ℕ → ℝ := fun n => 2 * mu n - (k n : ℝ) / n
  let a : ℕ → ℝ := fun n => (n : ℝ) * mu n - k n
  let e : ℕ → ℝ := fun n => c n - (k n : ℝ) / n
  let rz : ℕ → ℝ := fun n => (mu n - 2 * (p * (1 - p)) * t n) / t n
  let rp : ℕ → ℝ := fun n =>
    (ratePsi (p * (1 - p)) (t n) - p * (1 - p) * (t n) ^ 2) / (t n) ^ 2
  let s : ℕ → ℝ := fun n => (b n : ℝ) ^ 2 / n
  let A : (n : ℕ) → FlagBlock n → Prop := fun n ω =>
    (n : ℝ) * l n ≤ flagBlockSum ω ∧ flagBlockSum ω < (n : ℝ) * u n
  let g : ℕ → ℝ := fun n =>
    4 * (p * (1 - p)) * (t n / q n) * (u n / q n) -
      4 * (p * (1 - p)) ^ 2 * (t n / q n) ^ 2 -
      4 * (p * (1 - p)) * rp n * (t n / q n) ^ 2 +
      4 * (p * (1 - p)) * Real.log 2 / s n
  have hbpos : ∀ᶠ n in atTop, 0 < (b n : ℝ) ^ 2 / (n : ℝ) := by
    have hh := hb2.eventually (eventually_ge_atTop (1 : ℝ))
    filter_upwards [hh] with n hn
    linarith
  have hb_le : ∀ᶠ n in atTop, b n ≤ n :=
    eventually_le_of_tendsto_div_lt_one hb0 (by norm_num)
  have hbtop : Tendsto (fun n => (b n : ℝ)) atTop atTop := tendsto_b_cast_atTop hb0 hb2
  have hbinv : Tendsto (fun n => 1 / (b n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hbtop
  have htlim : Tendsto t atTop (𝓝 0) := by
    simpa only [t, q, mul_zero, zero_div] using (hb0.const_mul (1 + lam)).div_const (2 * (p * (1 - p)))
  have hSlim : Tendsto (fun n => ratePsiSecond (p * (1 - p)) (t n)) atTop
      (𝓝 (2 * (p * (1 - p)))) := by
    simpa only [Function.comp_def, mul_assoc] using hvar0.comp htlim
  have hrz0 : Tendsto rz atTop (𝓝 0) := by
    simpa only [rz, mu, Function.comp_def, mul_assoc] using hzero.comp htlim
  have hrp0 : Tendsto rp atTop (𝓝 0) := by
    simpa only [rp, Function.comp_def] using hpsi.comp htlim
  have htq_ev : ∀ᶠ n in atTop, t n / q n = (1 + lam) / (2 * (p * (1 - p))) := by
    filter_upwards [hbpos] with n hn
    have hq : q n ≠ 0 := by
      dsimp [q]
      by_contra h
      have hdiv := div_eq_zero_iff.mp h
      rcases hdiv with hB | hN
      · simp [hB] at hn
      · simp [hN] at hn
    dsimp [t]
    field_simp
  have htq : Tendsto (fun n => t n / q n) atTop
      (𝓝 ((1 + lam) / (2 * (p * (1 - p))))) := by
    exact (tendsto_congr' htq_ev).mpr tendsto_const_nhds
  have hmuq_ev : ∀ᶠ n in atTop,
      mu n / q n = (1 + lam) + rz n * ((1 + lam) / (2 * (p * (1 - p)))) := by
    filter_upwards [hbpos, htq_ev] with n hn htqn
    have hb' : 0 < b n := by
      by_contra h
      have hbz : b n = 0 := by omega
      simp [hbz] at hn
    have hn' : 0 < n := by
      by_contra h
      have hnz : n = 0 := by omega
      simp [hnz] at hn
    have hq : 0 < q n := by dsimp [q]; positivity
    have ht : t n ≠ 0 := by
      have : 0 < t n := by dsimp [t]; positivity
      exact this.ne'
    have hm : mu n = 2 * (p * (1 - p)) * t n + rz n * t n := by
      dsimp [rz]
      field_simp
      ring
    calc
      mu n / q n = (2 * (p * (1 - p)) + rz n) * (t n / q n) := by rw [hm]; ring
      _ = (2 * (p * (1 - p)) + rz n) * ((1 + lam) / (2 * (p * (1 - p)))) := by rw [htqn]
      _ = (1 + lam) + rz n * ((1 + lam) / (2 * (p * (1 - p)))) := by
        have hc0 : 2 * (p * (1 - p)) * ((1 + lam) / (2 * (p * (1 - p)))) = 1 + lam := by
          field_simp [hv.ne', hp0.ne', hp1.ne']
          exact div_self (sub_ne_zero.mpr hp1.ne')
        calc
          (2 * (p * (1 - p)) + rz n) * ((1 + lam) / (2 * (p * (1 - p)))) =
              2 * (p * (1 - p)) * ((1 + lam) / (2 * (p * (1 - p)))) +
                rz n * ((1 + lam) / (2 * (p * (1 - p)))) := by ring
          _ = _ := by rw [hc0]
  have hmuq : Tendsto (fun n => mu n / q n) atTop (𝓝 (1 + lam)) := by
    have hh := hrz0.const_mul ((1 + lam) / (2 * (p * (1 - p))))
    have hbase := (tendsto_const_nhds (x := (1 + lam))).add hh
    have hbase' : Tendsto (fun n => (1 + lam) +
        rz n * ((1 + lam) / (2 * (p * (1 - p))))) atTop (𝓝 (1 + lam)) := by
      simpa only [Pi.add_apply, mul_zero, zero_mul, add_zero, mul_comm] using hbase
    exact (tendsto_congr' hmuq_ev).mpr hbase'
  have hdq_ev : ∀ᶠ n in atTop, d n / q n = lam / 4 := by
    filter_upwards [hbpos] with n hn
    have hq : q n ≠ 0 := by
      dsimp [q]
      intro h
      rcases div_eq_zero_iff.mp h with hB | hN
      · simp [hB] at hn
      · simp [hN] at hn
    dsimp [d]
    field_simp
  have hdq : Tendsto (fun n => d n / q n) atTop (𝓝 (lam / 4)) :=
    (tendsto_congr' hdq_ev).mpr tendsto_const_nhds
  have hcq : Tendsto (fun n => c n / q n) atTop (𝓝 (1 + 3 * lam / 4)) := by
    have hh := hmuq.sub hdq
    have heq : (1 + lam) - lam / 4 = 1 + 3 * lam / 4 := by ring
    rw [← heq]
    apply hh.congr'
    filter_upwards with n
    dsimp [c]
    ring
  have hc_gt : ∀ᶠ n in atTop, q n < c n := by
    have hh : ∀ᶠ n in atTop, 1 < c n / q n := (tendsto_order.1 hcq).1 _ (by linarith)
    filter_upwards [hh, hbpos] with n hcn hn
    have hq : 0 < q n := by
      dsimp [q]
      have hb' : 0 < b n := by
        by_contra h
        have hbz : b n = 0 := by omega
        simp [hbz] at hn
      have hn' : 0 < n := by
        by_contra h
        have hnz : n = 0 := by omega
        simp [hnz] at hn
      positivity
    have := (lt_div_iff₀ hq).mp hcn
    nlinarith
  have hk_upper (n : ℕ) : (k n : ℝ) ≤ (n : ℝ) * c n := Int.floor_le _
  have hk_lower (n : ℕ) : (n : ℝ) * c n < (k n : ℝ) + 1 := Int.lt_floor_add_one _
  have hl_gt (n : ℕ) (hn : 0 < n) : c n < l n := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    dsimp [l]
    apply (lt_div_iff₀ hnR).mpr
    simpa only [Int.cast_add, Int.cast_one, mul_comm] using hk_lower n
  have ha_lower (n : ℕ) (hn : 0 < n) : lam * (b n : ℝ) / 4 ≤ a n := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have h := hk_upper n
    change (k n : ℝ) ≤ (n : ℝ) * (mu n - d n) at h
    have hid : (n : ℝ) * d n = lam * (b n : ℝ) / 4 := by
      dsimp [d, q]
      field_simp
    dsimp [a]
    nlinarith
  have he0 (n : ℕ) (hn : 0 < n) : 0 ≤ e n := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have h := hk_upper n
    dsimp [e]
    have hkdiv : (k n : ℝ) / n ≤ c n := (div_le_iff₀ hnR).mpr (by simpa [mul_comm] using h)
    linarith
  have he1 (n : ℕ) (hn : 0 < n) : e n < 1 / (n : ℝ) := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have h := hk_lower n
    dsimp [e]
    have hkdiv : c n < (k n : ℝ) / n + 1 / n := by
      have hh := (lt_div_iff₀ hnR).mpr
        (show c n * n < (k n : ℝ) + 1 by simpa [mul_comm] using h)
      calc
        c n < ((k n : ℝ) + 1) / n := hh
        _ = (k n : ℝ) / n + 1 / n := by field_simp
    linarith
  have heq0 : Tendsto (fun n => e n / q n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbinv
    · filter_upwards [hbpos] with n hn
      have hn' : 0 < n := by
        by_contra h
        have hnz : n = 0 := by omega
        simp [hnz] at hn
      have hb' : 0 < b n := by
        by_contra h
        have hbz : b n = 0 := by omega
        simp [hbz] at hn
      have hq : 0 < q n := by dsimp [q]; positivity
      exact div_nonneg (he0 n hn') hq.le
    · filter_upwards [hbpos] with n hn
      have hn' : 0 < n := by
        by_contra h
        have hnz : n = 0 := by omega
        simp [hnz] at hn
      have hb' : 0 < b n := by
        by_contra h
        have hbz : b n = 0 := by omega
        simp [hbz] at hn
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
      have hbR : 0 < (b n : ℝ) := by exact_mod_cast hb'
      have hq : 0 < q n := by dsimp [q]; positivity
      have he := (he1 n hn').le
      apply (div_le_iff₀ hq).mpr
      dsimp [q]
      have hid : (1 / (b n : ℝ)) * ((b n : ℝ) / n) = 1 / (n : ℝ) := by
        field_simp
      rw [hid]
      exact he
  have huq_ev : ∀ᶠ n in atTop, u n / q n = (mu n + d n) / q n + e n / q n := by
    filter_upwards with n
    have hu : u n = mu n + d n + e n := by
      dsimp [u, e, d, c]
      ring
    rw [hu]
    ring
  have huq : Tendsto (fun n => u n / q n) atTop (𝓝 (1 + 5 * lam / 4)) := by
    have hbase := (hmuq.add hdq).add heq0
    have hbase' : Tendsto (fun n => (mu n + d n) / q n + e n / q n) atTop
        (𝓝 (1 + 5 * lam / 4)) := by
      have heq : (1 + lam) + lam / 4 + 0 = 1 + 5 * lam / 4 := by ring
      rw [← heq]
      apply hbase.congr'
      filter_upwards with n
      ring
    exact (tendsto_congr' huq_ev).mpr hbase'
  have hA (n : ℕ) (hn : 0 < n) :
      (fun ω => |flagBlockSum ω - (n : ℝ) * ratePsiDeriv (p * (1 - p)) (t n)| < a n) = A n := by
    funext ω
    apply propext
    obtain ⟨S, hS⟩ := flagBlockSum_is_int ω
    dsimp [A, a, l, u]
    rw [hS]
    exact (integer_band hn (k n) S (mu n)).symm
  have hraw (n : ℕ) (hn : 0 < n) (hbn : 0 < (b n : ℝ) ^ 2 / (n : ℝ)) :
      1 - (n : ℝ) * ratePsiSecond (p * (1 - p)) (t n) / (a n) ^ 2 ≤
        flagTiltProb p n (t n) (A n) := by
    have hb' : 0 < b n := by
      by_contra h
      have hbz : b n = 0 := by omega
      simp [hbz] at hbn
    have hbR : 0 < (b n : ℝ) := by exact_mod_cast hb'
    have ha_pos : 0 < a n :=
      (div_pos (mul_pos hl hbR) (by norm_num)).trans_le (ha_lower n hn)
    have h := hband n (t n) ha_pos
    simpa only [hA n hn] using h
  have hqband : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ flagTiltProb p n (t n) (A n) := by
    have herr0 : Tendsto (fun n => (16 / lam ^ 2) *
        (ratePsiSecond (p * (1 - p)) (t n) / s n)) atTop (𝓝 0) := by
      have hh := hSlim.div_atTop hb2
      have hhh := hh.const_mul (16 / lam ^ 2)
      simpa only [s, mul_zero] using hhh
    have herrsmall : ∀ᶠ (n : ℕ) in atTop,
        (16 / lam ^ 2) * (ratePsiSecond (p * (1 - p)) (t n) / s n) < 1 / 2 :=
      (tendsto_order.1 herr0).2 _ (by norm_num)
    filter_upwards [herrsmall, hbpos] with n herr hbn
    have hn' : 0 < n := by
      by_contra h
      have hnz : n = 0 := by omega
      simp [hnz] at hbn
    have hb' : 0 < b n := by
      by_contra h
      have hbz : b n = 0 := by omega
      simp [hbz] at hbn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
    have hbR : 0 < (b n : ℝ) := by exact_mod_cast hb'
    have hh := hraw n hn' hbn
    by_cases hS : 0 ≤ ratePsiSecond (p * (1 - p)) (t n)
    · have he := md_cheb_error_le hS hl hbR hnR (ha_lower n hn')
      have he' : (n : ℝ) * ratePsiSecond (p * (1 - p)) (t n) / (a n) ^ 2 ≤
          (16 / lam ^ 2) * (ratePsiSecond (p * (1 - p)) (t n) / s n) := by
        simpa only [s] using he
      linarith
    · have hS' : ratePsiSecond (p * (1 - p)) (t n) < 0 := lt_of_not_ge hS
      have hnum : (n : ℝ) * ratePsiSecond (p * (1 - p)) (t n) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hS'.le
      have he : (n : ℝ) * ratePsiSecond (p * (1 - p)) (t n) / (a n) ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
      linarith
  have hs0 : Tendsto (fun n => 4 * (p * (1 - p)) * Real.log 2 / s n) atTop (𝓝 0) := by
    simpa only [s] using hb2.const_div_atTop (4 * (p * (1 - p)) * Real.log 2)
  have hg : Tendsto g atTop (𝓝
      (4 * (p * (1 - p)) * ((1 + lam) / (2 * (p * (1 - p)))) * (1 + 5 * lam / 4) -
        4 * (p * (1 - p)) ^ 2 * ((1 + lam) / (2 * (p * (1 - p)))) ^ 2)) := by
    have h1 := (htq.mul huq).const_mul (4 * (p * (1 - p)))
    have h2 := (htq.pow 2).const_mul (4 * (p * (1 - p)) ^ 2)
    have h3 := (hrp0.mul (htq.pow 2)).const_mul (4 * (p * (1 - p)))
    have hh := ((h1.sub h2).sub h3).add hs0
    have hlim : 4 * (p * (1 - p)) *
          (((1 + lam) / (2 * (p * (1 - p)))) * (1 + 5 * lam / 4)) -
        4 * (p * (1 - p)) ^ 2 * ((1 + lam) / (2 * (p * (1 - p)))) ^ 2 -
        4 * (p * (1 - p)) * (0 * ((1 + lam) / (2 * (p * (1 - p)))) ^ 2) +
        0 =
      4 * (p * (1 - p)) * ((1 + lam) / (2 * (p * (1 - p)))) * (1 + 5 * lam / 4) -
        4 * (p * (1 - p)) ^ 2 * ((1 + lam) / (2 * (p * (1 - p)))) ^ 2 := by ring
    rw [← hlim]
    simpa only [g, mul_assoc, mul_comm, mul_left_comm] using hh
  rcases hlower with ⟨C, hC⟩
  apply limsup_le_of_tendsto_upper hg _ hC
  filter_upwards [hbpos, hb_le, hc_gt, hqband, eventually_ge_atTop 1] with n hbn hbn_le hcn hqn hn
  have hn' : 0 < n := by omega
  have hb' : 0 < b n := by
    by_contra h
    have hbz : b n = 0 := by omega
    simp [hbz] at hbn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hbR : 0 < (b n : ℝ) := by exact_mod_cast hb'
  have hB : (b n : ℝ) ≠ 0 := hbR.ne'
  have hN : (n : ℝ) ≠ 0 := hnR.ne'
  have hq : 0 < q n := by dsimp [q]; positivity
  have ht : 0 < t n := by dsimp [t]; positivity
  have hcp : 0 < c n := hq.trans hcn
  have hlp : 0 < l n := hcp.trans (hl_gt n hn')
  have hkd : (k n : ℝ) / n ≤ c n := by
    apply (div_le_iff₀ hnR).mpr
    simpa only [mul_comm] using hk_upper n
  have hd : 0 < d n := by dsimp [d]; positivity
  have hup : 0 < u n := by
    dsimp [u]
    have hmu : c n + d n = mu n := by dsimp [c]; ring
    nlinarith
  have hsub : ∀ ω, A n ω → (b n : ℝ) ≤ flagBlockSum ω := by
    rintro ω ⟨hl, hu⟩
    change (n : ℝ) * l n ≤ flagBlockSum ω at hl
    have hqc : (b n : ℝ) / n < c n := by simpa only [q] using hcn
    have hbmul : (b n : ℝ) ≤ c n * n := (div_le_iff₀ hnR).mp hqc.le
    have hcl : c n * n < l n * n := mul_lt_mul_of_pos_right (hl_gt n hn') hnR
    nlinarith
  have hbound := (hchange n (t := t n) (l := l n) (u := u n) ht.le hlp.le hup.le).trans
    (hpmono n (A n) _ hsub)
  have hlog := tilt_neg_log_div_upper hn' hp0 hp1 (A n) hmgf (hpos hbn_le) hqn hbound
  have hD : 0 < (b n : ℝ) ^ 2 / (4 * (p * (1 - p)) * (n : ℝ) ^ 2) := by positivity
  have hdiv := div_le_div_of_nonneg_right hlog hD.le
  have hid : ((t n) * (u n) - ratePsi (p * (1 - p)) (t n) + Real.log 2 / (n : ℝ)) /
      ((b n : ℝ) ^ 2 / (4 * (p * (1 - p)) * (n : ℝ) ^ 2)) = g n := by
    have hh := md_tilt_identity (v := p * (1 - p)) (B := (b n : ℝ)) (N := (n : ℝ))
      (T := t n) (U := u n) (psi := ratePsi (p * (1 - p)) (t n)) (r := rp n)
      (L := Real.log 2) hv.ne' hB hN ht.ne' rfl
    simpa only [g, q, s] using hh
  rw [hid] at hdiv
  have hnorm : (-Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / (n : ℝ)) /
      ((b n : ℝ) ^ 2 / (4 * (p * (1 - p)) * (n : ℝ) ^ 2)) =
      -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
        ((b n : ℝ) ^ 2 / (4 * p * (1 - p) * (n : ℝ))) := by
    field_simp
  rw [hnorm] at hdiv
  exact hdiv

/-- Simplified fixed-lambda moderate-deviation limit. -/
private lemma md_lambda_limit {v lam : ℝ} (hv : v ≠ 0) :
    4 * v * ((1 + lam) / (2 * v)) * (1 + 5 * lam / 4) -
      4 * v ^ 2 * ((1 + lam) / (2 * v)) ^ 2 = 1 + 5 * lam / 2 + 3 * lam ^ 2 / 2 := by
  field_simp
  ring

section Deviations

variable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
include hp0 hp1

/-- D1: the Markov half of the large-deviation principle. The eventual upper
bound supplies the coboundedness required by the real-valued `liminf` API. -/
theorem flagProb_le_liminf_log
    (hpos : ∀ {n t : ℕ}, t ≤ n → 0 < flagProb p n (fun ω => (t : ℝ) ≤ flagBlockSum ω))
    (hmgf : ∀ t, flagSampleMGF p t = rateMGF (p * (1 - p)) t)
    (hmarkov : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → ∀ b : ℝ,
      flagProb p n (fun ω => b ≤ flagBlockSum ω) ≤
        Real.exp (-t * b) * (flagSampleMGF p t) ^ n)
    (b : ℕ → ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hb : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 β))
    (hupper : ∃ C : ℝ, ∀ᶠ n in atTop,
      -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / (n : ℝ) ≤ C) :
    rateFunction (p * (1 - p)) β ≤
      Filter.liminf (fun n => -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / (n : ℝ)) atTop := by
  rcases hupper with ⟨C, hC⟩
  have hb_le : ∀ᶠ n in atTop, b n ≤ n := eventually_le_of_tendsto_div_lt_one hb hβ1
  have hcandidate : ∀ (t : ℝ), 0 ≤ t →
      t * β - ratePsi (p * (1 - p)) t ≤
        Filter.liminf (fun n =>
          -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / (n : ℝ)) atTop := by
    intro t ht
    apply le_liminf_of_tendsto_lower ((hb.const_mul t).sub_const _) _ hC
    filter_upwards [hb_le, eventually_ge_atTop 1] with n hbn hn
    exact markov_neg_log_div_lower (show 0 < n by omega) ht hmgf hmarkov (hpos hbn)
  have _hβ0 := hβ0
  have _hp0 := hp0
  have _hp1 := hp1
  unfold rateFunction
  apply csSup_le
  · exact ⟨0 * β - ratePsi (p * (1 - p)) 0, 0, by simp, rfl⟩
  · rintro x ⟨t, ht, rfl⟩
    exact hcandidate t ht

/-- D2: the exponential-tilt half of the large-deviation principle. -/
theorem flagProb_limsup_log_le
    (hpos : ∀ {n t : ℕ}, t ≤ n → 0 < flagProb p n (fun ω => (t : ℝ) ≤ flagBlockSum ω))
    (hmgf : ∀ t, flagSampleMGF p t = rateMGF (p * (1 - p)) t)
    (hchange : ∀ (n : ℕ) {t l u : ℝ}, 0 ≤ t → 0 ≤ l → 0 ≤ u →
      (flagSampleMGF p t) ^ n * Real.exp (-t * n * u) *
          flagTiltProb p n t (fun ω => n * l ≤ flagBlockSum ω ∧ flagBlockSum ω < n * u) ≤
        flagProb p n (fun ω => n * l ≤ flagBlockSum ω ∧ flagBlockSum ω < n * u))
    (hpmono : ∀ (n : ℕ) (A B : FlagBlock n → Prop) [DecidablePred A] [DecidablePred B],
      (∀ ω, A ω → B ω) → flagProb p n A ≤ flagProb p n B)
    (hband : ∀ (n : ℕ) (t : ℝ) {a : ℝ}, 0 < a →
      1 - (n : ℝ) * ratePsiSecond (p * (1 - p)) t / a ^ 2 ≤
        flagTiltProb p n t (fun ω => |flagBlockSum ω - n * ratePsiDeriv (p * (1 - p)) t| < a))
    (hivt : ∀ {y : ℝ}, 0 < y → y < 1 → ∃ t, 0 < t ∧ ratePsiDeriv (p * (1 - p)) t = y)
    (hcont : ContinuousOn (rateFunction (p * (1 - p))) (Set.Icc 0 1))
    (hrate_eq : ∀ {y : ℝ}, 0 < y → y < 1 → ∀ {t : ℝ}, 0 < t → ratePsiDeriv (p * (1 - p)) t = y →
      rateFunction (p * (1 - p)) y = t * y - ratePsi (p * (1 - p)) t)
    (hrate0 : rateFunction (p * (1 - p)) 0 = 0)
    (b : ℕ → ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hb : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 β))
    (hlower : ∃ C : ℝ, ∀ᶠ n in atTop,
      C ≤ -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / (n : ℝ)) :
    Filter.limsup (fun n => -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / (n : ℝ)) atTop ≤
      rateFunction (p * (1 - p)) β := by
  apply le_of_forall_pos_le_add
  intro ε hε
  rcases (Metric.continuousOn_iff.mp hcont) β ⟨hβ0, hβ1.le⟩ (ε / 4) (by linarith) with
    ⟨dc, hdc, hcont⟩
  let r : ℝ := min (dc / 2) ((1 - β) / 2)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  let y : ℝ := β + r
  have hyβ : β < y := by dsimp [y]; linarith
  have hy0 : 0 < y := hβ0.trans_lt hyβ
  have hy1 : y < 1 := by
    have hrle : r ≤ (1 - β) / 2 := min_le_right _ _
    dsimp [y]
    linarith
  have hdist : dist y β < dc := by
    rw [Real.dist_eq]
    have hid : y - β = r := by dsimp [y]; ring
    rw [hid, abs_of_pos hr]
    have hrle : r ≤ dc / 2 := min_le_left _ _
    linarith
  have hrateclose : dist (rateFunction (p * (1 - p)) y) (rateFunction (p * (1 - p)) β) < ε / 4 :=
    hcont y ⟨hy0.le, hy1.le⟩ hdist
  have hry : rateFunction (p * (1 - p)) y < rateFunction (p * (1 - p)) β + ε / 4 := by
    rw [Real.dist_eq] at hrateclose
    have h := (abs_lt.mp hrateclose).2
    linarith
  obtain ⟨t, ht, hmean⟩ := hivt hy0 hy1
  let δ : ℝ := min ((y - β) / 2) (ε / (4 * (t + 1)))
  have hδ : 0 < δ := lt_min (by nlinarith [hyβ]) (by positivity)
  have hδbeta : δ ≤ (y - β) / 2 := min_le_left _ _
  have hβc : β < y - δ := by dsimp [y] at hδbeta ⊢; linarith
  have hc : 0 < y - δ := hβ0.trans_lt hβc
  have hδeps : δ ≤ ε / (4 * (t + 1)) := min_le_right _ _
  have htδ : t * δ < ε / 4 := by
    calc
      t * δ ≤ t * (ε / (4 * (t + 1))) := mul_le_mul_of_nonneg_left hδeps ht.le
      _ = (t * ε) / (4 * (t + 1)) := by ring
      _ < ε / 4 := by
        apply (div_lt_iff₀ (by positivity : 0 < 4 * (t + 1))).mpr
        nlinarith
  have hbound := limsup_le_of_fixed_tilt p hp0 hp1 hpos hmgf hchange hpmono hband
    b hβ1 hb hlower ht hδ hc hβc hmean
  have hrate := hrate_eq hy0 hy1 ht hmean
  have heq : t * (y + δ) - ratePsi (p * (1 - p)) t =
      rateFunction (p * (1 - p)) y + t * δ := by
    rw [hrate]
    ring
  have _hrate0 := hrate0
  apply hbound.trans
  rw [heq]
  linarith

/-- D3: the Markov half of the moderate-deviation principle. -/
theorem flagProb_liminf_log_md
    (hpos : ∀ {n t : ℕ}, t ≤ n → 0 < flagProb p n (fun ω => (t : ℝ) ≤ flagBlockSum ω))
    (hmarkov : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → ∀ b : ℝ,
      flagProb p n (fun ω => b ≤ flagBlockSum ω) ≤
        Real.exp (-t * b) * (flagSampleMGF p t) ^ n)
    (hmgf : ∀ t, flagSampleMGF p t = rateMGF (p * (1 - p)) t)
    (hz : Tendsto (fun t => (ratePsi (p * (1 - p)) t - p * (1 - p) * t ^ 2) / t ^ 2) (𝓝 0) (𝓝 0))
    (b : ℕ → ℕ) (hb0 : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0))
    (hb2 : Tendsto (fun n => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop)
    (hupper : ∃ C : ℝ, ∀ᶠ n in atTop,
      -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
        ((b n : ℝ) ^ 2 / (4 * p * (1 - p) * (n : ℝ))) ≤ C) :
    1 ≤ Filter.liminf (fun n => -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
      ((b n : ℝ) ^ 2 / (4 * p * (1 - p) * (n : ℝ)))) atTop := by
  have hv : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  let t : ℕ → ℝ := fun n => ((b n : ℝ) / n) / (2 * (p * (1 - p)))
  let r : ℕ → ℝ := fun n =>
    (ratePsi (p * (1 - p)) (t n) - p * (1 - p) * (t n) ^ 2) / (t n) ^ 2
  have htlim : Tendsto t atTop (𝓝 0) := by
    simpa only [t, zero_div] using hb0.div_const (2 * (p * (1 - p)))
  have hr0 : Tendsto r atTop (𝓝 0) := by
    simpa only [r, Function.comp_def] using hz.comp htlim
  have hrdiv : Tendsto (fun n => r n / (p * (1 - p))) atTop (𝓝 0) := by
    simpa using hr0.div_const (p * (1 - p))
  have hg : Tendsto (fun n => 1 - r n / (p * (1 - p))) atTop (𝓝 1) := by
    have hc1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using hc1.sub hrdiv
  have hbpos : ∀ᶠ n in atTop, 0 < (b n : ℝ) ^ 2 / (n : ℝ) := by
    have hh := hb2.eventually (eventually_ge_atTop (1 : ℝ))
    filter_upwards [hh] with n hn
    linarith
  have hb_le : ∀ᶠ n in atTop, b n ≤ n :=
    eventually_le_of_tendsto_div_lt_one hb0 (by norm_num)
  rcases hupper with ⟨C, hC⟩
  apply le_liminf_of_tendsto_lower hg _ hC
  filter_upwards [hbpos, hb_le, eventually_ge_atTop 1] with n hbn_pos hbn hn
  have hn' : 0 < n := by omega
  have hb' : 0 < b n := by
    by_contra h
    have hbz : b n = 0 := by omega
    simp [hbz] at hbn_pos
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hbR : 0 < (b n : ℝ) := by exact_mod_cast hb'
  have hB : (b n : ℝ) ≠ 0 := hbR.ne'
  have hN : (n : ℝ) ≠ 0 := hnR.ne'
  have ht : 0 < t n := by
    dsimp [t]
    positivity
  have hD : 0 < (b n : ℝ) ^ 2 / (4 * (p * (1 - p)) * (n : ℝ) ^ 2) := by positivity
  have hL := markov_neg_log_div_lower hn' ht.le hmgf hmarkov (hpos hbn)
  have hdiv := div_le_div_of_nonneg_right hL hD.le
  have hid : (t n * ((b n : ℝ) / n) - ratePsi (p * (1 - p)) (t n)) /
      ((b n : ℝ) ^ 2 / (4 * (p * (1 - p)) * (n : ℝ) ^ 2)) =
      1 - r n / (p * (1 - p)) := by
    exact md_markov_identity hv.ne' hB hN ht.ne' rfl rfl
  rw [hid] at hdiv
  have hnorm : (-Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / (n : ℝ)) /
      ((b n : ℝ) ^ 2 / (4 * (p * (1 - p)) * (n : ℝ) ^ 2)) =
      -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
        ((b n : ℝ) ^ 2 / (4 * p * (1 - p) * (n : ℝ))) := by
    field_simp
  rw [hnorm] at hdiv
  exact hdiv

/-- D4: the exponential-tilt half of the moderate-deviation principle. -/
theorem flagProb_limsup_log_md_le
    (hpos : ∀ {n t : ℕ}, t ≤ n → 0 < flagProb p n (fun ω => (t : ℝ) ≤ flagBlockSum ω))
    (hmgf : ∀ t, flagSampleMGF p t = rateMGF (p * (1 - p)) t)
    (hchange : ∀ (n : ℕ) {t l u : ℝ}, 0 ≤ t → 0 ≤ l → 0 ≤ u →
      (flagSampleMGF p t) ^ n * Real.exp (-t * n * u) *
          flagTiltProb p n t (fun ω => n * l ≤ flagBlockSum ω ∧ flagBlockSum ω < n * u) ≤
        flagProb p n (fun ω => n * l ≤ flagBlockSum ω ∧ flagBlockSum ω < n * u))
    (hpmono : ∀ (n : ℕ) (A B : FlagBlock n → Prop) [DecidablePred A] [DecidablePred B],
      (∀ ω, A ω → B ω) → flagProb p n A ≤ flagProb p n B)
    (hband : ∀ (n : ℕ) (t : ℝ) {a : ℝ}, 0 < a →
      1 - (n : ℝ) * ratePsiSecond (p * (1 - p)) t / a ^ 2 ≤
        flagTiltProb p n t (fun ω => |flagBlockSum ω - n * ratePsiDeriv (p * (1 - p)) t| < a))
    (hvar0 : Tendsto (ratePsiSecond (p * (1 - p))) (𝓝 0) (𝓝 (2 * p * (1 - p))))
    (hivt : ∀ {y : ℝ}, 0 < y → y < 1 → ∃ t, 0 < t ∧ ratePsiDeriv (p * (1 - p)) t = y)
    (hzero : Tendsto (fun t => (ratePsiDeriv (p * (1 - p)) t - 2 * p * (1 - p) * t) / t) (𝓝 0) (𝓝 0))
    (hpsi : Tendsto (fun t => (ratePsi (p * (1 - p)) t - p * (1 - p) * t ^ 2) / t ^ 2) (𝓝 0) (𝓝 0))
    (b : ℕ → ℕ) (hb0 : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0))
    (hb2 : Tendsto (fun n => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop)
    (hlower : ∃ C : ℝ, ∀ᶠ n in atTop,
      C ≤ -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
        ((b n : ℝ) ^ 2 / (4 * p * (1 - p) * (n : ℝ)))) :
    Filter.limsup (fun n => -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
      ((b n : ℝ) ^ 2 / (4 * p * (1 - p) * (n : ℝ)))) atTop ≤ 1 := by
  have hv : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  apply le_of_forall_pos_le_add
  intro ε hε
  let lam : ℝ := min 1 (ε / 4)
  have hl : 0 < lam := lt_min (by norm_num) (by linarith)
  have hl1 : lam ≤ 1 := min_le_left _ _
  have hlε : lam ≤ ε / 4 := min_le_right _ _
  have hbound := limsup_md_le_of_lambda p hp0 hp1 hpos hmgf hchange hpmono hband
    hvar0 hzero hpsi b hb0 hb2 hlower hl
  have _hivt : ∀ {y : ℝ}, 0 < y → y < 1 →
      ∃ t, 0 < t ∧ ratePsiDeriv (p * (1 - p)) t = y := hivt
  have hL : 4 * (p * (1 - p)) * ((1 + lam) / (2 * (p * (1 - p)))) * (1 + 5 * lam / 4) -
      4 * (p * (1 - p)) ^ 2 * ((1 + lam) / (2 * (p * (1 - p)))) ^ 2 ≤ 1 + ε := by
    rw [md_lambda_limit hv.ne']
    nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hl1)]
  exact hbound.trans hL

end Deviations

end

end Decoupling.Probability
