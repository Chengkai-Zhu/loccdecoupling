import Decoupling.Probability.FiniteFlagBounds
import Decoupling.Probability.TiltRateBridge
import Decoupling.Probability.RateFunction

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-- Logarithmic form of a change-of-measure lower bound when the tilted band
has probability at least one half. -/
private lemma neg_log_le_of_tilt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} {t u : ℝ} (A : FlagBlock n → Prop) [DecidablePred A]
    {P : ℝ} (hQ : (1 / 2 : ℝ) ≤ flagTiltProb p n t A)
    (hbound : (flagSampleMGF p t) ^ n * Real.exp (-t * n * u) *
      flagTiltProb p n t A ≤ P) :
    -Real.log P ≤ t * (n : ℝ) * u - (n : ℝ) * ratePsi (p * (1 - p)) t +
      Real.log 2 := by
  have hM : 0 < flagSampleMGF p t := by
    rw [flagSampleMGF_eq_rateMGF]
    exact rateMGF_pos (mul_pos hp0 (sub_pos.mpr hp1)) t
  have hQpos : 0 < flagTiltProb p n t A := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hQ
  have hfac : 0 ≤ (flagSampleMGF p t) ^ n * Real.exp (-t * (n : ℝ) * u) := by
    positivity
  have hhalf : (flagSampleMGF p t) ^ n * Real.exp (-t * (n : ℝ) * u) *
      (1 / 2 : ℝ) ≤ P := (mul_le_mul_of_nonneg_left hQ hfac).trans hbound
  have hRpos : 0 < (flagSampleMGF p t) ^ n * Real.exp (-t * (n : ℝ) * u) *
      (1 / 2 : ℝ) := by positivity
  have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlog : (n : ℝ) * ratePsi (p * (1 - p)) t - t * (n : ℝ) * u - Real.log 2 ≤
      Real.log P := by
    have hle : Real.log ((flagSampleMGF p t) ^ n * Real.exp (-t * (n : ℝ) * u) *
        (1 / 2 : ℝ)) ≤ Real.log P := Real.log_le_log hRpos hhalf
    calc
      (n : ℝ) * ratePsi (p * (1 - p)) t - t * (n : ℝ) * u - Real.log 2 =
          Real.log ((flagSampleMGF p t) ^ n * Real.exp (-t * (n : ℝ) * u) *
            (1 / 2 : ℝ)) := by
        rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ hM.ne') (Real.exp_ne_zero _))
          (by norm_num : (1 / 2 : ℝ) ≠ 0),
          Real.log_mul (pow_ne_zero _ hM.ne') (Real.exp_ne_zero _),
          Real.log_pow, Real.log_exp, hloghalf, flagSampleMGF_eq_rateMGF]
        change (n : ℝ) * Real.log (rateMGF (p * (1 - p)) t) - t * (n : ℝ) * u -
          Real.log 2 = (n : ℝ) * Real.log (rateMGF (p * (1 - p)) t) +
            (-t * (n : ℝ) * u) + -Real.log 2
        ring
      _ ≤ Real.log P := hle
  linarith

/-- A constant eventual upper bound for the moderate-deviation normalization. -/
theorem flagProb_log_div_md_eventual_upper (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (b : ℕ → ℤ)
    (hb0 : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hb2 : Tendsto (fun n => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
        ((b n : ℝ) ^ 2 / (4 * (p : ℝ) * (1 - (p : ℝ)) * (n : ℝ))) ≤ C := by
  classical
  let v : ℝ := (p : ℝ) * (1 - (p : ℝ))
  let x : ℕ → ℝ := fun n => (b n : ℝ) / (n : ℝ)
  let t : ℕ → ℝ := fun n => x n / v
  let q : ℕ → ℝ := fun n => (b n : ℝ) ^ 2 / (n : ℝ)
  let d : ℕ → ℝ := fun n => (b n : ℝ) ^ 2 / (4 * v * (n : ℝ))
  let K : ℝ := 4 * v * (Real.log 2 + 8)
  have hv : 0 < v := mul_pos hp0 (sub_pos.mpr hp1)
  have hv2 : v < 1 / 2 := by
    dsimp [v]
    nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have h := hb0.div_const v
    simpa only [t, x, zero_div] using h
  have hvarlim : Tendsto (fun n => ratePsiSecond v (t n)) atTop (𝓝 (2 * v)) := by
    have h := (continuous_ratePsiSecond hv).continuousAt.tendsto.comp ht0
    change Tendsto (fun n => ratePsiSecond v (t n)) atTop (𝓝 (ratePsiSecond v 0)) at h
    simpa only [ratePsiSecond_zero] using h
  have hvar : ∀ᶠ n in atTop, ratePsiSecond v (t n) < 3 * v :=
    (tendsto_order.1 hvarlim).2 (3 * v) (by linarith)
  have herrlim : Tendsto
      (fun n => (ratePsiDeriv v (t n) - 2 * v * t n) / t n) atTop (𝓝 0) :=
    (tendsto_ratePsiDeriv_div (v := v)).comp ht0
  have herrlo : ∀ᶠ n in atTop,
      -(v / 2) < (ratePsiDeriv v (t n) - 2 * v * t n) / t n :=
    (tendsto_order.1 herrlim).1 (-(v / 2)) (by linarith)
  have herrhi : ∀ᶠ n in atTop,
      (ratePsiDeriv v (t n) - 2 * v * t n) / t n < v / 2 :=
    (tendsto_order.1 herrlim).2 (v / 2) (by linarith)
  have hq : ∀ᶠ n in atTop, K ≤ q n := by
    simpa only [q] using hb2.eventually_ge_atTop K
  refine ⟨13, ?_⟩
  filter_upwards [hq, hvar, herrlo, herrhi, eventually_gt_atTop 0] with n hqn hvarn
    hlon hnin hn
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have h4v : 0 < 4 * v := by positivity
  have hqpos : 0 < q n := hK.trans_le hqn
  have hb2pos : 0 < (b n : ℝ) ^ 2 := by
    apply (div_pos_iff_of_pos_right hnreal).mp
    simpa only [q] using hqpos
  have hdpos : 0 < d n := by
    exact div_pos hb2pos (mul_pos h4v hnreal)
  have hqm : K * (n : ℝ) ≤ (b n : ℝ) ^ 2 := by
    apply (le_div_iff₀ hnreal).mp
    simpa only [q] using hqn
  have hdmul : (Real.log 2 + 8) * (4 * v * (n : ℝ)) ≤ (b n : ℝ) ^ 2 := by
    calc
      (Real.log 2 + 8) * (4 * v * (n : ℝ)) = K * (n : ℝ) := by
        dsimp [K]
        ring
      _ ≤ (b n : ℝ) ^ 2 := hqm
  have hd_lower : Real.log 2 + 8 ≤ d n := by
    apply (le_div_iff₀ (mul_pos h4v hnreal)).2
    exact hdmul
  have hdmul8 : 32 * v * (n : ℝ) ≤ (b n : ℝ) ^ 2 := by
    nlinarith
  have hlog2d : Real.log 2 ≤ d n := by linarith
  have hx : (n : ℝ) * x n = (b n : ℝ) := by
    dsimp [x]
    field_simp [hnreal.ne']
  have hden : 4 * (p : ℝ) * (1 - (p : ℝ)) * (n : ℝ) = 4 * v * (n : ℝ) := by
    dsimp [v]
    ring
  rw [hden]
  change -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / d n ≤ 13
  by_cases hb : 0 < (b n : ℝ)
  · have hxpos : 0 < x n := by
      dsimp [x]
      exact div_pos hb hnreal
    have htpos : 0 < t n := by
      dsimp [t]
      exact div_pos hxpos hv
    have hlo' := (lt_div_iff₀ htpos).mp hlon
    have hhi' := (div_lt_iff₀ htpos).mp hnin
    have hid2 : 2 * v * t n = 2 * x n := by
      dsimp [t]
      field_simp [hv.ne']
    have hidhalf : (v / 2) * t n = x n / 2 := by
      dsimp [t]
      field_simp [hv.ne']
    have hder_lo : (3 / 2 : ℝ) * x n < ratePsiDeriv v (t n) := by
      nlinarith
    have hder_hi : ratePsiDeriv v (t n) < (5 / 2 : ℝ) * x n := by
      nlinarith
    have hmean_lo : (3 / 2 : ℝ) * (b n : ℝ) <
        (n : ℝ) * ratePsiDeriv v (t n) := by
      have hmul := mul_lt_mul_of_pos_left hder_lo hnreal
      nlinarith
    have hmean_hi : (n : ℝ) * ratePsiDeriv v (t n) <
        (5 / 2 : ℝ) * (b n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hder_hi hnreal
      nlinarith
    let A : FlagBlock n → Prop := fun ω =>
      |flagBlockSum ω - (n : ℝ) * ratePsiDeriv v (t n)| < (b n : ℝ) / 2
    have ha : 0 < (b n : ℝ) / 2 := by linarith
    have hraw : 1 - (n : ℝ) * ratePsiSecond v (t n) / ((b n : ℝ) / 2) ^ 2 ≤
        flagTiltProb (p : ℝ) n (t n) A := by
      exact one_sub_mul_ratePsiSecond_div_sq_le_flagTiltProb hp0.le hp1.le n (t n) ha
    have hSn := mul_lt_mul_of_pos_left hvarn hnreal
    have herr : (n : ℝ) * ratePsiSecond v (t n) / ((b n : ℝ) / 2) ^ 2 <
        1 / 2 := by
      apply (div_lt_iff₀ (sq_pos_of_pos ha)).2
      nlinarith
    have hQ : (1 / 2 : ℝ) ≤ flagTiltProb (p : ℝ) n (t n) A := by
      linarith
    have hsub : ∀ ω, A ω → (b n : ℝ) ≤ flagBlockSum ω := by
      intro ω hω
      change |flagBlockSum ω - (n : ℝ) * ratePsiDeriv v (t n)| < (b n : ℝ) / 2 at hω
      rw [abs_lt] at hω
      linarith [hω.1, hmean_lo]
    have hAupper : ∀ ω, A ω → flagBlockSum ω < (n : ℝ) * (3 * x n) := by
      intro ω hω
      change |flagBlockSum ω - (n : ℝ) * ratePsiDeriv v (t n)| < (b n : ℝ) / 2 at hω
      rw [abs_lt] at hω
      linarith [hω.2, hmean_hi, hx]
    have hbound : (flagSampleMGF (p : ℝ) (t n)) ^ n *
        Real.exp (-t n * (n : ℝ) * (3 * x n)) * flagTiltProb (p : ℝ) n (t n) A ≤
          flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω) := by
      have hchange := flagProb_ge_tilt (p := (p : ℝ)) hp0.le hp1.le
        (n := n) (t := t n) (u := 3 * x n) htpos.le A hAupper
      exact hchange.trans (flagProb_mono hp0.le hp1.le A _ hsub)
    have hlog := neg_log_le_of_tilt (p := (p : ℝ)) hp0 hp1 A hQ hbound
    have hpsi : 0 ≤ ratePsi v (t n) := ratePsi_nonneg hv (t n)
    have hid : t n * (n : ℝ) * (3 * x n) = 12 * d n := by
      change (x n / v) * (n : ℝ) * (3 * x n) =
        12 * ((b n : ℝ) ^ 2 / (4 * v * (n : ℝ)))
      dsimp [x]
      field_simp [hv.ne', hnreal.ne']
      ring
    rw [hid] at hlog
    apply (div_le_iff₀ hdpos).2
    change -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) ≤ 13 * d n
    have hpsi' : 0 ≤ (n : ℝ) * ratePsi v (t n) := mul_nonneg hnreal.le hpsi
    change -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) ≤
      12 * d n - (n : ℝ) * ratePsi v (t n) + Real.log 2 at hlog
    linarith only [hlog, hpsi', hlog2d]
  · have hbnonpos : (b n : ℝ) ≤ 0 := le_of_not_gt hb
    have hbne : (b n : ℝ) ≠ 0 := by
      intro hzero
      rw [hzero] at hb2pos
      norm_num at hb2pos
    have hbneg : (b n : ℝ) < 0 := lt_of_le_of_ne hbnonpos hbne
    let A : FlagBlock n → Prop := fun ω => |flagBlockSum ω| < -(b n : ℝ) / 2
    have ha : 0 < -(b n : ℝ) / 2 := by linarith
    have hraw : 1 - (n : ℝ) * ratePsiSecond v 0 / (-(b n : ℝ) / 2) ^ 2 ≤
        flagTiltProb (p : ℝ) n 0 A := by
      have h := one_sub_mul_ratePsiSecond_div_sq_le_flagTiltProb
        (p := (p : ℝ)) hp0.le hp1.le n 0 ha
      simpa only [ratePsiDeriv_zero, mul_zero, sub_zero] using h
    have herr : (n : ℝ) * ratePsiSecond v 0 / (-(b n : ℝ) / 2) ^ 2 < 1 / 2 := by
      rw [ratePsiSecond_zero]
      apply (div_lt_iff₀ (sq_pos_of_pos ha)).2
      nlinarith
    have hQ : (1 / 2 : ℝ) ≤ flagTiltProb (p : ℝ) n 0 A := by
      linarith
    have hsub : ∀ ω, A ω → (b n : ℝ) ≤ flagBlockSum ω := by
      intro ω hω
      change |flagBlockSum ω| < -(b n : ℝ) / 2 at hω
      rw [abs_lt] at hω
      linarith only [hω.1, hbneg]
    have hAupper : ∀ ω, A ω → flagBlockSum ω < (n : ℝ) * (-x n / 2) := by
      intro ω hω
      change |flagBlockSum ω| < -(b n : ℝ) / 2 at hω
      rw [abs_lt] at hω
      linarith only [hω.2, hx]
    have hbound : (flagSampleMGF (p : ℝ) 0) ^ n *
        Real.exp (-(0 : ℝ) * (n : ℝ) * (-x n / 2)) * flagTiltProb (p : ℝ) n 0 A ≤
          flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω) := by
      have hchange := flagProb_ge_tilt (p := (p : ℝ)) hp0.le hp1.le
        (n := n) (t := 0) (u := -x n / 2) le_rfl A hAupper
      exact hchange.trans (flagProb_mono hp0.le hp1.le A _ hsub)
    have hlog := neg_log_le_of_tilt (p := (p : ℝ)) hp0 hp1 A hQ hbound
    have hpsi0 : ratePsi ((p : ℝ) * (1 - (p : ℝ))) 0 = 0 := by
      simp [ratePsi, rateMGF_zero]
    have hlog' : -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) ≤
        Real.log 2 := by
      simpa only [zero_mul, mul_zero, hpsi0, neg_zero, sub_zero, zero_sub, add_zero,
        zero_add] using hlog
    apply (div_le_iff₀ hdpos).2
    change -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) ≤ 13 * d n
    linarith only [hlog', hlog2d, hdpos]

end

end Decoupling.Probability
