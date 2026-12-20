import Decoupling.LOCC.FlaggedOperational

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-- A factor of two does not change a normalized logarithmic exponent. -/
theorem tendsto_neg_log_div_of_sandwich {a e d : ℕ → ℝ} {L : ℝ}
    (hd : Tendsto d atTop atTop)
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hae : ∀ᶠ n in atTop, a n ≤ e n)
    (hea : ∀ᶠ n in atTop, e n ≤ 2 * a n)
    (h : Tendsto (fun n => -Real.log (a n) / d n) atTop (𝓝 L)) :
    Tendsto (fun n => -Real.log (e n) / d n) atTop (𝓝 L) := by
  have hdpos : ∀ᶠ n in atTop, 0 < d n := hd.eventually_gt_atTop 0
  have he : ∀ᶠ n in atTop, 0 < e n := by
    filter_upwards [ha, hae] with n hn hnaen
    exact hn.trans_le hnaen
  have hconst : Tendsto (fun n => Real.log 2 / d n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop hd
  have hlower : Tendsto
      (fun n => -Real.log (a n) / d n - Real.log 2 / d n) atTop (𝓝 L) := by
    simpa using h.sub hconst
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower h
  · filter_upwards [ha, he, hea, hdpos] with n han hen hnean hdn
    have hlogmul : Real.log (2 * a n) = Real.log 2 + Real.log (a n) :=
      Real.log_mul (by norm_num) han.ne'
    have hlog : Real.log (e n) ≤ Real.log (2 * a n) := Real.log_le_log hen hnean
    calc
      -Real.log (a n) / d n - Real.log 2 / d n =
          -Real.log (2 * a n) / d n := by rw [hlogmul]; ring
      _ ≤ -Real.log (e n) / d n :=
        div_le_div_of_nonneg_right (neg_le_neg hlog) hdn.le
  · filter_upwards [ha, hae, hdpos] with n han hnaen hdn
    have hlog : Real.log (a n) ≤ Real.log (e n) := Real.log_le_log han hnaen
    exact div_le_div_of_nonneg_right (neg_le_neg hlog) hdn.le

/-- Matching liminf/limsup bounds give a limit when eventual bounds are supplied
explicitly (as required for conditionally complete orders). -/
theorem tendsto_of_liminf_limsup_of_eventually_bounded {u : ℕ → ℝ} {L : ℝ}
    (hinf : L ≤ Filter.liminf u atTop) (hsup : Filter.limsup u atTop ≤ L)
    (hl : ∃ a, ∀ᶠ n in atTop, a ≤ u n)
    (hu : ∃ b, ∀ᶠ n in atTop, u n ≤ b) : Tendsto u atTop (𝓝 L) := by
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hu
  exact tendsto_of_le_liminf_of_limsup_le hinf hsup
    (isBoundedUnder_of_eventually_le hb) (isBoundedUnder_of_eventually_ge ha)

end

end Decoupling.Probability
