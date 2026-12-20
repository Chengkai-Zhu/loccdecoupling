import Decoupling.LOCC.MixedRepairSchedule

/-!
# Passing from a fixed-block correction to the marginal conversion rate

The marginal block may depend on the slack in the desired rate. Only after
fixing it do we invoke the asymptotic column and correction estimates.
-/

open scoped Topology ENNReal
open Filter QIT

namespace Decoupling.LOCC
noncomputable section

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

/-- The common marginal and the two vanishing sequences need only be chosen
for a single sufficiently accurate marginal protocol at a time. -/
def MixedRepairBlocks (ρ : State (a × b)) (σ : State (c × d)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ γ : ℝ, 0 < γ ∧
    ∀ (m q : ℕ), 0 < m → 0 < q →
    ∀ P : MultiRoundLOCC (TensorPower a m × BellHalf 0) (TensorPower b m × BellHalf 0)
      (TensorPower c q) (TensorPower d q), conversionMarginalError ρ σ P < γ →
    ∃ (μ : State (c × d)) (κ : ℝ) (B : ℕ → ℕ) (δ : ℕ → ℝ),
      κ < η ∧ MixedRepair μ σ κ ∧
      Tendsto (fun N ↦ (B N : ℝ) / N) atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ N, 1 ≤ N → ConversionStep (B N) (δ N) (ρ.tensorPowerBipartite (m*N))
        (μ.tensorPowerBipartite (q*N))

variable {ρ : State (a × b)} {σ : State (c × d)}

/-- Rate slack eliminates any need to truncate a high-rate marginal output. -/
theorem mixedRepair_rate_slack {m q : ℕ} {r t κ d₀ : ℝ}
    (hm : 0 < m) (hq : 0 < q) (hr : 0 < r) (hrt : r < t) (hd : 0 < d₀)
    (hκ : 0 ≤ κ) (hk : κ < (1/r - 1/t) * d₀) (hmq : t * m ≤ (q : ℝ)) :
    r < q / ((m : ℝ) + q * κ / d₀) := by
  have ht := hr.trans hrt
  have hcost : (m : ℝ) + q * κ / d₀ < q / r := by
    rw [mul_div_assoc]
    calc
      _ < (q : ℝ) / t + q * (1/r - 1/t) :=
        add_lt_add_of_le_of_lt ((le_div_iff₀' ht).mpr hmq)
          (mul_lt_mul_of_pos_left ((div_lt_iff₀ hd).mpr hk) (by positivity))
      _ = _ := by ring
  exact (lt_div_iff₀ (by positivity)).mpr ((lt_div_iff₀' hr).mp hcost)

/-- Select a positive-size marginal block even when the supremum is infinite. -/
theorem exists_marginal_block_of_lt {t γ : ℝ} (ht : 0 < t)
    (hs : ENNReal.ofReal t < conversionRateMarginal ρ σ) (hγ : 0 < γ) :
    ∃ (m q : ℕ) (P : MultiRoundLOCC (TensorPower a m × BellHalf 0)
      (TensorPower b m × BellHalf 0) (TensorPower c q) (TensorPower d q)),
      0 < m ∧ 0 < q ∧ t * m ≤ (q : ℝ) ∧ conversionMarginalError ρ σ P < γ := by
  obtain ⟨u, hu, htu⟩ := lt_sSup_iff.mp hs
  obtain ⟨m, q, P, hm, he, hy⟩ := (show achievableMarginalConversionRate ρ σ u from hu)
  obtain ⟨n, hn, herr, hq⟩ := ((hm.eventually (eventually_gt_atTop 0)).and
    ((he.eventually (Iio_mem_nhds hγ)).and hy)).exists
  have hmq : t * m n ≤ (q n : ℝ) := by
    apply (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg (q n))).mp
    rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    exact (mul_le_mul_of_nonneg_right htu.le zero_le).trans hq
  exact ⟨m n, q n, P n, hn, Nat.cast_pos.mp ((mul_pos ht (Nat.cast_pos.mpr hn)).trans_le hmq),
    hmq, herr⟩

/-- Every positive real rate strictly below the marginal supremum is jointly
achievable. Distillation and correction both run at fixed block parameters. -/
theorem MixedRepairBlocks.achievable_of_lt (h : MixedRepairBlocks ρ σ)
    (hED : 0 < distillableEntanglement ρ) {r : ℝ} (hr : 0 < r)
    (hs : ENNReal.ofReal r < conversionRateMarginal ρ σ) :
    achievableConversionRate ρ σ (ENNReal.ofReal r) := by
  obtain ⟨d₀, _, hd', hdE⟩ := ENNReal.lt_iff_exists_real_btwn.mp hED
  have hd := ENNReal.ofReal_pos.mp hd'
  obtain ⟨t, _, hrt', ht'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hs
  have hrt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hrt'
  have hη := mul_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hr hrt)) hd
  obtain ⟨γ, hγ, hblock⟩ := h _ hη
  obtain ⟨m, q, P, hm, hq, hmq, he⟩ := exists_marginal_block_of_lt (hr.trans hrt) ht' hγ
  obtain ⟨μ, κ, B, δ, hk, hμ, hB, hδ, hS⟩ := hblock m q hm hq P he
  exact hμ.achievable ρ hm hq hd hdE hr
    (mixedRepair_rate_slack hm hq hr hrt hd hμ.nonneg hk hmq) hB hδ hS

/-- This is the marginal-to-joint inequality, including both infinite-rate
and zero-rate endpoints. -/
theorem MixedRepairBlocks.rate_le (h : MixedRepairBlocks ρ σ)
    (hED : 0 < distillableEntanglement ρ) :
    conversionRateMarginal ρ σ ≤ conversionRate ρ σ := by
  by_contra! hlt
  obtain ⟨r, _, hr, hs⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hr' := ENNReal.ofReal_pos.mp (zero_le.trans_lt hr)
  exact hr.not_ge (le_sSup (h.achievable_of_lt hED hr' hs))

end
end Decoupling.LOCC
