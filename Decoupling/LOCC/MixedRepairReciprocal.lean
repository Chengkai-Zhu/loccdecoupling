import Decoupling.LOCC.MixedRepairBell

/-!
# Reciprocal rates without a density assumption on conversion lengths

Preparation is required at every output length, while the conversion
definitions only require diverging input lengths. Fixing one marginal block
and repeating it before correction gives a dense set of output lengths.
A local truncation of fewer than one block then suffices.
-/

open scoped Topology ENNReal
open Filter QIT

namespace Decoupling.LOCC
noncomputable section

variable {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  {σ : State (c × d)}

/-- A block family with `q*N` outputs and asymptotic Bell budget per block
at most `m + q*κ` prepares the target at every strictly larger per-copy cost. -/
theorem mixedRepair_dense_cost {m q : ℕ} {κ u : ℝ} (hq : 0 < q) (hu : 0 ≤ u)
    (hs : (m : ℝ) + q * κ < u * q) {K : ℕ → ℕ} {ε : ℕ → ℝ}
    (hK : ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, (K N : ℝ) ≤ (q * κ + η) * N)
    (hε : Tendsto ε atTop (𝓝 0))
    (hS : ∀ N, ConversionStep (K N) (ε N) (phi2State.tensorPowerBipartite (m*N))
      (σ.tensorPowerBipartite (q*N))) :
    entanglementCost σ ≤ ENNReal.ofReal u := by
  let N (n : ℕ) := ⌈(q : ℝ)⁻¹ * n⌉₊
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.floor_le_ceil _)
      (tendsto_nat_floor_mul_atTop _ (inv_pos.mpr hq'))
  have hfit (n : ℕ) : n ≤ q * N n := by
    have h : (n : ℝ) ≤ q * (N n : ℝ) := (inv_mul_le_iff₀ hq').mp (Nat.le_ceil _)
    exact_mod_cast h
  let B n := m * N n + K (N n)
  have hp (n : ℕ) : ConversionStep 0 (ε (N n)) (bellResource (B n))
      (σ.tensorPowerBipartite n) := by
    have h := (hS (N n)).consumeBell.trans (ConversionStep.trimSource σ (hfit n))
    simp only [add_zero] at h
    exact ConversionStep.before _ _ (mixedRepair_split phi2State (m * N n) (K (N n))) h
  choose P _ he using fun n ↦ (hp n).bellPreparation
  refine entanglementCost_le_of_protocols_ofReal (budget := B) (P := P)
    (squeeze_zero (fun n ↦ preparationError_nonneg _ _ _) he (hε.comp hN)) hu ?_
  obtain ⟨v, hv, hv'⟩ := exists_between hs
  have hlim : Tendsto (fun n ↦ (N n : ℝ) / n) atTop (𝓝 (q : ℝ)⁻¹) :=
    (tendsto_nat_ceil_mul_div_atTop (inv_pos.mpr hq').le).comp tendsto_natCast_atTop_atTop
  have hvu : v * (q : ℝ)⁻¹ < u := by
    rw [← div_eq_mul_inv]
    exact (div_lt_iff₀ hq').mpr hv'
  filter_upwards [hN.eventually (hK _ (sub_pos.mpr hv)),
    (hlim.const_mul v).eventually (Iio_mem_nhds hvu), eventually_gt_atTop 0] with n hk hn hpos
  have hlt : v * ((N n : ℝ) / n) < u := hn
  rw [← mul_div_assoc] at hlt
  have hle := (div_lt_iff₀ (Nat.cast_pos.mpr hpos : (0 : ℝ) < n)).mp hlt
  simp only [B, Nat.cast_add, Nat.cast_mul]
  linarith

/-- Conversion from the Bell state cannot exceed reciprocal global preparation
cost once the fixed-block separation and repair input is available. -/
theorem MixedRepairBlocks.rate_le_inv_cost (h : MixedRepairBlocks phi2State σ) :
    conversionRateMarginal phi2State σ ≤ (entanglementCost σ)⁻¹ := by
  by_contra! hlt
  obtain ⟨r, _, hr, hs⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hr' := ENNReal.ofReal_pos.mp (zero_le.trans_lt hr)
  obtain ⟨t, _, hrt', ht⟩ := ENNReal.lt_iff_exists_real_btwn.mp hs
  have hrt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr'.le).mp hrt'
  obtain ⟨γ, hγ, hblock⟩ := h _ (sub_pos.mpr (one_div_lt_one_div_of_lt hr' hrt))
  obtain ⟨m, q, P, hm, hq, hmq, he⟩ := exists_marginal_block_of_lt (hr'.trans hrt) ht hγ
  obtain ⟨μ, κ, B, δ, hk, hμ, hB, hδ, hS⟩ := hblock m q hm hq P he
  obtain ⟨K, ε, hK, hε, hF⟩ := hμ.compose phi2State hq hB hδ hS
  have hcost : (m : ℝ) + q * κ < r⁻¹ * q := by
    calc
      _ < (q : ℝ) / t + q * (1/r - 1/t) :=
        add_lt_add_of_le_of_lt ((le_div_iff₀' (hr'.trans hrt)).mpr hmq)
          (mul_lt_mul_of_pos_left hk (by positivity))
      _ = _ := by ring
  have hle := mixedRepair_dense_cost hq (inv_pos.mpr hr').le hcost hK hε hF
  rw [ENNReal.ofReal_inv_of_pos hr'] at hle
  exact (ENNReal.inv_lt_iff_inv_lt.mp hr).not_ge hle

/-- Both identifications use extended inverses, including zero and infinity. -/
theorem MixedRepairBlocks.reciprocal (h : MixedRepairBlocks phi2State σ) :
    ReciprocalRateIdentifications σ := by
  have h₁ := h.rate_le distillableEntanglement_phi2_pos
  have h₂ := h.rate_le_inv_cost
  have h₃ := ENNReal.inv_le_inv.mpr (marginalPreparationCost_le_entanglementCost σ)
  have h₄ := inv_marginalPreparationCost_le_rate σ
  exact ⟨le_antisymm ((conversionRate_le_conversionRateMarginal _ _).trans h₂)
    (h₃.trans (h₄.trans h₁)), le_antisymm (h₂.trans h₃) h₄⟩

theorem MixedRepairBlocks.cost_eq (h : MixedRepairBlocks phi2State σ) :
    marginalPreparationCost σ = entanglementCost σ :=
  marginalPreparationCost_eq_entanglementCost_of_reciprocal_identifications σ
    (le_antisymm (conversionRate_le_conversionRateMarginal _ _)
      (h.rate_le distillableEntanglement_phi2_pos)) h.reciprocal

end
end Decoupling.LOCC
