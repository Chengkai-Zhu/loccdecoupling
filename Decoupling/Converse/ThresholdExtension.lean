import Decoupling.Converse.ThresholdConverse
import Decoupling.LOCC.ExactInfimumBudget

/-!
# Uniform budget inversion and moderate deviations

The constants below are chosen before both the tolerance and the block length.
The lower budget bound uses only the state hypotheses. The upper bound uses
only fixed-state achievability. All logarithms are in bits.
-/

open scoped Topology
open Filter QIT Decoupling.LOCC

namespace Decoupling.Converse

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The sufficient direction of the threshold needs no support or entanglement assumption. -/
theorem threshold_sufficient_of_eqFree (ρ : State (a × b)) (hf : eqFree ρ)
    (budget : ℕ → ℕ) (hb : Tendsto (fun n ↦ (budget n : ℝ) / Real.sqrt n) atTop atTop) :
    Tendsto (fun n ↦ iidOperationalError n (budget n) ρ) atTop (𝓝 0) :=
  threshold_tendsto_zero_of_budget_div_sqrt_atTop ρ (budgetUpper_of_eqFree ρ hf) budget hb

/-- Even when some tolerances vanish exactly, the least budget must grow faster than √n. -/
theorem threshold_minBudget_necessary (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n)
    (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ thresholdMinBudget ρ n (ε n) / Real.sqrt n) atTop atTop := by
  choose k hk heq using fun n ↦ exists_isLeast_thresholdMinBudget ρ n (hε n)
  simp_rw [heq]
  apply threshold_necessary ρ he hp k
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n ↦ operationalError_nonneg (k n) (ρ.tensorPowerBipartite n)) (fun n ↦ (hk n).1)

/-- The logarithmic assertion following Corollary `cor:threshold`. Positivity is explicit
because the real logarithm is total in Lean. The constants work for every moderate sequence. -/
theorem threshold_moderate_log_of_eqFree (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) (hf : eqFree ρ) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∀ k : ℕ → ℕ,
      Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop atTop →
      Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0) →
      ∀ᶠ n in atTop, 0 < iidOperationalError n (k n) ρ ∧
        u * (k n : ℝ) ^ 2 / n ≤ -Real.logb 2 (iidOperationalError n (k n) ρ) ∧
        -Real.logb 2 (iidOperationalError n (k n) ρ) ≤ v * (k n : ℝ) ^ 2 / n := by
  obtain ⟨B, u, v, δ, _, hu, hv, hδ, N, h⟩ := threshold_match_of_eqFree ρ he hp hf
  refine ⟨u, v, hu, hv, fun k hk hk' ↦ ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0,
    hk.eventually (eventually_ge_atTop B),
    hk'.eventually (ge_mem_nhds hδ)] with n hn hn' hlo hhi
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
  obtain ⟨hl, hr⟩ := h n (k n) hn ((le_div_iff₀ (by positivity : 0 < Real.sqrt n)).mp hlo)
    ((div_le_iff₀ hnR).mp hhi)
  have hpos := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) hl
  exact ⟨hpos, le_neg.mpr ((Real.logb_le_iff_le_rpow (by norm_num) hpos).mpr hr),
    neg_le.mp ((Real.le_logb_iff_rpow_le (by norm_num) hpos).mpr hl)⟩

/-- Inverting the operational converse, including the large-budget branch. -/
theorem threshold_minBudget_lower (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ ε : ℝ, 0 < ε →
      min (δ * n) (Real.sqrt (n * (Real.logb 2 (1 / ε) / C - 1))) ≤
        thresholdMinBudget ρ n ε := by
  obtain ⟨C, δ, hC, hδ, N, h⟩ := threshold_operational_converse ρ he hp
  refine ⟨C, δ, hC, hδ, N + 1, fun n hn ε hε ↦ ?_⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨k, hk, heq⟩ := exists_isLeast_thresholdMinBudget ρ n hε.le
  rw [heq]
  by_cases hδk : (k : ℝ) ≤ δ * n
  · have herr := (h n k (by omega) hδk).trans hk.1
    have hlog := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hε).mpr herr
    apply (min_le_right _ _).trans
    rw [Real.sqrt_le_left (by positivity), mul_comm, ← le_div_iff₀ hnR, sub_le_iff_le_add,
      div_le_iff₀ hC, one_div, Real.logb_inv]
    linarith
  · exact (min_le_left _ _).trans (le_of_not_ge hδk)

/-- The rounded exponential bound and the exact linear cap hold simultaneously. -/
theorem threshold_minBudget_upper_of_eqFree (ρ : State (a × b)) (hf : eqFree ρ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      thresholdMinBudget ρ n ε ≤
        min ((K : ℝ) * n) (⌈Real.sqrt (n * (Real.logb 2 (C / ε) / c))⌉₊ : ℝ) := by
  obtain ⟨C, c, hC, hc, h⟩ := budgetUpper_of_eqFree ρ hf
  obtain ⟨K, hK⟩ := linearZeroErrorBudget ρ
  refine ⟨C, c, hC, hc, K, fun n hn ε hε ↦ le_min ?_ ?_⟩
  · rw [← Nat.cast_mul]
    exact thresholdMinBudget_le_of_error_le ρ n _ _ ((hK n hn).le.trans hε.le)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let k := ⌈Real.sqrt (n * (Real.logb 2 (C / ε) / c))⌉₊
  have hs : Real.sqrt (n * (Real.logb 2 (C / ε) / c)) ≤ (k : ℝ) := Nat.le_ceil _
  rw [Real.sqrt_le_left (by positivity), mul_comm, ← le_div_iff₀ hnR, div_le_iff₀ hc,
    mul_comm _ c, ← mul_div_assoc] at hs
  have hpow := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (div_pos hC hε)).mp hs
  apply thresholdMinBudget_le_of_error_le ρ n k ε
  apply (h n k hn).trans
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), mul_comm ε]
  exact (div_le_iff₀ hε).mp hpow

/-- A uniform version of Eq. `eq:moderate`. One rectangle of block lengths and
positive tolerances works, so the cutoff in n is independent of the tolerance. -/
theorem threshold_minBudget_uniform_of_eqFree (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) (hf : eqFree ρ) :
    ∃ u v η : ℝ, 0 < u ∧ 0 < v ∧ 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ ε : ℝ, 0 < ε → ε ≤ η →
        u * min (n : ℝ) (Real.sqrt (n * Real.logb 2 (1 / ε))) ≤ thresholdMinBudget ρ n ε ∧
        thresholdMinBudget ρ n ε ≤ v * min (n : ℝ) (Real.sqrt (n * Real.logb 2 (1 / ε))) := by
  obtain ⟨C, δ, hC, hδ, N, hl⟩ := threshold_minBudget_lower ρ he hp
  obtain ⟨D, c, hD, hc, K, hu⟩ := threshold_minBudget_upper_of_eqFree ρ hf
  let A := max 1 (max (2 * C) (Real.logb 2 D))
  let u := min δ (Real.sqrt (1 / (2 * C)))
  let v := max (K : ℝ) (Real.sqrt (2 / c) + 1)
  have hu' : 0 < u := lt_min hδ (by positivity)
  have hv : 0 < v := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨u, v, (2 : ℝ) ^ (-A), hu', hv, by positivity, N + 1, fun n hn ε hε hη ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  let L := Real.logb 2 (1 / ε)
  have hA : A ≤ L := by
    unfold L
    rw [one_div, Real.logb_inv, le_neg]
    exact (Real.logb_le_iff_le_rpow (by norm_num) hε).mpr hη
  obtain ⟨hL, hLC, hLD⟩ := (show 1 ≤ L ∧ 2 * C ≤ L ∧ Real.logb 2 D ≤ L by
    simpa only [A, max_le_iff] using hA)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  constructor
  · apply le_trans _ (hl n (by omega) ε hε)
    apply le_min
    · exact mul_le_mul (min_le_left _ _) (min_le_left _ _) (by positivity) hδ.le
    apply le_trans (mul_le_mul (min_le_right δ (Real.sqrt (1 / (2 * C)))) (min_le_right _ _)
      (by positivity) (Real.sqrt_nonneg _))
    rw [← Real.sqrt_mul (by positivity), mul_left_comm]
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    change 1 / (2 * C) * L ≤ L / C - 1
    field_simp
    linarith
  · apply (hu n hn1 ε hε).trans
    rw [mul_min_of_nonneg _ _ hv.le]
    apply le_min
    · exact (min_le_left _ _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    apply le_trans (min_le_right _ _)
    apply le_trans (Nat.ceil_lt_add_one (by positivity)).le
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    rw [add_mul, one_mul, ← Real.sqrt_mul (by positivity), mul_left_comm (2 / c)]
    apply add_le_add
    · apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hc.le
      rw [Real.logb_div hD.ne' hε.ne']
      change Real.logb 2 D - Real.logb 2 ε ≤ 2 * L
      have hLeq : L = -Real.logb 2 ε := by simp only [L, one_div, Real.logb_inv]
      linarith
    · exact Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hnR hL)

private theorem isTheta_of_bounds {ι : Type} {l : Filter ι} {f g : ι → ℝ} {u v : ℝ}
    (hu : 0 < u) (h : ∀ᶠ i in l, 0 ≤ g i ∧ u * g i ≤ f i ∧ f i ≤ v * g i) :
    f =Θ[l] g := by
  have h' : ∀ᶠ i in l, u * ‖g i‖ ≤ ‖f i‖ ∧ ‖f i‖ ≤ v * ‖g i‖ := by
    filter_upwards [h] with i hi
    have hf := (mul_nonneg hu.le hi.1).trans hi.2.1
    simpa only [Real.norm_of_nonneg hi.1, Real.norm_of_nonneg hf] using hi.2
  exact ⟨Asymptotics.isBigO_iff.mpr ⟨v, h'.mono fun _ h ↦ h.2⟩,
    Asymptotics.isBigO_iff''.mpr ⟨u, hu, h'.mono fun _ h ↦ h.1⟩⟩

/-- Moderate deviations in mathlib's asymptotic notation. -/
theorem threshold_moderate_isTheta_of_eqFree (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) (hf : eqFree ρ) (k : ℕ → ℕ)
    (hk : Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop atTop)
    (hk' : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0)) :
    (fun n ↦ -Real.logb 2 (iidOperationalError n (k n) ρ)) =Θ[atTop]
      (fun n ↦ (k n : ℝ) ^ 2 / n) := by
  obtain ⟨u, v, hu, _, h⟩ := threshold_moderate_log_of_eqFree ρ he hp hf
  apply isTheta_of_bounds (v := v) hu
  filter_upwards [h k hk hk'] with n hn
  exact ⟨by positivity, by simpa only [mul_div_assoc] using hn.2⟩

/-- The joint limit in n and positive ε, with no dependence between their rates. -/
theorem threshold_minBudget_isTheta_of_eqFree (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) (hf : eqFree ρ) :
    (fun p : ℕ × ℝ ↦ thresholdMinBudget ρ p.1 p.2) =Θ[atTop ×ˢ 𝓝[>] 0]
      (fun p ↦ min (p.1 : ℝ) (Real.sqrt (p.1 * Real.logb 2 (1 / p.2)))) := by
  obtain ⟨u, v, η, hu, _, hη, N, h⟩ := threshold_minBudget_uniform_of_eqFree ρ he hp hf
  apply isTheta_of_bounds (v := v) hu
  have heps : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ η :=
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hη))
  filter_upwards [(eventually_ge_atTop N).prod_mk heps] with p hp'
  exact ⟨by positivity, h p.1 hp'.1 p.2 hp'.2.1 hp'.2.2⟩

end Decoupling.Converse
