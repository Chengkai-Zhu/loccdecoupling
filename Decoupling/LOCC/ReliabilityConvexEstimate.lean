import Decoupling.LOCC.ReliabilityConvexTruncate
import Decoupling.LOCC.ReliabilityLiftNormalize
import Decoupling.LOCC.ReliabilityLift
import Decoupling.LOCC.ExactReplacement
import Decoupling.LOCC.ReliabilityWinterRank

/-! # Operational cost bound from a nearby state of low Schmidt number

For fixed L, group copies into blocks of length L and tolerate one error
factor per block on average. The approximation error vanishes geometrically.
The rate pays one bit per copy for the word positions and d/L for the errors.
-/

open scoped ENNReal Topology
open QIT Decoupling.Information Filter

namespace Decoupling.LOCC
open RankApprox

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private theorem cost_bound_of_rank_sequence (ρ : State (a × b)) (L k : ℕ) (hL : 0 < L)
    (h : ∀ j : ℕ, ∃ τ : State (TensorPower a (L*j) × TensorPower b (L*j)),
      schmidtNumber τ ≤ 2 ^ (k*j) ∧
      traceNorm (τ.matrix - (ρ.tensorPowerBipartite (L*j)).matrix) ≤ 6 * (1/2 : ℝ) ^ (j+1)) :
    (L : ℝ) * (entanglementCost ρ).toReal ≤ k := by
  choose τ hr he using h
  choose P hP using fun j ↦ exists_compressedTeleportationProtocol (k*j) (τ j) (hr j)
  choose Q hQ using fun j ↦ reliabilityExactPostprocess (reliabilityGroup ρ L j) (P j)
  have hlim : Tendsto (fun j : ℕ ↦ 6 * (1/2 : ℝ) ^ (j+1)) atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
      (by norm_num) (by norm_num)
    simpa only [pow_succ, zero_mul, mul_zero] using ((ht.mul_const (1/2)).const_mul 6)
  have hcost : entanglementCost (ρ.tensorPowerBipartite L) ≤ (k : ℝ≥0∞) := by
    apply entanglementCost_le_of_protocols (budget := fun j ↦ k*j) (P := Q)
    · refine squeeze_zero (fun j ↦ preparationError_nonneg _ _ _) (fun j ↦ (hQ j).trans ?_) hlim
      apply preparationError_le_of_forall _ _ _ (by positivity)
      intro ω
      rw [preparationErrorAt, hP, Channel.replacer_applyState]
      exact he j
    · exact Eventually.of_forall fun j ↦ (Nat.cast_mul k j).le
  rw [entanglementCost_tensorPowerBipartite ρ L hL] at hcost
  simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top k) hcost

private theorem geometric_cut_bound (L j : ℕ) :
    (2 : ℝ) ^ (L*j) * ((1/2 : ℝ) ^ (L+1)) ^ (j+1) ≤ (1/2 : ℝ) ^ (j+1) := by
  rw [← pow_mul, show (L+1)*(j+1) = L*j + L + (j+1) by ring, pow_add, pow_add,
    ← mul_assoc, ← mul_assoc, ← mul_pow]
  rw [show (2 : ℝ) * (1/2) = 1 by norm_num, one_pow, one_mul]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

/-- A dimension-dependent cost upper bound from a single nearby low-rank witness. -/
theorem entanglementCost_le_of_close_rank (ρ σ : State (a × b)) (L s d : ℕ)
    (hL : 0 < L) (hs : schmidtNumber σ ≤ 2 ^ s) (hd : Fintype.card a ≤ 2 ^ d)
    (he : traceNorm (σ.matrix - ρ.matrix) ≤ ((1 / 2 : ℝ) ^ (L + 1)) ^ 2) :
    (entanglementCost ρ).toReal ≤ (s : ℝ) + 1 + d / (L : ℝ) := by
  obtain ⟨m, Φ, B, hΦ, hr, hB, hE⟩ := reliabilityLift ρ σ _ hs
  have hn : ampNorm Φ.amp = 1 := by
    rw [ampNorm, ampNormSq_eq_rankOneMatrix_trace_re, Φ.trace_rankOne_eq_one,
      Complex.one_re, Real.sqrt_one]
  have hδ := hE.trans (Real.sqrt_le_sqrt he)
  rw [Real.sqrt_sq (by positivity)] at hδ
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  apply le_of_mul_le_mul_left _ hl
  rw [mul_add, mul_div_cancel₀ _ hl.ne', mul_comm (L : ℝ) ((s : ℝ)+1)]
  refine (cost_bound_of_rank_sequence ρ L ((s+1)*L+d) hL ?_).trans_eq (by simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one])
  intro j
  have herr := (cut_error Φ.amp B hn hB hδ (L*j) j).trans (geometric_cut_bound L j)
  have hK := cut_rank B (Φ.amp - B) hr hd (L*j) j
  rw [show (s+1)*(L*j)+d*j = ((s+1)*L+d)*j by ring] at hK
  exact reliabilityLiftNormalize _ _ _ _ _ (power_partial ρ Φ.amp hΦ _) (power_norm _ hn _)
    herr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)) hK

/-- Operational entanglement cost is upper semicontinuous at all states,
including states of non-full rank. The same finite-block preparation works
as a low-rank witness throughout a neighborhood. -/
theorem entanglementCost_upperSemicontinuous (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] :
    UpperSemicontinuous (fun ρ : State (a × b) ↦ (entanglementCost ρ).toReal) := by
  intro ρ y hy
  change (entanglementCost ρ).toReal < y at hy
  let g := (y - (entanglementCost ρ).toReal) / 3
  have hg : 0 < g := div_pos (sub_pos.mpr hy) (by norm_num)
  let r := (entanglementCost ρ).toReal + g
  have hr : 0 ≤ r := add_nonneg ENNReal.toReal_nonneg hg.le
  obtain ⟨s, P, he, hb⟩ := achievablePrepRate_of_lt_entanglementCost ρ
    ((ENNReal.lt_ofReal_iff_toReal_lt (reliabilityECFinite ρ)).mpr
      (show (entanglementCost ρ).toReal < r from lt_add_of_pos_right _ hg))
  let D := ceilLog2 (Fintype.card a)
  have hlim : Tendsto (fun L : ℕ ↦ (D : ℝ) / L) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop _
  obtain ⟨L, hL, hD⟩ := ((eventually_gt_atTop 0).and
    (hlim.eventually (Iio_mem_nhds hg))).exists
  change (D : ℝ) / L < g at hD
  let δ := ((1 / 2 : ℝ) ^ (L + 1)) ^ 2
  have ht : 0 < δ := by unfold δ; positivity
  have hi : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop _
  obtain ⟨n, hn, hn', he', hb'⟩ := ((eventually_gt_atTop 0).and
    ((hi.eventually (Iio_mem_nhds hg)).and ((he.eventually (Iio_mem_nhds ht)).and hb))).exists
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs : (s n : ℝ) ≤ r * n := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hr] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)) hb'
  obtain ⟨σ, hσ, herr⟩ := preparationError_rank_witness (ρ.tensorPowerBipartite n) (s n) (P n)
  have hc : Continuous (fun τ : State (a × b) ↦ (τ.tensorPowerBipartite n).matrix) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [Decoupling.Converse.tensorPowerBipartite_matrix_apply]
    exact continuous_finsetProd _ fun _ _ ↦ State.continuous_matrix.matrix_elem _ _
  have hc' : Continuous (fun τ : State (a × b) ↦
      traceNorm (σ.matrix - (τ.tensorPowerBipartite n).matrix)) :=
    traceNorm_continuous.comp (continuous_const.sub hc)
  filter_upwards [hc'.continuousAt (x := ρ) (Iio_mem_nhds (herr.trans_lt he'))] with τ heτ
  have hd : Fintype.card (TensorPower a n) ≤ 2 ^ (D * n) := by
    rw [tensorPower_card, pow_mul]
    exact Nat.pow_le_pow_left (le_two_pow_ceilLog2 _) _
  have hu := entanglementCost_le_of_close_rank (τ.tensorPowerBipartite n) σ L (s n) (D*n)
    hL hσ hd (le_of_lt heτ)
  rw [entanglementCost_tensorPowerBipartite τ n hn, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, Nat.cast_mul, ← div_mul_eq_mul_div] at hu
  have h1 := (div_lt_iff₀ hn0).mp (show (1 : ℝ) / n < g from hn')
  have h2 := mul_lt_mul_of_pos_right hD hn0
  apply lt_of_mul_lt_mul_left _ hn0.le
  unfold r g at hs
  unfold g at h1 h2
  linarith

end Decoupling.LOCC
