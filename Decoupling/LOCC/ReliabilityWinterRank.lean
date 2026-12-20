import Decoupling.LOCC.ReliabilityEntropy
import Decoupling.LOCC.ReliabilityAdditivity

/-!
# Joint-cost lower bounds from approximate Schmidt rank

A fixed truncation parameter suffices for each strict lower bound on the rate.
Only then is the block length sent to infinity. In particular the error need
not decay exponentially or even at a specified speed.
-/

open scoped Topology ENNReal
open Filter QIT

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {s : ℕ → ℕ}

theorem preparationError_rank_witness (ρ : State (a × b)) (k : ℕ)
    (P : MultiRoundLOCC (a × BellHalf k) (b × BellHalf k) a b) :
    ∃ σ : State (a × b), schmidtNumber σ ≤ 2 ^ k ∧
      traceNorm (σ.matrix - ρ.matrix) ≤ preparationError k P ρ := by
  let D : MultiRoundLOCC (BellHalf 0) (BellHalf 0) a b :=
    .terminal (Channel.replacer ρ.marginalA) (Channel.replacer ρ.marginalB)
  let τ := D.realization.applyState (bellResource 0)
  have ht : schmidtNumber τ ≤ 1 :=
    (schmidtNumber_realization_applyState_le D _).trans
      (schmidtNumber_le_of_schmidtClass (bellResource_schmidtClass 0))
  refine ⟨_, ?_, preparationErrorAt_le_preparationError k P ρ τ⟩
  exact (schmidtNumber_effectiveChannel_applyState_le k P τ).trans
    ((Nat.mul_le_mul_left _ ht).trans_eq (Nat.mul_one _))

theorem entanglementCost_le_liminf_of_rank (ρ : State (a × b))
    (h : ∀ (n L k d : ℕ) (σ : State (TensorPower a n × TensorPower b n)), 0 < L →
      schmidtNumber σ ≤ 2 ^ k → Fintype.card (TensorPower a n) ≤ 2 ^ d →
      traceNorm (σ.matrix - (ρ.tensorPowerBipartite n).matrix) ≤ ((1 / 2 : ℝ) ^ (L + 1)) ^ 2 →
      (entanglementCost (ρ.tensorPowerBipartite n)).toReal ≤ (k : ℝ) + 1 + d / (L : ℝ))
    (P : ProtocolSequence (a := a) (b := b) s)
    (he : Tendsto (fun n ↦ preparationError (s n) (P n) (ρ.tensorPowerBipartite n))
      atTop (𝓝 0)) :
    entanglementCost ρ ≤ liminf (budgetRate s) atTop := by
  rw [le_liminf_iff]
  intro y hy
  have hyt : y ≠ ⊤ := (hy.trans_le le_top).ne
  let g := ((entanglementCost ρ).toReal - y.toReal) / 2
  have hg : 0 < g := half_pos (sub_pos.mpr
    ((ENNReal.toReal_lt_toReal hyt (reliabilityECFinite ρ)).mpr hy))
  let D := ceilLog2 (Fintype.card a)
  have hlim : Tendsto (fun L : ℕ ↦ (D : ℝ) / L) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop _
  obtain ⟨L, hL, hD⟩ := ((eventually_gt_atTop 0).and
    (hlim.eventually (Iio_mem_nhds hg))).exists
  change (D : ℝ) / L < g at hD
  have ht : 0 < ((1 / 2 : ℝ) ^ (L + 1)) ^ 2 := by positivity
  have hi : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop _
  filter_upwards [eventually_gt_atTop 0, hi.eventually (Iio_mem_nhds hg),
    he.eventually (Iio_mem_nhds ht)] with n hn hn' he'
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨σ, hs, herr⟩ := preparationError_rank_witness (ρ.tensorPowerBipartite n) (s n) (P n)
  have hd : Fintype.card (TensorPower a n) ≤ 2 ^ (D * n) := by
    rw [tensorPower_card, pow_mul]
    exact Nat.pow_le_pow_left (le_two_pow_ceilLog2 _) _
  have hb := h n L (s n) (D * n) σ hL hs hd (herr.trans (le_of_lt he'))
  rw [entanglementCost_tensorPowerBipartite ρ n hn, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, Nat.cast_mul, ← div_mul_eq_mul_div] at hb
  have h1 := (div_lt_iff₀ hn0).mp (show (1 : ℝ) / n < g from hn')
  have h2 := mul_lt_mul_of_pos_right hD hn0
  have h3 : y.toReal * n < (s n : ℝ) := by
    unfold g at h1 h2
    linarith
  change y < (s n : ℝ≥0∞) / n
  rw [← not_le, ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top _), not_le]
  apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top hyt (ENNReal.natCast_ne_top _))
    (ENNReal.natCast_ne_top _)).mp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h3

end
end Decoupling.LOCC
