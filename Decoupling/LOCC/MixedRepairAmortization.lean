import Decoupling.LOCC.MixedRepairCatalyst

/-!
# Catalytic amortization from finite reuse

Choose a block, then the accuracy of the initial catalyst and the finite
source length needed to obtain it, and only then the number of repetitions.
The protocol does not pay a fresh approximation error at every use.
-/

open scoped Topology ENNReal
open Filter QIT

namespace Decoupling.LOCC
noncomputable section

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

/-- A finite tree reuses a single ideal catalyst. Only its original marginal
is prescribed, and correlations between output blocks are unrestricted. -/
def MixedCatalystReuse (ρ : State (a × b)) (σ : State (c × d)) : Prop :=
  ∀ (m q i j : ℕ) (τ : State (Fin i × Fin j))
    (P : MultiRoundLOCC ((TensorPower a m × BellHalf 0) × Fin i)
      ((TensorPower b m × BellHalf 0) × Fin j) (TensorPower c q × Fin i)
      (TensorPower d q × Fin j)),
    let ω := P.realization.applyState (catalyticInput ρ τ (m := m))
    catalyticCatalyst ω = τ → ∀ k : ℕ, 1 ≤ k →
      ∃ T : MultiRoundLOCC (TensorPower a (m*k) × Fin i) (TensorPower b (m*k) × Fin j)
        (TensorPower c (q*k)) (TensorPower d (q*k)),
      marginalError σ (T.realization.applyState (bipartiteProd (ρ.tensorPowerBipartite (m*k)) τ)) ≤
        marginalError σ (catalyticOutputs ω)

variable {ρ : State (a × b)} {σ : State (c × d)}

/-- Stability for an arbitrary comparison state, including correlated outputs. -/
theorem mixedRepair_marginal_le (σ : State (c × d)) {q : ℕ}
    (ξ ω : State (TensorPower c q × TensorPower d q)) :
    marginalError σ ξ ≤ ξ.traceNormDistance ω + marginalError σ ω := by
  have hω := marginalError_nonneg σ ω
  unfold marginalError
  by_cases h : Nonempty (Fin q)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro e ⟨i, rfl⟩
    exact (conversion_triangle _ (pairMarginal c d i ω) _).trans
      (add_le_add (conversion_contract (pairMarginalChannel c d q i) ξ ω)
        (le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩))
  · have : IsEmpty (Fin q) := not_nonempty_iff.mp h
    rw [Set.range_eq_empty, Real.sSup_empty]
    exact add_nonneg (State.traceNormDistance_nonneg _ _) hω

/-- A finite initial cost is amortized by choosing the repetition count last. -/
theorem exists_mixedRepair_repetitions {r : ℝ} {m q : ℕ} (hr : 0 < r)
    (h : r * m < (q : ℝ)) (l : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ r * ((m*k+l : ℕ) : ℝ) ≤ ((q*k : ℕ) : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (r * l / (q - r * m))
  have hpos : (0 : ℝ) < k := lt_of_le_of_lt
    (div_nonneg (by positivity) (sub_nonneg.mpr h.le)) hk
  refine ⟨k, Nat.cast_pos.mp hpos, ?_⟩
  push_cast
  linarith [(div_lt_iff₀ (sub_pos.mpr h)).mp hk]

/-- For each accuracy and lower bound on the input length, produce an
ordinary marginal protocol at the requested strict subrate. -/
theorem MixedCatalystReuse.exists_block (h : MixedCatalystReuse ρ σ)
    (hED : 0 < distillableEntanglement ρ) {r : ℝ} (hr : 0 < r)
    (hs : ENNReal.ofReal r < conversionRateCatalyticMarginal ρ σ)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M Q : ℕ) (T : MultiRoundLOCC (TensorPower a M × BellHalf 0)
      (TensorPower b M × BellHalf 0) (TensorPower c Q) (TensorPower d Q)),
      N ≤ M ∧ r * M ≤ (Q : ℝ) ∧ conversionMarginalError ρ σ T ≤ ε := by
  obtain ⟨t, _, hrt', ht⟩ := ENNReal.lt_iff_exists_real_btwn.mp hs
  have hrt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hrt'
  obtain ⟨u, hu, htu⟩ := lt_sSup_iff.mp ht
  obtain ⟨m, q, i, j, τ, P, hm, he, hret, hy⟩ :=
    (show achievableCatalyticMarginalConversionRate ρ σ u from hu)
  obtain ⟨n, hn, herr, hq⟩ := ((hm.eventually (eventually_gt_atTop N)).and
    ((he.eventually (Iio_mem_nhds (half_pos hε))).and hy)).exists
  have hmq : r * m n < (q n : ℝ) := by
    have hpos : (0 : ℝ) < m n := Nat.cast_pos.mpr ((Nat.zero_le N).trans_lt hn)
    refine (mul_lt_mul_of_pos_right hrt hpos).trans_le ?_
    apply (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg (q n))).mp
    rw [ENNReal.ofReal_mul (hr.trans hrt).le, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    exact (mul_le_mul_of_nonneg_right htu.le zero_le).trans hq
  obtain ⟨l, hl⟩ := exists_mixedCatalyst_substitution ρ hED (τ n) (half_pos hε)
  obtain ⟨k, hk, hrate⟩ := exists_mixedRepair_repetitions hr hmq l
  obtain ⟨T, hT⟩ := h _ _ _ _ (τ n) (P n) (hret n) k hk
  obtain ⟨U, _, hU⟩ := (hl _ _ _ T).fitSource (n := m n * k + l)
  refine ⟨m n * k + l, q n * k, U,
    hn.le.trans ((Nat.le_mul_of_pos_right _ hk).trans (Nat.le_add_right _ _)), hrate, ?_⟩
  exact (mixedRepair_marginal_le σ _ _).trans
    ((add_le_add (hU le_rfl) (hT.trans (le_of_lt herr))).trans_eq (add_halves ε))

/-- A diagonal sequence of ordinary protocols for every strict subrate. -/
theorem MixedCatalystReuse.achievable_of_lt (h : MixedCatalystReuse ρ σ)
    (hED : 0 < distillableEntanglement ρ) {r : ℝ} (hr : 0 < r)
    (hs : ENNReal.ofReal r < conversionRateCatalyticMarginal ρ σ) :
    achievableMarginalConversionRate ρ σ (ENNReal.ofReal r) := by
  choose M Q T hM hy he using fun N ↦ h.exists_block hED hr hs N
    (ε := 1 / ((N+1 : ℕ) : ℝ)) (by positivity)
  refine ⟨M, Q, T, tendsto_atTop_mono hM tendsto_id, ?_, ?_⟩
  · exact squeeze_zero (fun _ ↦ marginalError_nonneg _ _) he
      (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
  · filter_upwards with N
    have hN := ENNReal.ofReal_le_ofReal (hy N)
    rw [ENNReal.ofReal_mul hr.le, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at hN
    exact hN

/-- Exact finite reuse implies the full amortization inequality. -/
theorem MixedCatalystReuse.rate_le (h : MixedCatalystReuse ρ σ)
    (hED : 0 < distillableEntanglement ρ) :
    conversionRateCatalyticMarginal ρ σ ≤ conversionRateMarginal ρ σ := by
  by_contra! hlt
  obtain ⟨r, _, hr, hs⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hr' := ENNReal.ofReal_pos.mp (zero_le.trans_lt hr)
  exact hr.not_ge (le_sSup (h.achievable_of_lt hED hr' hs))

end
end Decoupling.LOCC
