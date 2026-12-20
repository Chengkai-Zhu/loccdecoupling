import Decoupling.LOCC.MixedRepairDiagonal
import Decoupling.LOCC.ReliabilityAttainment
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lower semicontinuity of the operational marginal cost

The reciprocal characterization allows sparse output lengths. Thus arbitrarily
long good blocks at a fixed price give a cost bound without an interchange of
two limits or an assumption of attainment by finite protocols.
-/

open scoped Topology ENNReal
open Filter QIT

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {ρ ξ : State (a × b)} {m n : ℕ}

/-- Recover an actual block by testing a worst-case preparation on local data. -/
theorem mixedMarginalBlock_of_preparation
    (P : MultiRoundLOCC (TensorPower a n × BellHalf m) (TensorPower b n × BellHalf m)
      (TensorPower a n) (TensorPower b n)) :
    MixedMarginalBlock ρ m n (marginalPreparationError n m ρ P) := by
  obtain ⟨τ, ht⟩ := exists_mixedBell_conversion (ρ.tensorPowerBipartite n) P
  exact ⟨_, ht, le_csSup ⟨2, by rintro _ ⟨ω, rfl⟩; exact marginalError_le_two ρ _⟩ ⟨τ, rfl⟩⟩

/-- Changing the target perturbs each marginal by at most the target distance. -/
theorem MixedMarginalBlock.changeTarget {δ ε : ℝ} (h : MixedMarginalBlock ξ m n δ)
    (he : δ + ξ.traceNormDistance ρ ≤ ε) : MixedMarginalBlock ρ m n ε := by
  obtain ⟨ω, hω, herr⟩ := h
  refine ⟨ω, hω, ?_⟩
  have hδ := (marginalError_nonneg _ _).trans herr
  unfold marginalError
  by_cases h : Nonempty (Fin n)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro x ⟨i, rfl⟩
    exact (conversion_triangle _ ξ _).trans
      ((add_le_add ((le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩).trans herr) le_rfl).trans he)
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp h
    rw [Set.range_eq_empty, Real.sSup_empty]
    exact (add_nonneg hδ (State.traceNormDistance_nonneg _ _)).trans he

/-- The input lengths are padded to the floor of the positive price times
the output count, so the input lengths also diverge. -/
theorem marginalPreparationCost_le_of_sparse {u : ℝ} (hu : 0 < u)
    (h : ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ n m : ℕ, N ≤ n ∧ (m : ℝ) ≤ u * n ∧
      MixedMarginalBlock ρ m n ε) : marginalPreparationCost ρ ≤ ENNReal.ofReal u := by
  choose q k hq hk he using fun N ↦ h N (1 / ((N+1 : ℕ) : ℝ)) (by positivity)
  let M (N : ℕ) := ⌊u * (q N : ℝ)⌋₊
  have ht : Tendsto M atTop atTop :=
    (tendsto_nat_floor_mul_atTop _ hu).comp (tendsto_atTop_mono hq tendsto_id)
  have hP (N : ℕ) : ∃ P : MultiRoundLOCC (BellHalf (M N) × BellHalf 0)
      (BellHalf (M N) × BellHalf 0) (TensorPower a (q N)) (TensorPower b (q N)),
      conversionMarginalError phi2State ρ P ≤ 1 / ((N+1 : ℕ) : ℝ) := by
    obtain ⟨ω, hω, hx⟩ := he N
    obtain ⟨P, _, hp⟩ := hω.fitSource (ρ := phi2State) (m := k N) (n := M N)
    have hz := hp (Nat.le_floor (hk N))
    have hstate : (protocolEffectiveChannel 0 P).applyState (phi2State.tensorPowerBipartite (M N))
        = ω := State.ext (sub_eq_zero.mp ((traceNorm_eq_zero_iff _).mp
          (le_antisymm hz (State.traceNormDistance_nonneg _ _))))
    exact ⟨P, by unfold conversionMarginalError; rw [hstate]; exact hx⟩
  choose P hp using hP
  rw [← ENNReal.inv_le_inv, ← conversionRateMarginal_phi2_eq_inv]
  apply le_sSup
  refine ⟨M, q, P, ht, squeeze_zero (fun _ ↦ marginalError_nonneg _ _) hp
    (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)), ?_⟩
  filter_upwards with N
  have hm : (M N : ℝ) ≤ u * q N := Nat.floor_le (by positivity)
  have hrate := ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ hu).mpr hm)
  rw [ENNReal.ofReal_mul (inv_pos.mpr hu).le, ENNReal.ofReal_inv_of_pos hu,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at hrate
  exact hrate

/-- Lower semicontinuity holds with no equality assumption between marginal
and joint preparation costs, even at singular target states. -/
theorem marginalPreparationCost_lowerSemicontinuous (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] :
    LowerSemicontinuous (fun ρ : State (a × b) ↦ marginalPreparationCost ρ) := by
  intro ρ r hr
  obtain ⟨u, _, hu, hu'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
  by_contra h
  have hf : ∃ᶠ ξ in 𝓝 ρ, ¬ r < marginalPreparationCost ξ := not_eventually.mp h
  apply hu'.not_ge
  apply marginalPreparationCost_le_of_sparse (ENNReal.ofReal_pos.mp (zero_le.trans_lt hu))
  intro N ε hε
  have hc : Continuous (fun ξ : State (a × b) ↦ ξ.traceNormDistance ρ) :=
    traceNorm_continuous.comp (State.continuous_matrix.sub continuous_const)
  have hz : ρ.traceNormDistance ρ < ε / 2 := by simpa using half_pos hε
  obtain ⟨ξ, hξ, hd⟩ := (hf.and_eventually (hc.continuousAt.eventually (gt_mem_nhds hz))).exists
  obtain ⟨v, hv, hvu⟩ := sInf_lt_iff.mp ((not_lt.mp hξ).trans_lt hu)
  obtain ⟨k, P, he, hk⟩ := (show achievableMarginalPrepRate ξ v from hv)
  obtain ⟨n, hn, hb, herr⟩ := ((eventually_ge_atTop N).and
    (hk.and (he.eventually (Iio_mem_nhds (half_pos hε))))).exists
  refine ⟨n, k n, hn, ?_, (mixedMarginalBlock_of_preparation (ρ := ξ) (P n)).changeTarget
    ((add_le_add (le_of_lt herr) (le_of_lt hd)).trans_eq (add_halves ε))⟩
  have hu0 := ENNReal.ofReal_pos.mp (zero_le.trans_lt hu)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul hu0.le, ENNReal.ofReal_natCast]
  exact hb.trans (mul_le_mul_of_nonneg_right hvu.le zero_le)

end
end Decoupling.LOCC
