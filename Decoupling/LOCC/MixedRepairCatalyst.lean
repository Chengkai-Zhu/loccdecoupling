import Decoupling.LOCC.MixedRepairSchedule

/-!
# Preparing an approximate finite catalyst from a distillable source

The extra source length depends on the catalyst and the tolerance. The
subsequent tree is quantified *after* that length is fixed, so the preparation
error is charged once, even if the tree repeatedly uses the same register.
-/

open scoped Topology
open Filter QIT

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]

/-- Distill any fixed number of physical pairs to arbitrary joint accuracy. -/
theorem exists_mixedBell_preparation (ρ : State (a × b)) (hED : 0 < distillableEntanglement ρ)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, ConversionStep 0 ε (ρ.tensorPowerBipartite l) (bellResource k) := by
  obtain ⟨d₀, _, hd, hdE⟩ := ENNReal.lt_iff_exists_real_btwn.mp hED
  obtain ⟨n, P, he, hn⟩ :=
    exists_distillation_for_budget ρ (fun _ ↦ k) (ENNReal.ofReal_pos.mp hd) hdE
  obtain ⟨N, hN, herr⟩ := (hn.and (he.eventually (Iio_mem_nhds hε))).exists
  obtain ⟨Q, _, hQ⟩ := exists_trimmed_distillation hN (P N)
  exact ⟨distillLength (fun _ ↦ k) d₀ N, _, protocolEffectiveChannel_realizable Q,
    (hQ _).trans (le_of_lt herr)⟩

/-- The catalyst may have arbitrary finite local dimensions. The preparatory
tree requires no external Bell pairs. -/
theorem exists_mixedCatalyst_preparation (ρ : State (a × b)) (hED : 0 < distillableEntanglement ρ)
    (τ : State (c × d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, ConversionStep 0 ε (ρ.tensorPowerBipartite l) τ := by
  obtain ⟨T, ht, he⟩ := exists_bellPreparation_of_schmidtNumber τ
    (le_two_pow_ceilLog2 (schmidtNumber τ))
  obtain ⟨l, hl⟩ := exists_mixedBell_preparation ρ hED (ceilLog2 (schmidtNumber τ)) hε
  have hτ : ConversionStep 0 0 (bellResource (ceilLog2 (schmidtNumber τ))) τ :=
    ⟨_, BellRealizable.of_tree T ht, by rw [he]; simp⟩
  exact ⟨l, by simpa using hl.trans hτ⟩

/-- Approximate the whole ideal output of any later adaptive tree. Output
registers can include a returned catalyst or correlations with earlier runs. -/
theorem exists_mixedCatalyst_substitution (ρ : State (a × b))
    (hED : 0 < distillableEntanglement ρ) (τ : State (c × d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, ∀ n : ℕ,
      ∀ (x y : Type) [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
        (P : MultiRoundLOCC (TensorPower a n × c) (TensorPower b n × d) x y),
      ConversionStep 0 ε (ρ.tensorPowerBipartite (n+l))
        (P.realization.applyState (bipartiteProd (ρ.tensorPowerBipartite n) τ)) := by
  obtain ⟨l, hl⟩ := exists_mixedCatalyst_preparation ρ hED τ hε
  refine ⟨l, fun n x y _ _ _ _ P ↦ ?_⟩
  obtain ⟨Q, hq, he⟩ := P.exists_zeroLabel_realization
  have ht : BellRealizable 0 P.realization := he ▸ BellRealizable.of_tree Q hq
  let ω := bipartiteProd (ρ.tensorPowerBipartite n) τ
  have hω : ConversionStep 0 0 ω (P.realization.applyState ω) := ⟨_, ht, by simp⟩
  refine ConversionStep.before _ _ (mixedRepair_split ρ n l) ?_
  simpa only [add_zero] using (hl.idleLeft (ρ.tensorPowerBipartite n)).trans hω

end
end Decoupling.LOCC
