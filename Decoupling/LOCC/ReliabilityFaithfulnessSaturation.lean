import Decoupling.LOCC.ReliabilityFaithfulnessScore

/-! # The reverse-entropy threshold without a continuity assumption on cost

The same local score separates every state in a suitable open neighborhood
with half the original gap. Compactness of the relative-entropy sublevel set
therefore suffices to exclude zero infimum away from separable states.
-/

open QIT Decoupling.Converse Filter
open scoped Topology

namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A single pair of local measurements gives a strictly positive uniform
lower bound in a neighborhood of any entangled state. -/
theorem reliabilityCost_local_pos (ρ : State (a × b)) (hρ : ¬ QIT.IsSeparable.{0,0,0} ρ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ ξ in 𝓝 ρ, r ≤ (entanglementCost ξ).toReal := by
  let S := exists_separatingMeasurement ρ hρ
  let mean := fun ξ : State (a × b) ↦ ∑ o, localLaw S.povmA S.povmB ξ o * S.score.score (S.equiv o)
  have hc : Continuous mean := by
    refine continuous_finsetSum _ fun o _ ↦ ?_
    exact (continuous_payoff_left (Matrix.kronecker (S.povmA.effects o.1)
      (S.povmB.effects o.2))).mul continuous_const
  have hg : 0 < S.score.gap / 2 := half_pos S.score.hgap
  refine ⟨(S.score.gap / 2) ^ 2 / (2 * Real.log 2), div_pos (sq_pos_of_pos hg)
    (mul_pos (by norm_num) (Real.log_pos (by norm_num))), ?_⟩
  have hgt : S.score.mean - S.score.gap / 2 < mean ρ := by
    change _ < ∑ o, localLaw S.povmA S.povmB ρ o * S.score.score (S.equiv o)
    rw [S.hmean]
    exact sub_lt_self _ hg
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hgt)] with ξ hξ
  let W : SeparatingMeasurement a b ξ :=
    { score := ⟨S.score.card, S.score.score, mean ξ, S.score.gap / 2, hg,
        S.score.hscore0, S.score.hscore1⟩
      cardA := S.cardA
      cardB := S.cardB
      povmA := S.povmA
      povmB := S.povmB
      equiv := S.equiv
      hmean := rfl
      hsep := by
        intro σ hσ
        apply (S.hsep σ hσ).trans
        change S.score.mean - S.score.gap ≤ mean ξ - S.score.gap / 2
        change S.score.mean - S.score.gap / 2 < mean ξ at hξ
        linarith }
  exact reliabilityScore_le_entanglementCost W

/-- Uniform faithfulness on compact sets disjoint from the separable states. -/
theorem reliabilityCost_uniform_pos {K : Set (State (a × b))} (hK : IsCompact K)
    (he : ∀ ξ ∈ K, ¬ QIT.IsSeparable.{0,0,0} ξ) :
    ∃ r : ℝ, 0 < r ∧ ∀ ξ ∈ K, r ≤ (entanglementCost ξ).toReal := by
  let U := fun r : Set.Ioi (0 : ℝ) ↦
    interior {ξ : State (a × b) | r.val ≤ (entanglementCost ξ).toReal}
  have hcov : K ⊆ ⋃ r, U r := by
    intro ξ hξ
    obtain ⟨r, hr, h⟩ := reliabilityCost_local_pos ξ (he ξ hξ)
    exact Set.mem_iUnion.mpr ⟨⟨r, hr⟩, mem_interior_iff_mem_nhds.mpr h⟩
  have hd : Directed (· ⊆ ·) U := by
    intro r s
    exact ⟨⟨min r.val s.val, Set.mem_Ioi.mpr (lt_min r.property s.property)⟩,
      interior_mono fun _ h ↦ (min_le_left r.val s.val).trans h,
      interior_mono fun _ h ↦ (min_le_right r.val s.val).trans h⟩
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.mpr zero_lt_one⟩⟩
  obtain ⟨r, hr⟩ := hK.elim_directed_cover U (fun _ ↦ isOpen_interior) hcov hd
  have hu : U r ⊆ {ξ | r.val ≤ (entanglementCost ξ).toReal} := interior_subset
  exact ⟨r.val, r.property, fun _ h ↦ hu (hr h)⟩

/-- Below the reverse-entropy threshold, even the infimum over feasible states
is strictly positive. No optimizer for the entanglement cost is required. -/
theorem reliabilityCostMin_pos (ρ : State (a × b)) {γ : ℝ} (hγ : 0 ≤ γ)
    (h : (γ : EReal) < reverseRelativeEntropy ρ) : 0 < converseCostMin ρ γ := by
  have he : ∀ ξ ∈ {ξ : State (a × b) | ξ.relativeEntropy ρ ≤ (γ : EReal)},
      ¬ QIT.IsSeparable.{0,0,0} ξ := fun _ hξ hs ↦
    h.not_ge ((reverseRelativeEntropy_le_of_isSeparable hs).trans hξ)
  obtain ⟨r, hr, hbound⟩ := reliabilityCost_uniform_pos (reliabilityFeasible_compact ρ γ) he
  apply hr.trans_le
  apply le_csInf
  · exact ⟨_, ρ, by simp [Decoupling.Information.relativeEntropy_self, hγ], rfl⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact hbound τ hτ

/-- Unconditional saturation criterion, including infinite reverse entropy. -/
theorem reliabilityCost_saturated_iff_reverse (ρ : State (a × b)) {γ : ℝ} (hγ : 0 ≤ γ) :
    converseCost ρ γ = (entanglementCost ρ).toReal ↔ reverseRelativeEntropy ρ ≤ (γ : EReal) := by
  refine ⟨fun he ↦ ?_, reliabilityCost_saturated ρ⟩
  by_contra! h
  exact (sub_lt_self _ (reliabilityCostMin_pos ρ hγ h)).ne he

/-- The feasible infimum is zero exactly when a separable state is feasible. -/
theorem reliabilityCostMin_zero_iff_reverse (ρ : State (a × b)) {γ : ℝ} (hγ : 0 ≤ γ) :
    converseCostMin ρ γ = 0 ↔ reverseRelativeEntropy ρ ≤ (γ : EReal) := by
  rw [← reliabilityCost_saturated_iff_reverse ρ hγ, converseCost, sub_eq_self]

end
end Decoupling.LOCC
