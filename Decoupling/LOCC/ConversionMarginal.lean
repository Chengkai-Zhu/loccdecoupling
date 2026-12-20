import Decoupling.LOCC.ConversionSymmetry
import Decoupling.LOCC.ConversionColumnFamily
import Decoupling.LOCC.MixedRepairLimit

/-! The marginal-to-joint rate comparison for mixed targets. -/
open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

/-- Small-distance part of the external conversion lemma. The radius may
depend on σ and the desired cost, but not on a block or its repetition count.
Zero distance is handled separately by the identity channel. -/
def SchmittSutterNear (σ : State (c × d)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ γ : ℝ, 0 < γ ∧ ∀ μ : State (c × d),
    0 < μ.normalizedTraceDistance σ → μ.normalizedTraceDistance σ < min γ (1/16) →
    ∃ κ : ℝ, κ < η ∧ SchmittSutterLemma21 μ σ κ

theorem mixedRepairBlocks_of_eqFree (ρ : State (a × b)) (σ : State (c × d))
    (hf : ∀ μ : State (c × d), eqFree μ) (hs : SchmittSutterNear σ) :
    MixedRepairBlocks ρ σ := by
  intro η hη
  obtain ⟨γ,hγ,hr⟩ := hs η hη
  refine ⟨2 * min γ (1/16), by positivity, ?_⟩
  intro m q _ hq P he
  let ξ := (protocolEffectiveChannel 0 P).applyState (ρ.tensorPowerBipartite m)
  have hp : ConversionStep 0 0 (ρ.tensorPowerBipartite m) ξ :=
    ⟨_, protocolEffectiveChannel_realizable P, by simp [ξ]⟩
  obtain ⟨ω, μ, ht, hw, hd⟩ := conversionSymmetrize σ hq ξ
  have hμ : μ.normalizedTraceDistance σ < min γ (1/16) := by
    change (1/2 : ℝ) * μ.traceNormDistance σ < _
    change marginalError σ ξ < _ at he
    linarith
  have hex : ∃ κ : ℝ, κ < η ∧ MixedRepair μ σ κ := by
    have hnn : 0 ≤ μ.normalizedTraceDistance σ :=
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (State.traceNormDistance_nonneg _ _)
    rcases hnn.eq_or_lt with h | h
    · exact ⟨0, hη, mixedRepair_of_distance_zero h.symm⟩
    obtain ⟨κ,hκ,hss⟩ := hr μ h hμ
    exact ⟨κ,hκ,mixedRepair_of_schmittSutter μ σ κ hss⟩
  obtain ⟨κ,hκ,hm⟩ := hex
  obtain ⟨B,δ,hB,hδ,h⟩ := conversionColumnFamily (m := m) ρ μ (hf μ) hq ω hw
    (by simpa only [zero_add] using hp.trans ht)
  exact ⟨μ,κ,B,δ,hκ,hm,hB,hδ,h⟩

/-- Fixed-block constants never need to be uniform along a sequence of
improving blocks, including when the marginal rate is unbounded. -/
theorem conversionRateMarginal_le_of_eqFree (ρ : State (a × b)) (σ : State (c × d))
    (hED : 0 < distillableEntanglement ρ)
    (hf : ∀ μ : State (c × d), eqFree μ) (hs : SchmittSutterNear σ) :
    conversionRateMarginal ρ σ ≤ conversionRate ρ σ :=
  (mixedRepairBlocks_of_eqFree ρ σ hf hs).rate_le hED

end
end Decoupling.LOCC
