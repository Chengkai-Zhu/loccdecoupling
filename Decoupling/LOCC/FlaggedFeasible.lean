import Decoupling.LOCC.FlaggedDephase
import Decoupling.LOCC.FlaggedRelativeEntropy
import Decoupling.LOCC.ReliabilityMonotone
import Decoupling.LOCC.ReliabilityDistill

/-!
# Feasible states relative to the balanced flagged reference

Finite divergence confines a comparison state to the two-dimensional
reference support. Local dephasing preserves the reference and cannot
increase either the divergence or the operational preparation cost.
-/

open QIT
open scoped ENNReal

namespace Decoupling.LOCC
noncomputable section

private theorem flaggedFeasible_of_image (D : Channel (Fin 3) (Fin 3))
    (ξ : State (Fin 3 × Fin 3)) (q : unitInterval) {γ : ℝ}
    (hfix : (D.prod (Channel.idChannel (Fin 3))).applyState
      (flaggedQutritState flaggedHalfParameter) = flaggedQutritState flaggedHalfParameter)
    (himage : (D.prod (Channel.idChannel (Fin 3))).applyState ξ = flaggedQutritState q)
    (hξ : ξ.relativeEntropy (flaggedQutritState flaggedHalfParameter) ≤ (γ : EReal)) :
    1 - Decoupling.Probability.binaryEntropy2 (q : ℝ) ≤ γ ∧
      (q : ℝ) ≤ (entanglementCost ξ).toReal := by
  have hd := State.relativeEntropy_dataProcessing_channel_ge ξ
    (flaggedQutritState flaggedHalfParameter) (D.prod (Channel.idChannel (Fin 3)))
  rw [hfix,himage,relativeEntropy_flaggedQutritState_flaggedHalfParameter] at hd
  have hc : entanglementCost ((D.prod (Channel.idChannel (Fin 3))).applyState ξ) ≤
      entanglementCost ξ := entanglementCost_realization_le (.terminal D (Channel.idChannel _)) ξ
  rw [himage,(distillation_flaggedQutritState_eq q).2] at hc
  exact ⟨EReal.coe_le_coe_iff.mp (le_trans hd hξ),
    (ENNReal.ofReal_le_iff_le_toReal (reliabilityECFinite ξ)).mp hc⟩

/-- Every feasible comparison state admits a flagged comparison at the same
divergence budget with no more entanglement cost. -/
theorem flaggedFeasible (ξ : State (Fin 3 × Fin 3)) {γ : ℝ}
    (hξ : ξ.relativeEntropy (flaggedQutritState flaggedHalfParameter) ≤ (γ : EReal)) :
    ∃ q : unitInterval, 1 - Decoupling.Probability.binaryEntropy2 (q : ℝ) ≤ γ ∧
      (q : ℝ) ≤ (entanglementCost ξ).toReal := by
  have hs : Matrix.Supports ξ.matrix (flaggedQutritState flaggedHalfParameter).matrix := by
    by_contra hn
    rw [State.relativeEntropy_eq_top_of_not_supports _ _ hn] at hξ
    exact (EReal.coe_lt_top γ).not_ge hξ
  obtain ⟨q,hq⟩ := flaggedDephase_image ξ hs
  exact ⟨q,flaggedFeasible_of_image flaggedDephase ξ q
    (flaggedDephase_fixed flaggedHalfParameter) hq hξ⟩

/-- Exact two-parameter feasible region, expressed using the one-dimensional
flagged family. The deterministic flags are included. -/
theorem flaggedFeasible_iff (γ u : ℝ) :
    (∃ ξ : State (Fin 3 × Fin 3),
      ξ.relativeEntropy (flaggedQutritState flaggedHalfParameter) ≤ (γ : EReal) ∧
        (entanglementCost ξ).toReal ≤ u) ↔
    ∃ q : unitInterval, 1 - Decoupling.Probability.binaryEntropy2 (q : ℝ) ≤ γ ∧
      (q : ℝ) ≤ u := by
  constructor
  · rintro ⟨ξ,hξ,hc⟩
    obtain ⟨q,hq,hq'⟩ := flaggedFeasible ξ hξ
    exact ⟨q,hq,hq'.trans hc⟩
  rintro ⟨q,hq,hc⟩
  refine ⟨flaggedQutritState q, ?_, ?_⟩
  · rw [relativeEntropy_flaggedQutritState_flaggedHalfParameter]
    exact EReal.coe_le_coe_iff.mpr hq
  rw [(distillation_flaggedQutritState_eq q).2, ENNReal.toReal_ofReal q.2.1]
  exact hc

end
end Decoupling.LOCC
