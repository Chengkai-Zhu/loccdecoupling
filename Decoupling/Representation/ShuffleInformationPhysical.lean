import Decoupling.Representation.ShuffleInformation
import Decoupling.Representation.ShufflePhysical
import Decoupling.Representation.ShuffleIsometry
import Decoupling.Representation.ShufflePromise
import Decoupling.Representation.ShuffleSpectralSupport

/-!
# Shuffle information for the physical bipartite channel

Compress the promised marginal to its spectral support. The physical
shuffle intertwines with the word shuffle, and re-embedding the occupied
support is a local isometry for the cut between both laboratories and the
reference. The final bounds require only the IID marginal promise.
-/

open QIT QIT.TensorPower Matrix Decoupling.Achievability Decoupling.LOCC

namespace Decoupling.Representation

noncomputable section

variable {r n : ℕ} {A B R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype R] [DecidableEq R]

/-- Apply the simultaneous random permutation and forget it, with the
identity channel on the reference. -/
def physicalShuffledState (n : ℕ) (ρ : State ((TensorPower A n × TensorPower B n) × R)) :
    State ((TensorPower A n × TensorPower B n) × R) :=
  ((sharedShuffle (physicalPermutation A n) (physicalPermutation B n)).prod
    (Channel.idChannel R)).applyState ρ

/-- Compression preserves the information remaining after shuffling. This
statement allows correlations between the sites of the supported marginal. -/
theorem physicalShuffle_mutualInformation_eq (n : ℕ) (E : Matrix (A × B) (Fin r) ℂ)
    (hE : Eᴴ * E = 1) (D : CMatrix (Fin n → Fin r))
    (ρ : State ((TensorPower A n × TensorPower B n) × R))
    (hρ : ρ.marginalA.matrix = physicalSupport n E * D * (physicalSupport n E)ᴴ) :
    ∃ τ : State ((Fin n → Fin r) × R), τ.marginalA.matrix = D ∧ τ.marginalB = ρ.marginalB ∧
      mutualInformation (physicalShuffledState n ρ) = mutualInformation (shuffledState τ) := by
  obtain ⟨τ, hA, hB, he⟩ := exists_physicalSupport_compression n E hE D ρ hρ
  refine ⟨τ, hA, hB, shuffle_mutual_isometry _ (physicalSupport_isometry n E hE) _ _ ?_⟩
  change ((sharedShuffle (physicalPermutation A n) (physicalPermutation B n)).prod
    (Channel.idChannel R)).map ρ.matrix = _
  rw [he]
  exact physicalShuffle_supported_reference E τ.matrix

/-- The first inequality of Eq. `sm:eq:shuffleinfo` for the physical shuffle.
The number of rows is bounded by the actual rank of the single-pair state. -/
theorem physicalShuffle_mutualInformation_le (n : ℕ) (ω : State (A × B))
    (ρ : State ((TensorPower A n × TensorPower B n) × R))
    (hρ : ρ.marginalA = ω.tensorPowerBipartite n) :
    mutualInformation (physicalShuffledState n ρ) ≤
      Real.logb 2 (Fintype.card (BoundedYoungDiagram ω.matrix.rank n) : ℝ) +
        2 * (⨆ Y : BoundedYoungDiagram ω.matrix.rank n,
          Real.logb 2 (Module.finrank ℂ (DiagramMultiplicity Y) : ℝ)) := by
  obtain ⟨E, M, hE, he⟩ := exists_rank_isometry ω
  obtain ⟨τ, _, _, hτ⟩ := physicalShuffle_mutualInformation_eq n E hE
    (tensorPowMatrixPi M n) ρ
    ((congrArg State.matrix hρ).trans (physicalSupport_target n E ω M he).symm)
  exact hτ.trans_le (shuffle_mutualInformation_le (state_rank_pos ω) τ)

/-- The full logarithmic bound for the physical shuffle, in bits. -/
theorem physicalShuffle_mutualInformation_le_log (n : ℕ) (ω : State (A × B))
    (ρ : State ((TensorPower A n × TensorPower B n) × R))
    (hρ : ρ.marginalA = ω.tensorPowerBipartite n) :
    mutualInformation (physicalShuffledState n ρ) ≤
      ((ω.matrix.rank : ℝ) ^ 2 - 1) * Real.logb 2 ((n : ℝ) + 1) :=
  (physicalShuffle_mutualInformation_le n ω ρ hρ).trans
    (shuffle_dimension_log_le _ n (state_rank_pos ω))

end

end Decoupling.Representation
