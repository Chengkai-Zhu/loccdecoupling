import Decoupling.Representation.ShufflePurification
import Decoupling.Representation.ShuffleSSA

/-! # The mutual information bound from the square-root purification -/

open QIT

namespace Decoupling.Representation

variable {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

/-- Strong subadditivity bounds the original mutual information by the entropy
of the square-root purification across the cut between the two systems. -/
theorem shuffle_mutual_le_sqrt (ρ : State (X × R)) :
    mutualInformation ρ ≤ (crossState ρ).vonNeumann := by
  have h := shuffle_mutual_le_cross (shufflePurification ρ) (shufflePurification_entropy ρ)
  rw [shufflePurification_marginalA] at h
  exact h

end Decoupling.Representation
