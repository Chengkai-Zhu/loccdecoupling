import Decoupling.Achievability.PhysicalCriterion

open QIT Decoupling.LOCC
namespace Decoupling.Achievability

example (σ : State (Fin 3)) (hp : 0 < stateLeastEigenvalue σ (by decide))
    :
      0 < decoderRate (stateLeastEigenvalue σ (by decide)) ∧
      0 < tailPrefactor 3 (stateLeastEigenvalue σ (by decide)) := by
  exact ⟨decoderRate_pos hp,tailPrefactor_pos _ hp⟩

#print axioms supported_protocol
#print axioms eqFree_of_detection_and_wiring
#print axioms eqFree_of_blocks_and_wiring

end Decoupling.Achievability
