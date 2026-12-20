import Decoupling.Achievability.UniversalReduction

open QIT Decoupling.LOCC
namespace Decoupling.Achievability

example (ρ : State (Fin 2 × Fin 3))
    (hd : ∀ (r : ℕ) (hr : 2 ≤ r) (σ : State (Fin r)), 0 < stateLeastEigenvalue σ (by omega) →
      DetectsFailure hr σ (sphereControl_polarControl r)) : eqFree ρ :=
  eqFree_of_detection ρ fun r hr σ hp ↦ ⟨_,hd r hr σ hp⟩

#print axioms decoderWiring_exists
#print axioms eqFree_of_support_detection
#print axioms eqFree_of_support_blocks
#print axioms eqFree_of_detection
#print axioms eqFree_of_tailBlocks

end Decoupling.Achievability
