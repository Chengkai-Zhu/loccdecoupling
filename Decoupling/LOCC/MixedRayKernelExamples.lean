import Decoupling.LOCC.MixedRayKernel

open QIT
open scoped ComplexOrder
namespace Decoupling.LOCC
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (σ : State (a × b)) :
    SchmittSutterNear σ ↔ ∀ ξ : State (a × b), ξ.matrix * σ.matrix = 0 → MixedRayRepair σ ξ := by
  refine ⟨fun h ξ _ ↦ h.ray ξ, fun h ↦ ?_⟩
  by_cases hσ : σ.matrix.PosDef
  · exact schmittSutterNear_posDef σ hσ
  exact (schmittSutterNear_iff_kernel σ hσ).mpr
    (h (mixedKernelState σ hσ) (mixedKernelState_mul σ hσ))

#print axioms mixedKernelProjector_pos
#print axioms mixedKernelProjector_idempotent
#print axioms mixedKernelProjector_mul
#print axioms mixedKernelProjector_fill
#print axioms mixedKernelProjector_trace_pos
#print axioms mixedKernelState_mul
#print axioms mixedKernelProjector_mul_state
#print axioms mixedKernelMix_posDef
#print axioms MixedRayRepair.half
#print axioms schmittSutterNear_iff_kernel

end Decoupling.LOCC
