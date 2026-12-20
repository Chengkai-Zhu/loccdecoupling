import Decoupling.LOCC.MixedRay

open QIT
open scoped ComplexOrder
namespace Decoupling.LOCC
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (σ ξ : State (a × b)) (hξ : ξ.matrix.PosDef) :
    SchmittSutterNear σ ↔ ∀ η : ℝ, 0 < η → ∀ δ : ℝ, 0 < δ →
      ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < δ ∧
        ∃ κ : ℝ, κ < η ∧ MixedRepair (convexMix p p.2.1 p.2.2 σ ξ) σ κ :=
  schmittSutterNear_iff_ray σ ξ hξ

example {σ ξ ζ : State (a × b)} (hξ : ξ.matrix.PosDef)
    (h : MixedRayRepair σ ξ) : MixedRayRepair σ ζ :=
  (h.near hξ).ray ζ

#print axioms MixedRepair.then
#print axioms mixedRay_distance
#print axioms SchmittSutterNear.ray
#print axioms MixedRayRepair.near
#print axioms schmittSutterNear_iff_ray

end Decoupling.LOCC
