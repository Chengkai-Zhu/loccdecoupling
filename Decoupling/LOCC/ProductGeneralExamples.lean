import Decoupling.LOCC.ProductGeneral

/-! Regression checks for unrestricted product optimality. -/

open QIT
open scoped ENNReal

namespace Decoupling.LOCC

private noncomputable def bell : State (Fin 2 × Fin 2) :=
  State.maximallyEntangled (Equiv.refl (Fin 2))

/-- The original Bell-pair instance needs no decoupling hypothesis. -/
example :
    entanglementCost (((bell.prod bell).marginalA.prod (bell.prod bell).marginalB).reindex
        (productOptimalityCutEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2))) ≤
      entanglementCost ((bell.prod bell).reindex
        (productOptimalityCutEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2))) :=
  entanglementCost_productOptimality_general _

variable {a₁ b₁ a₂ b₂ : Type}
  [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
  [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]

example (ρ : State (a₁ × b₁)) (σ : State (a₂ × b₂))
    (ω : State ((a₁ × b₁) × (a₂ × b₂))) (hρ : ω.marginalA = ρ) (hσ : ω.marginalB = σ) :
    entanglementCost ((ρ.prod σ).reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) ≤
      entanglementCost (ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) :=
  (entanglementCost_product_isLeast ρ σ).2 ⟨ω, hρ, hσ, rfl⟩

example (ω : State ((a₁ × b₁) × (a₂ × b₂))) {R : ℝ≥0∞}
    (hR : entanglementCost (ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) < R) :
    achievablePrepRate ((ω.marginalA.prod ω.marginalB).reindex
      (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) R :=
  achievablePrepRate_productMarginals ω hR

#print axioms Decoupling.LOCC.entanglementCost_productOptimality_general
#print axioms Decoupling.LOCC.achievablePrepRate_productMarginals
#print axioms Decoupling.LOCC.entanglementCost_product_isLeast

end Decoupling.LOCC
