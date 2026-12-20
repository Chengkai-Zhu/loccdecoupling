import Decoupling.Achievability.Universal
import Decoupling.LOCC.ProductOptimality

/-!
# Product optimality for arbitrary bipartite marginals

Corollary `cor:po` across the cut A₁A₂ : B₁B₂. The minimum over all
couplings with the prescribed marginals is attained by their product.
-/

open scoped ENNReal
open QIT Decoupling.Achievability

namespace Decoupling.LOCC

variable {a₁ b₁ a₂ b₂ : Type}
  [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
  [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]

/-- Eq. `eq:po` for a general joint state, using decoupling on the first marginal. -/
theorem entanglementCost_productOptimality_general (ω : State ((a₁ × b₁) × (a₂ × b₂))) :
    entanglementCost ((ω.marginalA.prod ω.marginalB).reindex
        (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) ≤
      entanglementCost (ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) :=
  entanglementCost_productOptimality ω (eqFree_general ω.marginalA)

/-- Every rate strictly above the joint cost suffices to prepare the independent marginals. -/
theorem achievablePrepRate_productMarginals (ω : State ((a₁ × b₁) × (a₂ × b₂))) {R : ℝ≥0∞}
    (hR : entanglementCost (ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) < R) :
    achievablePrepRate ((ω.marginalA.prod ω.marginalB).reindex
      (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) R :=
  achievablePrepRate_of_lt_entanglementCost _
    ((entanglementCost_productOptimality_general ω).trans_lt hR)

/-- For fixed marginals, the product attains the least joint preparation cost. -/
theorem entanglementCost_product_isLeast (ρ : State (a₁ × b₁)) (σ : State (a₂ × b₂)) :
    IsLeast {c | ∃ ω : State ((a₁ × b₁) × (a₂ × b₂)),
        ω.marginalA = ρ ∧ ω.marginalB = σ ∧
        entanglementCost (ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) = c}
      (entanglementCost ((ρ.prod σ).reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂))) := by
  constructor
  · exact ⟨ρ.prod σ, State.ext (State.partialTraceB_prod ρ σ),
      State.ext (State.partialTraceA_prod ρ σ), rfl⟩
  · rintro _ ⟨ω, rfl, rfl, rfl⟩
    exact entanglementCost_productOptimality_general ω

end Decoupling.LOCC
