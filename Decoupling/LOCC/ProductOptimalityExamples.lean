import Decoupling.LOCC.ProductOptimality

/-! # Regression suite for `Decoupling.LOCC.ProductOptimality` -/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology

open Filter QIT

namespace Decoupling.LOCC

noncomputable section

/-- On two-qubit labels, the cut rearrangement exchanges the middle two
factors: `((a₁, b₁), (a₂, b₂)) ↦ ((a₁, a₂), (b₁, b₂))`. -/
example :
    productOptimalityCutEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2)
        (((0 : Fin 2), 0), (1, 1)) = ((0, 1), (0, 1)) := rfl

example :
    (productOptimalityCutEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2)).symm
        ((0, 1), (0, 1)) = (((0 : Fin 2), 0), (1, 1)) := rfl

example :
    (productOptimalityCutEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2)).symm.trans
        (productOptimalityCutEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2)) =
      Equiv.refl _ := by
  apply Equiv.ext
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rfl

/-- On `n = 0` copies the reference regrouping is trivial. -/
example :
    productOptimalityRefEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2) 0
      (PUnit.unit, PUnit.unit) =
        ((PUnit.unit, PUnit.unit), (PUnit.unit, PUnit.unit)) := rfl

/-- The maximally entangled two-qubit state used in the concrete instance. -/
private def twoQubitBell : State (Prod (Fin 2) (Fin 2)) :=
  State.maximallyEntangled (Equiv.refl (Fin 2))

/-- The main corollary, instantiated with the maximally entangled two-qubit
state pairs; the Eq. `eq:free` hypothesis remains an explicit assumption. -/
example
    (hfree : eqFree ((twoQubitBell.prod twoQubitBell).marginalA)) :
    entanglementCost
        (((twoQubitBell.prod twoQubitBell).marginalA.prod
            (twoQubitBell.prod twoQubitBell).marginalB).reindex
          (productOptimalityCutEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2)))
      ≤ entanglementCost
        (((twoQubitBell.prod twoQubitBell).reindex
          (productOptimalityCutEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2)))) :=
  entanglementCost_productOptimality _ hfree

/-- General statement of Corollary `cor:po`. -/
example {a₁ b₁ a₂ b₂ : Type}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (ω : State (Prod (Prod a₁ b₁) (Prod a₂ b₂)))
    (hfree : eqFree ω.marginalA) :
    entanglementCost ((ω.marginalA.prod ω.marginalB).reindex
        (productOptimalityCutEquiv a₁ b₁ a₂ b₂))
      ≤ entanglementCost (ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) :=
  entanglementCost_productOptimality ω hfree

/-- The auxiliary rate-above-cost lemma. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) {r : ℝ≥0∞} (hr : entanglementCost ρ < r) :
    achievablePrepRate ρ r :=
  achievablePrepRate_of_lt_entanglementCost ρ hr

end

end Decoupling.LOCC

#print axioms Decoupling.LOCC.achievablePrepRate_of_lt_entanglementCost
#print axioms Decoupling.LOCC.entanglementCost_productOptimality
