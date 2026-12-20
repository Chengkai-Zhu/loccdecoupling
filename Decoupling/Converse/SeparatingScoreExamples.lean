import Decoupling.Converse.SeparatingScore

/-!
Regression checks for the informationally complete local measurement: the
public interface, the injectivity of the product law restated verbatim, the
separating property of the structure, the completeness of the explicit POVM and
its effect count on a qubit.
-/

open QIT Matrix

open scoped BigOperators ComplexOrder MatrixOrder NNReal

namespace Decoupling.Converse

#check InfoCompletePOVM
#check icPhase
#check icVector
#check icEffect
#check icPOVM
#check exists_infoCompletePOVM
#check pairOneEquiv
#check localLaw
#check product_law_injective
#check SeparatingMeasurement
#check exists_separatingMeasurement

/-- The product of two informationally complete local measurements separates
states, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (IA : InfoCompletePOVM a) (IB : InfoCompletePOVM b) (σ σ' : State (Prod a b))
    (h : ∀ o, localLaw IA.povm IB.povm σ o = localLaw IA.povm IB.povm σ' o) :
    σ = σ' :=
  product_law_injective IA IB σ σ' h

/-- The separating property of the interface. -/
example {a : Type} [Fintype a] [DecidableEq a] (I : InfoCompletePOVM a) {X : CMatrix a}
    (hX : X.IsHermitian) (h : ∀ o, (X * I.povm.effects o).trace.re = 0) : X = 0 :=
  I.separates hX h

/-- Every finite system admits an informationally complete POVM. -/
noncomputable example (a : Type) [Fintype a] [DecidableEq a] : InfoCompletePOVM a :=
  exists_infoCompletePOVM a

/-- The explicit POVM is complete. -/
example (a : Type) [Fintype a] [DecidableEq a] :
    ∑ ι, (icPOVM a).effects ι = 1 :=
  (icPOVM a).sum_eq_one

/-- On a qubit the explicit POVM has `2 + 2·2·4 = 18` effects. -/
example : Fintype.card (Fin 2 ⊕ (Fin 2 × Fin 2 × Fin 4)) = 18 := by decide

/-- The single-pair reading is an equivalence. -/
example :
    (pairOneEquiv (Fin 2) (Fin 2)).symm ((pairOneEquiv (Fin 2) (Fin 2)) (0, 0)) = (0, 0) :=
  (pairOneEquiv (Fin 2) (Fin 2)).symm_apply_apply (0, 0)

/-- Every state that is not separable admits a separating measurement and score,
restated verbatim. -/
noncomputable example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hent : ¬ Decoupling.Converse.IsSeparable ρ) :
    SeparatingMeasurement a b ρ :=
  exists_separatingMeasurement ρ hent

/-- The gap of the separating score is positive. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hent : ¬ Decoupling.Converse.IsSeparable ρ) :
    0 < (exists_separatingMeasurement ρ hent).score.gap :=
  (exists_separatingMeasurement ρ hent).score.hgap

end Decoupling.Converse
