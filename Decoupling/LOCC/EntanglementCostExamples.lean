import Decoupling.LOCC.EntanglementCost

/-! # Regression suite for `Decoupling.LOCC.EntanglementCost` -/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology

open Filter QIT

namespace Decoupling.LOCC

noncomputable section

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ σ : State (Prod a b)) :
    0 ≤ preparationErrorAt budget P ρ σ :=
  preparationErrorAt_nonneg budget P ρ σ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ σ : State (Prod a b)) :
    preparationErrorAt budget P ρ σ ≤ 2 :=
  preparationErrorAt_le_two budget P ρ σ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) :
    BddAbove (preparationErrorSetAt budget P ρ) :=
  preparationErrorSetAt_bddAbove budget P ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ σ : State (Prod a b)) :
    preparationErrorAt budget P ρ σ ≤ preparationError budget P ρ :=
  preparationErrorAt_le_preparationError budget P ρ σ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) :
    0 ≤ preparationError budget P ρ :=
  preparationError_nonneg budget P ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ σ : State (Prod a b), preparationErrorAt budget P ρ σ ≤ e) :
    preparationError budget P ρ ≤ e :=
  preparationError_le_of_forall budget P ρ he h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) :
    preparationError budget P ρ ≤ 2 :=
  preparationError_le_two budget P ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) (σ₀ : State (Prod a b)) {e : ℝ}
    (h : ∀ σ : State (Prod a b), preparationErrorAt budget P ρ σ = e) :
    preparationError budget P ρ = e :=
  preparationError_eq_of_forall_eq budget P ρ σ₀ h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) (hP : effectiveChannel budget P = Channel.replacer ρ) :
    preparationError budget P ρ = 0 :=
  preparationError_eq_zero_of_effectiveChannel_eq_replacer budget P ρ hP

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (ρ : State (Prod a b)) :
    (preparationErrorSet (a := a) (b := b) budget ρ).Nonempty :=
  preparationErrorSet_nonempty budget ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (ρ : State (Prod a b)) :
    BddBelow (preparationErrorSet (a := a) (b := b) budget ρ) :=
  preparationErrorSet_bddBelow budget ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (ρ : State (Prod a b)) :
    0 ≤ operationalPreparationError budget ρ :=
  operationalPreparationError_nonneg budget ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) :
    operationalPreparationError budget ρ ≤ preparationError budget P ρ :=
  operationalPreparationError_le_preparationError budget P ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (ρ : State (Prod a b)) {e : ℝ}
    (h : ∀ P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b,
      e ≤ preparationError budget P ρ) :
    e ≤ operationalPreparationError budget ρ :=
  le_operationalPreparationError budget ρ h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (ρ : State (Prod a b)) :
    operationalPreparationError budget ρ ≤ 2 :=
  operationalPreparationError_le_two budget ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (σ : State a) (ξ : State b) :
    operationalPreparationError 0 (σ.prod ξ) = 0 :=
  operationalPreparationError_product_zero σ ξ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n budget : ℕ) (ρ : State (Prod a b))
    (P : MultiRoundLOCC
      (Prod (TensorPower a n) (BellHalf budget))
      (Prod (TensorPower b n) (BellHalf budget))
      (TensorPower a n) (TensorPower b n))
    (σ : State (Prod (TensorPower a n) (TensorPower b n))) :
    iidPreparationErrorAt n budget ρ P σ =
      preparationErrorAt budget P (ρ.tensorPowerBipartite n) σ := rfl

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n budget : ℕ) (ρ : State (Prod a b)) :
    0 ≤ iidOperationalPreparationError n budget ρ :=
  iidOperationalPreparationError_nonneg n budget ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n budget : ℕ) (ρ : State (Prod a b)) :
    iidOperationalPreparationError n budget ρ ≤ 2 :=
  iidOperationalPreparationError_le_two n budget ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) :
    entanglementCost ρ = sInf {r : ℝ≥0∞ | achievablePrepRate ρ r} :=
  entanglementCost_eq_sInf ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {r r' : ℝ≥0∞} (hrr' : r ≤ r')
    (h : achievablePrepRate ρ r) :
    achievablePrepRate ρ r' :=
  achievablePrepRate_mono hrr' h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {r : ℝ≥0∞} (h : achievablePrepRate ρ r) :
    entanglementCost ρ ≤ r :=
  entanglementCost_le_of_achievablePrepRate h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {q : ℝ≥0∞}
    (h : ∀ r : ℝ≥0∞, achievablePrepRate ρ r → q ≤ r) :
    q ≤ entanglementCost ρ :=
  le_entanglementCost h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {budget : ℕ → ℕ}
    {P : ∀ n : ℕ, MultiRoundLOCC
      (Prod (TensorPower a n) (BellHalf (budget n)))
      (Prod (TensorPower b n) (BellHalf (budget n)))
      (TensorPower a n) (TensorPower b n)}
    (herr : Tendsto (fun n : ℕ =>
      preparationError (budget n) (P n) (ρ.tensorPowerBipartite n)) atTop (𝓝 0))
    {r : ℝ≥0∞}
    (hrate : ∀ᶠ n : ℕ in atTop, (budget n : ℝ≥0∞) ≤ r * (n : ℝ≥0∞)) :
    entanglementCost ρ ≤ r :=
  entanglementCost_le_of_protocols herr hrate

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {budget : ℕ → ℕ}
    {P : ∀ n : ℕ, MultiRoundLOCC
      (Prod (TensorPower a n) (BellHalf (budget n)))
      (Prod (TensorPower b n) (BellHalf (budget n)))
      (TensorPower a n) (TensorPower b n)}
    (herr : Tendsto (fun n : ℕ =>
      preparationError (budget n) (P n) (ρ.tensorPowerBipartite n)) atTop (𝓝 0))
    {r : ℝ} (hr0 : 0 ≤ r)
    (hrate : ∀ᶠ n : ℕ in atTop, (budget n : ℝ) ≤ r * (n : ℝ)) :
    entanglementCost ρ ≤ ENNReal.ofReal r :=
  entanglementCost_le_of_protocols_ofReal herr hr0 hrate

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) :
    0 ≤ entanglementCost ρ :=
  entanglementCost_nonneg ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) :
    entanglementCost ρ ≤ ⊤ :=
  entanglementCost_le_top ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)}
    (h : ∀ r : ℝ≥0∞, r ≠ ⊤ → ¬ achievablePrepRate ρ r) :
    entanglementCost ρ = ⊤ :=
  entanglementCost_eq_top_of_forall_not_achievable h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (h : achievablePrepRate ρ 0) :
    entanglementCost ρ = 0 :=
  entanglementCost_eq_zero_of_achievablePrepRate_zero h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (σ : State a) (ξ : State b) :
    preparationError 0 (productPreparationProtocol 0 σ ξ) (σ.prod ξ) = 0 :=
  preparationError_eq_zero_of_effectiveChannel_eq_replacer 0
    (productPreparationProtocol 0 σ ξ) (σ.prod ξ)
    (productPreparationProtocol_effectiveChannel 0 σ ξ)

end

end Decoupling.LOCC
