import Decoupling.LOCC.Operational

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (τ : State (Prod a b)) :
    (appendBellResource (a := a) (b := b) budget).applyState τ =
      (τ.prod (bellResource budget)).reindex (resourceInputEquiv a b (BellHalf budget)) := by
  exact appendBellResource_applyState budget τ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (τ : State (Prod a b)) :
    (effectiveChannel budget (identityProtocol (a := a) (b := b) budget)).applyState τ = τ := by
  exact identityProtocol_effectiveChannel_applyState budget τ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) :
    protocolError budget P ρ = sSup (extensionErrorSet (effectiveChannel budget P) ρ) := by
  exact protocolError_eq_sSup_extensionErrorSet budget P ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (ρ : State (Prod a b)) :
    (protocolErrorSet (a := a) (b := b) budget ρ).Nonempty := by
  exact protocolErrorSet_nonempty budget ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (ρ : State (Prod a b)) :
    BddBelow (protocolErrorSet (a := a) (b := b) budget ρ) := by
  exact protocolErrorSet_bddBelow budget ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) :
    0 ≤ protocolError budget P ρ ∧ protocolError budget P ρ ≤ 2 := by
  exact ⟨protocolError_nonneg budget P ρ, protocolError_le_two budget P ρ⟩

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (ρ : State (Prod a b)) :
    0 ≤ operationalError budget ρ ∧ operationalError budget ρ ≤ 2 := by
  exact ⟨operationalError_nonneg budget ρ, operationalError_le_two budget ρ⟩

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) :
    operationalError budget ρ ≤ protocolError budget P ρ := by
  exact operationalError_le_protocolError budget P ρ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (ρ : State (Prod a b)) (e : ℝ)
    (h : ∀ P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b,
      e ≤ protocolError budget P ρ) :
    e ≤ operationalError budget ρ := by
  exact le_operationalError budget ρ h

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n budget : ℕ) (ρ : State (Prod a b)) :
    iidOperationalError n budget ρ =
      operationalError (a := TensorPower a n) (b := TensorPower b n)
        budget (ρ.tensorPowerBipartite n) := by
  rfl

end

end Decoupling.LOCC
