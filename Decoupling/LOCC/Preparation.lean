import Decoupling.LOCC.Operational
import QIT.Coding.EntanglementAssisted.Renyi.Petz.Additivity

/-!
# Exact local preparation and zero operational error

A product state can be prepared by two independent local replacer channels.
This gives an exact zero-error, zero-Bell-resource point for the general
adaptive multi-round LOCC operational problem.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

private theorem channel_ext_map {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {R S : Channel a b} (h : R.map = S.map) : R = S := by
  cases R
  cases S
  cases h
  rfl

private theorem replacer_map_single
    {a c : Type} [Fintype a] [DecidableEq a] [Fintype c] [DecidableEq c]
    (σ : State c) (i i' : a) :
    (Channel.replacer σ).map (Matrix.single i i' (1 : ℂ)) =
      if i = i' then σ.matrix else 0 := by
  rw [Channel.replacer_map, trace_single_one]
  split_ifs <;> simp

/-- A product of replacer maps discards its input and prepares the product matrix. -/
theorem replacer_prod_map
    {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (σ : State c) (ξ : State d) (X : CMatrix (Prod a b)) :
    MatrixMap.kron (Channel.replacer σ).map (Channel.replacer ξ).map X =
      X.trace • (σ.prod ξ).matrix := by
  classical
  ext x y
  change (∑ j : b, ∑ j' : b, ∑ i : a, ∑ i' : a,
    X (i, j) (i', j') *
      (Channel.replacer σ).map (Matrix.single i i' (1 : ℂ)) x.1 y.1 *
      (Channel.replacer ξ).map (Matrix.single j j' (1 : ℂ)) x.2 y.2) =
    X.trace • (σ.matrix x.1 y.1 * ξ.matrix x.2 y.2)
  simp only [replacer_map_single]
  simp only [Matrix.ite_apply, ite_mul, mul_ite]
  simp [Matrix.trace, Fintype.sum_prod_type, mul_assoc]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

/-- A product of replacers prepares the product state from any normalized input. -/
theorem replacer_prod_applyState
    {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (σ : State c) (ξ : State d) (τ : State (Prod a b)) :
    ((Channel.replacer σ).prod (Channel.replacer ξ)).applyState τ = σ.prod ξ := by
  apply State.ext
  change MatrixMap.kron (Channel.replacer σ).map (Channel.replacer ξ).map τ.matrix =
    (σ.prod ξ).matrix
  rw [replacer_prod_map, τ.trace_eq_one, one_smul]

/-- An exact effective replacer gives zero error for an adaptive LOCC protocol. -/
theorem protocolError_eq_zero_of_effectiveChannel_eq_replacer
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) (hP : effectiveChannel budget P = Channel.replacer ρ) :
    protocolError budget P ρ = 0 := by
  unfold protocolError
  rw [hP]
  exact canonicalPurificationError_replacer _

/-- Existence of an exact LOCC preparation protocol forces zero operational error. -/
theorem operationalError_eq_zero_of_exists_exactPreparation
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (ρ : State (Prod a b))
    (h : ∃ P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b,
      effectiveChannel budget P = Channel.replacer ρ) :
    operationalError budget ρ = 0 := by
  obtain ⟨P, hP⟩ := h
  apply le_antisymm
  · rw [← protocolError_eq_zero_of_effectiveChannel_eq_replacer budget P ρ hP]
    exact operationalError_le_protocolError budget P ρ
  · exact operationalError_nonneg budget ρ

/-- Two terminal local replacers prepare a prescribed product state. -/
def productPreparationProtocol {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (σ : State a) (ξ : State b) :
    MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b :=
  .terminal (Channel.replacer σ) (Channel.replacer ξ)

/-- The physical Bell resource is discarded, and the target product state is prepared. -/
theorem productPreparationProtocol_effectiveChannel
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (σ : State a) (ξ : State b) :
    effectiveChannel budget (productPreparationProtocol budget σ ξ) =
      Channel.replacer (σ.prod ξ) := by
  apply channel_ext_map
  ext X x y
  change MatrixMap.kron (Channel.replacer σ).map (Channel.replacer ξ).map
      ((appendBellResource budget).map X) x y =
    (Channel.replacer (σ.prod ξ)).map X x y
  rw [replacer_prod_map, (appendBellResource budget).tracePreserving,
    Channel.replacer_map]

@[simp] theorem productPreparationProtocol_effectiveChannel_applyState
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (σ : State a) (ξ : State b) (τ : State (Prod a b)) :
    (effectiveChannel budget (productPreparationProtocol budget σ ξ)).applyState τ =
      σ.prod ξ := by
  rw [productPreparationProtocol_effectiveChannel, Channel.replacer_applyState]

/-- The exact local-preparation protocol has zero full trace-norm error. -/
theorem productPreparationProtocol_protocolError
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (σ : State a) (ξ : State b) :
    protocolError budget (productPreparationProtocol budget σ ξ) (σ.prod ξ) = 0 := by
  exact protocolError_eq_zero_of_effectiveChannel_eq_replacer _ _ _
    (productPreparationProtocol_effectiveChannel budget σ ξ)

/-- Product states have zero optimal operational error even with no Bell pairs. -/
theorem operationalError_product_zero
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (σ : State a) (ξ : State b) : operationalError 0 (σ.prod ξ) = 0 := by
  exact operationalError_eq_zero_of_exists_exactPreparation 0 _
    ⟨productPreparationProtocol 0 σ ξ, productPreparationProtocol_effectiveChannel 0 σ ξ⟩

/-- Every IID product state has zero operational error at zero Bell budget. -/
theorem iidOperationalError_product_zero
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℕ) (σ : State a) (ξ : State b) :
    iidOperationalError n 0 (σ.prod ξ) = 0 := by
  unfold iidOperationalError
  rw [State.prod_tensorPowerBipartite]
  exact operationalError_product_zero _ _

end

end Decoupling.LOCC
