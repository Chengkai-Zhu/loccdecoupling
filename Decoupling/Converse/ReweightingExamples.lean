import Decoupling.Converse.Reweighting

/-!
# Regression checks for `Decoupling.Converse.Reweighting`

Every exported theorem of the reweighting module is re-proved here by `exact`.
The `#print axioms` lines at the end record the kernel axiom dependencies of
all exported theorems.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

open QIT
open Matrix
open Decoupling.LOCC
open Decoupling.Converse

namespace Decoupling.Converse.Examples

section Regression

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

/-- Classical record of the ensemble index preserves the system marginal. -/
example (E : Ensemble ι X) :
    (ensembleRecordState E).marginalB = E.averageState :=
  ensembleRecordState_marginalB E

/-- Step 1: the extension error of the classical record. -/
example (E : Ensemble ι X) (R : Channel X X) :
    extensionError R E.averageState (ensembleRecordState E) =
      ∑ z, (E.probs z : ℝ) *
        traceNorm ((R.applyState (E.states z)).matrix - E.averageState.matrix) :=
  extensionError_ensembleRecordState E R

/-- Step 1: recorded-index error is bounded by the worst-case extension error. -/
example (E : Ensemble ι X) (R : Channel X X) :
    (∑ z, (E.probs z : ℝ) *
        traceNorm ((R.applyState (E.states z)).matrix - E.averageState.matrix)) ≤
      sSup (extensionErrorSet R E.averageState) :=
  classicalRecordError_le_sSup E R

/-- The second moment is nonnegative. -/
example (E : Ensemble ι X) (W : ι → ℝ) :
    0 ≤ reweightSecondMoment E W :=
  reweightSecondMoment_nonneg E W

/-- Because `E W = 1`, the second moment is at least one. -/
example (E : Ensemble ι X) (W : ι → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hWsum : ∑ z, (E.probs z : ℝ) * W z = 1) :
    1 ≤ reweightSecondMoment E W :=
  one_le_reweightSecondMoment E W hW hWsum

/-- Eq. `sm:eq:reweight` for any channel `R`. -/
example (E : Ensemble ι X) (W : ι → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hWsum : ∑ z, (E.probs z : ℝ) * W z = 1) (R : Channel X X) :
    (traceNorm ((R.applyState (reweightedState E W hW hWsum)).matrix -
        E.averageState.matrix)) ^ 2
      ≤ 2 * reweightSecondMoment E W * sSup (extensionErrorSet R E.averageState) :=
  reweighting_inequality E W hW hWsum R

/-- A one-bit extension preserves the system marginal. -/
example (E : Ensemble ι X) (bit : ι → Bool) :
    (oneBitExtensionState E bit).marginalB = E.averageState :=
  oneBitExtensionState_marginalB E bit

/-- A one-bit extension is block diagonal in the computational bit basis. -/
example (E : Ensemble ι X) (bit : ι → Bool) :
    IsBlockDiagonalBit (oneBitExtensionState E bit) :=
  oneBitExtensionState_isBlockDiagonalBit E bit

/-- The one-bit error set is contained in the full extension error set. -/
example (R : Channel X X) (ρ : State X) :
    oneBitExtensionErrorSet R ρ ⊆ extensionErrorSet R ρ :=
  oneBitExtensionErrorSet_subset R ρ

/-- The one-bit error set is nonempty. -/
example (E : Ensemble ι X) (R : Channel X X) :
    (oneBitExtensionErrorSet R E.averageState).Nonempty :=
  oneBitExtensionErrorSet_nonempty E R

/-- The one-bit error set is bounded above. -/
example (E : Ensemble ι X) (R : Channel X X) :
    BddAbove (oneBitExtensionErrorSet R E.averageState) :=
  oneBitExtensionErrorSet_bddAbove E R

/-- The one-bit extension error is the sum of the block trace norms. -/
example (E : Ensemble ι X) (bit : ι → Bool) (R : Channel X X) :
    extensionError R E.averageState (oneBitExtensionState E bit) =
      ∑ b : Bool, traceNorm (bitDeltaBlock E R bit b) :=
  extensionError_oneBitExtensionState E bit R

/-- The per-channel one-bit refinement: for every channel there is a
classical one-bit extension attaining at least `‖R(β) − α‖₁² / (2 V)`. -/
example (E : Ensemble ι X) (W : ι → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hWsum : ∑ z, (E.probs z : ℝ) * W z = 1) (R : Channel X X) :
    ∃ τ : State (Prod Bool X),
      IsBlockDiagonalBit τ ∧ τ.marginalB = E.averageState ∧
      (traceNorm ((R.applyState (reweightedState E W hW hWsum)).matrix -
          E.averageState.matrix)) ^ 2 / (2 * reweightSecondMoment E W)
        ≤ extensionError R E.averageState τ :=
  exists_oneBitExtension_error_ge E W hW hWsum R

/-- Eq. `sm:eq:reweight` with the supremum taken over classical one-bit
extensions. -/
example (E : Ensemble ι X) (W : ι → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hWsum : ∑ z, (E.probs z : ℝ) * W z = 1) (R : Channel X X) :
    (traceNorm ((R.applyState (reweightedState E W hW hWsum)).matrix -
        E.averageState.matrix)) ^ 2
      ≤ 2 * reweightSecondMoment E W * sSup (oneBitExtensionErrorSet R E.averageState) :=
  reweighting_inequality_oneBit E W hW hWsum R

/-- The one-bit supremum is at most the full worst-case extension error. -/
example (E : Ensemble ι X) (R : Channel X X) :
    sSup (oneBitExtensionErrorSet R E.averageState) ≤
      sSup (extensionErrorSet R E.averageState) :=
  oneBitExtension_sSup_le E R

/-- Eq. `sm:eq:reweight` for an arbitrary channel on the `n` pairs. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℕ) (ρ : State (Prod a b))
    (R : Channel (Prod (TensorPower a n) (TensorPower b n))
      (Prod (TensorPower a n) (TensorPower b n)))
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (E : Ensemble κ (Prod (TensorPower a n) (TensorPower b n)))
    (hE : E.averageState = ρ.tensorPowerBipartite n)
    (W : κ → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hWsum : ∑ z, (E.probs z : ℝ) * W z = 1) :
    (traceNorm ((R.applyState (reweightedState E W hW hWsum)).matrix -
        (ρ.tensorPowerBipartite n).matrix)) ^ 2
      ≤ 2 * reweightSecondMoment E W *
          sSup (extensionErrorSet R (ρ.tensorPowerBipartite n)) :=
  reweighting_inequality_tensorPower n ρ R E hE W hW hWsum

/-- Eq. `sm:eq:reweight` in terms of the operational `protocolError`. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n budget : ℕ) (ρ : State (Prod a b))
    (P : MultiRoundLOCC (Prod (TensorPower a n) (BellHalf budget))
      (Prod (TensorPower b n) (BellHalf budget)) (TensorPower a n) (TensorPower b n))
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (E : Ensemble κ (Prod (TensorPower a n) (TensorPower b n)))
    (hE : E.averageState = ρ.tensorPowerBipartite n)
    (W : κ → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hWsum : ∑ z, (E.probs z : ℝ) * W z = 1) :
    (traceNorm (((effectiveChannel budget P).applyState
          (reweightedState E W hW hWsum)).matrix -
        (ρ.tensorPowerBipartite n).matrix)) ^ 2
      ≤ 2 * reweightSecondMoment E W *
          protocolError budget P (ρ.tensorPowerBipartite n) :=
  reweighting_inequality_protocolError n budget ρ P E hE W hW hWsum

end Regression

end Decoupling.Converse.Examples

#print axioms Decoupling.Converse.ensembleRecordState_marginalB
#print axioms Decoupling.Converse.extensionError_ensembleRecordState
#print axioms Decoupling.Converse.classicalRecordError_le_sSup
#print axioms Decoupling.Converse.reweightSecondMoment_nonneg
#print axioms Decoupling.Converse.one_le_reweightSecondMoment
#print axioms Decoupling.Converse.reweighting_inequality
#print axioms Decoupling.Converse.oneBitExtensionState_marginalB
#print axioms Decoupling.Converse.oneBitExtensionState_isBlockDiagonalBit
#print axioms Decoupling.Converse.oneBitExtensionErrorSet_subset
#print axioms Decoupling.Converse.oneBitExtensionErrorSet_nonempty
#print axioms Decoupling.Converse.oneBitExtensionErrorSet_bddAbove
#print axioms Decoupling.Converse.extensionError_oneBitExtensionState
#print axioms Decoupling.Converse.exists_oneBitExtension_error_ge
#print axioms Decoupling.Converse.reweighting_inequality_oneBit
#print axioms Decoupling.Converse.oneBitExtension_sSup_le
#print axioms Decoupling.Converse.reweighting_inequality_tensorPower
#print axioms Decoupling.Converse.reweighting_inequality_protocolError
