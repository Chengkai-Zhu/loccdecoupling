import QIT.Information.Entropy.EntropyTensorPower
import QIT.Classical.Bridge
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Entropy on the nonzero spectrum

Restricting the diagonal eigenvalue distribution to its support gives a
normalized state with the same entropy and dimension equal to the rank.
-/

open QIT Matrix
open scoped NNReal ComplexOrder MatrixOrder

namespace Decoupling.Representation

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem sum_spectrum_support (ρ : State X) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i : {i // ρ.pos.isHermitian.eigenvalues i ≠ 0},
      f (ρ.pos.isHermitian.eigenvalues i) = ∑ i, f (ρ.pos.isHermitian.eigenvalues i) := by
  let e := ρ.pos.isHermitian.eigenvalues
  have h := Fintype.sum_subtype_add_sum_subtype (fun i ↦ e i ≠ 0) (fun i ↦ f (e i))
  have hz : ∑ i : {i // ¬ e i ≠ 0}, f (e i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [not_not.mp i.property, hf]
  rw [hz, add_zero] at h
  exact h

private theorem spectrum_support_mass (ρ : State X) :
    ∑ i : {i // ρ.pos.isHermitian.eigenvalues i ≠ 0}, ρ.pos.isHermitian.eigenvalues i = 1 := by
  refine (sum_spectrum_support ρ id rfl).trans ?_
  have hc : (∑ i, ((ρ.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) = 1 :=
    ρ.pos.isHermitian.trace_eq_sum_eigenvalues.symm.trans ρ.trace_eq_one
  exact Complex.ofReal_injective (by simpa using hc)

theorem state_rank_pos (ρ : State X) : 0 < ρ.matrix.rank := by
  rw [ρ.pos.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_pos_iff]
  by_contra! h
  have he := spectrum_support_mass ρ
  simp at he

/-- The entropy of a normalized state in bits is bounded by its log rank. -/
theorem vonNeumann_le_log_rank (ρ : State X) :
    ρ.vonNeumann ≤ Real.logb 2 (ρ.matrix.rank : ℝ) := by
  let I := {i // ρ.pos.isHermitian.eigenvalues i ≠ 0}
  let p : I → ℝ≥0 := fun i ↦ ⟨ρ.pos.isHermitian.eigenvalues i, ρ.pos.eigenvalues_nonneg i⟩
  have hp : ∑ i, p i = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_sum, NNReal.coe_one]
    exact spectrum_support_mass ρ
  let σ := QIT.Classical.diagonalState p hp
  have he : σ.vonNeumann = ρ.vonNeumann := by
    rw [State.vonNeumann_eq_neg_sum_xlog2_of_diagonal σ (fun i ↦ (p i : ℝ)) (by
      ext i j
      rw [show σ = QIT.Classical.diagonalState p hp from rfl,
        QIT.Classical.diagonalState_matrix, Matrix.diagonal_apply])]
    exact congrArg Neg.neg (sum_spectrum_support ρ xlog2 (by simp [xlog2]))
  rw [← he, ρ.pos.isHermitian.rank_eq_card_non_zero_eigs]
  exact State.vonNeumann_le_log_card σ

end Decoupling.Representation
