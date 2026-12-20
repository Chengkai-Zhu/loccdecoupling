import Decoupling.Representation.TensorPowerAction
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Counting coefficients on the lower unitriangular orbit

Each strictly lower entry occurs at most once per tensor factor. Grouping
the resulting monomials by their exponent vectors bounds the orbit span
for every input vector, without a highest-weight hypothesis.
-/

open QIT QIT.TensorPower
open scoped Matrix

namespace Decoupling.Representation
noncomputable section

variable {r n : ℕ}

private abbrev LowerIndex (r : ℕ) := {ij : Fin r × Fin r // ij.2 < ij.1}

private theorem lowerIndex_card (r : ℕ) : Fintype.card (LowerIndex r) = r * (r - 1) / 2 := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun i j : Fin r ↦ j < i),
    Fintype.card_sigma, ← Finset.sum_range_id, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_subtype]
  change (Finset.univ.filter fun j : Fin r ↦ j.val < i.val).card = i.val
  rw [Fin.card_filter_val_lt, min_eq_right i.isLt.le]

private def lowerProfile (x y : Fin n → Fin r) (e : LowerIndex r) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun k ↦ (x k, y k) = e.val).card,
    Nat.lt_succ_of_le (by
      simpa using Finset.card_filter_le Finset.univ (fun k ↦ (x k, y k) = e.val))⟩

private def lowerMonomial (L : CMatrix (Fin r)) (α : LowerIndex r → Fin (n + 1)) : ℂ :=
  ∏ e, L e.val.1 e.val.2 ^ (α e : ℕ)

private theorem lowerEntry (L : CMatrix (Fin r)) (hl : ∀ i j, i < j → L i j = 0)
    (hd : ∀ i, L i i = 1) (i j : Fin r) :
    L i j = (∏ e : LowerIndex r, if (i, j) = e.val then L e.val.1 e.val.2 else 1) *
      (if i < j then 0 else 1) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, hl i j h]
  · have hne : ∀ e : LowerIndex r, (i, i) ≠ e.val := by
      rintro ⟨_, he⟩ rfl
      exact lt_irrefl i he
    simp [hne, hd]
  · rw [ite_eq_right (not_lt_of_ge h.le), mul_one, Finset.prod_eq_single_of_mem
      (⟨(i, j), h⟩ : LowerIndex r) (Finset.mem_univ _)]
    · simp
    · intro e _ he
      exact ite_eq_right fun heq ↦ he (Subtype.ext heq.symm)

private def lowerMask (x y : Fin n → Fin r) : ℂ :=
  ∏ k, if x k < y k then 0 else 1

private theorem lowerTensorEntry (L : CMatrix (Fin r)) (hl : ∀ i j, i < j → L i j = 0)
    (hd : ∀ i, L i i = 1) (x y : Fin n → Fin r) :
    tensorPowMatrixPi L n x y = lowerMonomial L (lowerProfile x y) * lowerMask x y := by
  rw [tensorPowMatrixPi_apply]
  calc
    _ = ∏ k, ((∏ e : LowerIndex r, if (x k, y k) = e.val then L e.val.1 e.val.2 else 1) *
        (if x k < y k then 0 else 1)) := Finset.prod_congr rfl fun k _ ↦ lowerEntry L hl hd _ _
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_comm]
      simp only [← Finset.prod_filter, Finset.prod_const, lowerMonomial, lowerProfile, lowerMask]

private def lowerCoefficient (v : WordSpace r n) (α : LowerIndex r → Fin (n + 1)) :
    WordSpace r n :=
  fun x ↦ ∑ y, if α = lowerProfile x y then lowerMask x y * v y else 0

private theorem lowerOrbitExpansion (v : WordSpace r n) (L : CMatrix (Fin r))
    (hl : ∀ i j, i < j → L i j = 0) (hd : ∀ i, L i i = 1) :
    tensorPowMatrixPi L n *ᵥ v =
      ∑ α : LowerIndex r → Fin (n + 1), lowerMonomial L α • lowerCoefficient v α := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    lowerCoefficient, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, lowerTensorEntry L hl hd, mul_assoc]

/-- The span of a lower unitriangular orbit in the tensor power has dimension
at most `(n+1)^(r*(r-1)/2)`, including rank zero and tensor degree zero. -/
theorem lower_orbit_finrank_le (v : WordSpace r n) :
    Module.finrank ℂ (Submodule.span ℂ {w : WordSpace r n | ∃ L : CMatrix (Fin r),
      (∀ i j, i < j → L i j = 0) ∧ (∀ i, L i i = 1) ∧ w = tensorPowMatrixPi L n *ᵥ v}) ≤
      (n + 1) ^ (r * (r - 1) / 2) := by
  refine le_trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_))
    ((finrank_range_le_card (R := ℂ) (lowerCoefficient v)).trans ?_)
  · rintro w ⟨L, hl, hd, rfl⟩
    rw [lowerOrbitExpansion v L hl hd]
    exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self α))
  · simp [lowerIndex_card]

end
end Decoupling.Representation
