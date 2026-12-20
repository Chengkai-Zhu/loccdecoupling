import Decoupling.LOCC.ConversionCoordinates
import Decoupling.LOCC.ConversionShuffle

open Decoupling.Converse
open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

variable {q : ℕ}

theorem pairMarginal_permute (ω : State (TensorPower a q × TensorPower b q))
    (π : Equiv.Perm (Fin q)) (i : Fin q) :
    pairMarginal a b i (ω.reindex ((permEquiv q π).prodCongr (permEquiv q π))) =
      pairMarginal a b (π⁻¹ i) ω := by
  let E := (permEquiv (a := a) q π).prodCongr (permEquiv (a := b) q π)
  have read (z : TensorPower a q × TensorPower b q) (j : Fin q) :
      pairCoord j (E z) = pairCoord (π⁻¹ j) z := by
    simp [pairCoord, E]
  have write (z : TensorPower a q × TensorPower b q) (v : a × b) :
      E (pairWrite (π⁻¹ i) z v) = pairWrite i (E z) v := by
    apply pairCoord_ext
    intro j
    rw [read, pairCoord_write, pairCoord_write, read]
    simp only [(π⁻¹).injective.eq_iff]
  apply State.ext
  ext u v
  rw [pairMarginal_coordinate, pairMarginal_coordinate, ← Equiv.sum_comp E]
  apply Finset.sum_congr rfl
  intro z _
  change (if pairCoord i (E z) = u then ω.matrix (E.symm (E z))
    (E.symm (pairWrite i (E z) v)) else 0) = _
  rw [read, ← write, E.symm_apply_apply, E.symm_apply_apply]

/-- All positions share the same marginal after one public permutation.
The full trace error of that marginal is bounded by the original maximum. -/
theorem conversionSymmetrize (σ : State (a × b)) (hq : 0 < q)
    (ω : State (TensorPower a q × TensorPower b q)) :
    ∃ (τ : State (TensorPower a q × TensorPower b q)) (μ : State (a × b)),
      ConversionStep 0 0 ω τ ∧ (∀ i : Fin q, pairMarginal a b i τ = μ) ∧
      μ.traceNormDistance σ ≤ marginalError σ ω := by
  obtain ⟨τ, ht, he⟩ := exists_conversionShuffle ω
  let p := uniformPermScalar q
  have hp : 0 ≤ p := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hs : (∑ _ : Equiv.Perm (Fin q), p) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hm (i : Fin q) : (pairMarginal a b i τ).matrix =
      ∑ π : Equiv.Perm (Fin q), (p : ℂ) • (pairMarginal a b (π⁻¹ i) ω).matrix := by
    change (pairMarginalChannel a b q i).map τ.matrix = _
    rw [he, map_sum]
    apply Finset.sum_congr rfl
    intro π _
    rw [map_smul, ← pairMarginal_permute ω π i]
    rfl
  let j : Fin q := ⟨0,hq⟩
  refine ⟨τ, pairMarginal a b j τ, ht, ?_, ?_⟩
  · intro i
    apply State.ext
    rw [hm, hm]
    apply Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i j))
    intro π
    simp [Equiv.Perm.mul_apply]
  let Δ := fun π : Equiv.Perm (Fin q) ↦ (pairMarginal a b (π⁻¹ j) ω).matrix - σ.matrix
  have hd : (pairMarginal a b j τ).matrix - σ.matrix =
      ∑ π, (p : ℂ) • Δ π := by
    simp only [hm, Δ, smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_smul]
  change traceNorm ((pairMarginal a b j τ).matrix - σ.matrix) ≤ _
  rw [hd]
  refine (traceNorm_sum_le_sum_traceNorm _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin q), p * marginalError σ ω := by
      apply Finset.sum_le_sum
      intro π _
      rw [traceNorm_real_smul_eq hp]
      apply mul_le_mul_of_nonneg_left _ hp
      exact le_csSup (Set.finite_range _).bddAbove ⟨π⁻¹ j, rfl⟩
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

end
end Decoupling.LOCC
