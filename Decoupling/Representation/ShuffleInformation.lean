import Decoupling.Representation.ShuffleEntropyRank
import Decoupling.Representation.ShuffleRank
import Decoupling.Representation.ShufflePurificationBound
import Decoupling.Representation.ShuffleCommutant
import Decoupling.Representation.SchurWeyl

/-!
# Mutual information after the permutation shuffle

The entropy of the square-root purification is bounded by the logarithm of
the dimension of the commutant. Its faithful action on multiplicity spaces
gives a sum of squared dimensions. Bounding the sum by its largest term times
the number of diagrams yields the first inequality of Eq. `sm:eq:shuffleinfo`.
-/

open QIT

namespace Decoupling.Representation

variable {r n : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- A bound retaining the individual Schur–Weyl multiplicities. -/
theorem shuffle_mutualInformation_le_log_sum (ρ : State ((Fin n → Fin r) × R)) :
    mutualInformation (shuffledState ρ) ≤
      Real.logb 2 ((∑ Y : BoundedYoungDiagram r n,
        Module.finrank ℂ (DiagramMultiplicity Y) ^ 2 : ℕ) : ℝ) := by
  have h := (shuffled_cross_rank_le ρ).trans (permutationCommutant_finrank_le r n)
  refine (shuffle_mutual_le_sqrt _).trans ((vonNeumann_le_log_rank _).trans ?_)
  exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (state_rank_pos _))
    (Nat.cast_le.mpr h)

private theorem log_sum_squares_le {ι : Type} [Fintype ι] (d : ι → ℕ)
    (hm : 0 < Fintype.card ι) (hd : ∀ i, 0 < d i) :
    Real.logb 2 ((∑ i, d i ^ 2 : ℕ) : ℝ) ≤
      Real.logb 2 (Fintype.card ι : ℝ) + 2 * ⨆ i, Real.logb 2 (d i : ℝ) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp hm
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  have hsum : (∑ j, d j ^ 2) ≤ Fintype.card ι * d i ^ 2 := by
    calc
      _ ≤ ∑ _j : ι, d i ^ 2 := Finset.sum_le_sum fun j hj ↦ Nat.pow_le_pow_left (hi j hj) _
      _ = _ := by simp
  have hpos : 0 < ∑ j, d j ^ 2 :=
    Finset.sum_pos (fun j _ ↦ pow_pos (hd j) _) Finset.univ_nonempty
  have hdi := hd i
  refine (Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hpos)
    (Nat.cast_le.mpr hsum)).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Nat.cast_ofNat]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_ciSup (Set.finite_range (fun j ↦ Real.logb 2 (d j : ℝ))).bddAbove i) (by norm_num))

/-- First inequality of Eq. `sm:eq:shuffleinfo` on the support, for an arbitrary
finite reference and an arbitrary input state. -/
theorem shuffle_mutualInformation_le (hr : 0 < r) (ρ : State ((Fin n → Fin r) × R)) :
    mutualInformation (shuffledState ρ) ≤
      Real.logb 2 (Fintype.card (BoundedYoungDiagram r n) : ℝ) +
        2 * (⨆ Y : BoundedYoungDiagram r n,
          Real.logb 2 (Module.finrank ℂ (DiagramMultiplicity Y) : ℝ)) :=
  (shuffle_mutualInformation_le_log_sum ρ).trans
    (log_sum_squares_le _ (diagramCard_bounds r n hr).1 fun Y ↦ (diagramMultiplicity_bounds Y).1)

/-- Combined logarithmic bound in bits, with no dependence on the reference size. -/
theorem shuffle_mutualInformation_le_log (hr : 0 < r) (ρ : State ((Fin n → Fin r) × R)) :
    mutualInformation (shuffledState ρ) ≤
      ((r : ℝ) ^ 2 - 1) * Real.logb 2 ((n : ℝ) + 1) :=
  (shuffle_mutualInformation_le hr ρ).trans (shuffle_dimension_log_le r n hr)

/-- The diagram bound stated directly in terms of the collective factors of
`schurWeylEquiv`. -/
theorem shuffle_mutualInformation_le_weyl (hr : 0 < r) (ρ : State ((Fin n → Fin r) × R)) :
    mutualInformation (shuffledState ρ) ≤
      Real.logb 2 (Fintype.card (BoundedYoungDiagram r n) : ℝ) +
        2 * (⨆ Y : BoundedYoungDiagram r n,
          Real.logb 2 (Module.finrank ℂ (WeylFactor Y) : ℝ)) := by
  have h := shuffle_mutualInformation_le hr ρ
  simpa only [(diagramMultiplicityEquiv _).finrank_eq, WeylFactor] using h

end Decoupling.Representation
