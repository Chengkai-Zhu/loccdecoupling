import Decoupling.LOCC.SectorStates
import Decoupling.LOCC.FlaggedConverse
import Decoupling.Flagged.Greedy

/-!
# The law of the random choice of the flagged achievability protocol

Given the input flags `x`, the protocol draws the output flags `y` from the
greedy optimizer of the input count, spread uniformly over the strings of each
output count. This module proves that this is a probability law which never
asks for more target weight than the target has, that the score of the greedy
optimizer is its expected gain, and that averaging over the input flags is the
binomial average.
-/



open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- The greedy optimizer never asks for more target weight than there is. -/
theorem greedyAllocation_capacity (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (j k : Fin (n + 1)) :
    Decoupling.Flagged.gain (j : ℕ) b k * Decoupling.Flagged.greedyAllocation n b j hp0 hp1 k ≤
      Decoupling.Flagged.binomialWeight n p k := by
  have h := Decoupling.Flagged.greedyMass_le_capacity
    (P := Decoupling.Flagged.binomialWeight n p) (f := Decoupling.Flagged.gain (j : ℕ) b)
    (fun k => Decoupling.Flagged.binomialWeight_nonneg hp0 hp1)
    (fun k => Decoupling.Flagged.gain_pos _ _ _)
    (Decoupling.Flagged.flaggedGreedyCrossExists n b j hp0 hp1) k
  have hpos : 0 < Decoupling.Flagged.gain (j : ℕ) b k := Decoupling.Flagged.gain_pos _ _ _
  calc
    Decoupling.Flagged.gain (j : ℕ) b k * Decoupling.Flagged.greedyAllocation n b j hp0 hp1 k
        ≤ Decoupling.Flagged.gain (j : ℕ) b k *
          Decoupling.Flagged.capacity (Decoupling.Flagged.binomialWeight n p)
            (Decoupling.Flagged.gain (j : ℕ) b) k := mul_le_mul_of_nonneg_left h hpos.le
    _ = Decoupling.Flagged.binomialWeight n p k := by
      simp only [Decoupling.Flagged.capacity]
      exact mul_div_cancel₀ _ hpos.ne'

/-- The score of the greedy optimizer is the expected gain. -/
theorem conditionalScore_greedy_eq_sum_gain (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (j : Fin (n + 1)) :
    Decoupling.Flagged.conditionalScore n p b j (Decoupling.Flagged.greedyAllocation n b j hp0 hp1) =
      ∑ k : Fin (n + 1), Decoupling.Flagged.gain (j : ℕ) b k *
        Decoupling.Flagged.greedyAllocation n b j hp0 hp1 k := by
  unfold Decoupling.Flagged.conditionalScore
  apply Finset.sum_congr rfl
  intro k _
  exact min_eq_right (greedyAllocation_capacity n b hp0 hp1 j k)

/-- The weight of the output count `k` when the input flags are `x`. -/
def flagCountWeight (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin n → Fin 2) (k : Fin (n + 1)) : ℝ :=
  Decoupling.Flagged.greedyAllocation n b (bellFlagCountFin x) hp0 hp1 k / (n.choose (k : ℕ) : ℝ)

/-- The law of the outcome `y` when the input flags are `x`: the greedy
optimizer for the input count, spread uniformly over the strings of each
output count. -/
def flagChoiceWeight (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : Fin n → Fin 2) : ℝ := flagCountWeight n b hp0 hp1 x (bellFlagCountFin y)

theorem flagChoiceWeight_nonneg (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : Fin n → Fin 2) : 0 ≤ flagChoiceWeight n b hp0 hp1 x y :=
  div_nonneg
    ((Decoupling.Flagged.greedyAllocation_mem_probabilitySimplex n b (bellFlagCountFin x) hp0 hp1).1 _)
    (Nat.cast_nonneg _)

theorem sum_flagChoiceWeight (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin n → Fin 2) : (∑ y : Fin n → Fin 2, flagChoiceWeight n b hp0 hp1 x y) = 1 := by
  have hchoose : ∀ k : Fin (n + 1), (n.choose (k : ℕ) : ℝ) ≠ 0 := fun k =>
    ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)))
  have h1 : (∑ y : Fin n → Fin 2, flagChoiceWeight n b hp0 hp1 x y) =
      ∑ y : Fin n → Fin 2, flagCountWeight n b hp0 hp1 x (bellFlagCountFin y) := rfl
  rw [h1, sum_eq_sum_count (flagCountWeight n b hp0 hp1 x)]
  have h2 : (∑ k : Fin (n + 1), (n.choose (k : ℕ)) • flagCountWeight n b hp0 hp1 x k) =
      ∑ k : Fin (n + 1), Decoupling.Flagged.greedyAllocation n b (bellFlagCountFin x) hp0 hp1 k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [nsmul_eq_mul]
    exact mul_div_cancel₀ _ (hchoose k)
  rw [h2]
  exact (Decoupling.Flagged.greedyAllocation_mem_probabilitySimplex n b (bellFlagCountFin x) hp0 hp1).2

/-- Averaging a function of the input count over the input flags gives the
binomial average. -/
theorem sum_flaggedWeight_count (n : ℕ) (p : unitInterval) (g : Fin (n + 1) → ℝ) :
    (∑ x : Fin n → Fin 2, flaggedWeight p x * g (bellFlagCountFin x)) =
      ∑ j : Fin (n + 1), Decoupling.Flagged.binomialWeight n (p : ℝ) j * g j := by
  rw [(Finset.sum_fiberwise Finset.univ bellFlagCountFin
    (fun x : Fin n → Fin 2 => flaggedWeight p x * g (bellFlagCountFin x))).symm]
  apply Finset.sum_congr rfl
  intro j _
  have hcongr : (∑ x ∈ Finset.univ with bellFlagCountFin x = j,
      flaggedWeight p x * g (bellFlagCountFin x)) =
      ∑ x ∈ Finset.univ with bellFlagCountFin x = j, flaggedWeight p x * g j := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.1 hx).2]
  rw [hcongr, ← Finset.sum_mul, sum_flaggedWeight_fiber p n j]

end

end Decoupling.LOCC
