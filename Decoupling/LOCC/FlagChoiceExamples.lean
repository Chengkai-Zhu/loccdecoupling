import Decoupling.LOCC.FlagChoice

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- The greedy optimizer never asks for more target weight than there is. -/
example (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j k : Fin (n + 1)) :
    Decoupling.Flagged.gain (j : ℕ) b k * Decoupling.Flagged.greedyAllocation n b j hp0 hp1 k ≤
      Decoupling.Flagged.binomialWeight n p k :=
  greedyAllocation_capacity n b hp0 hp1 j k

/-- The score of the greedy optimizer is the expected gain. -/
example (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin (n + 1)) :
    Decoupling.Flagged.conditionalScore n p b j (Decoupling.Flagged.greedyAllocation n b j hp0 hp1) =
      ∑ k : Fin (n + 1), Decoupling.Flagged.gain (j : ℕ) b k *
        Decoupling.Flagged.greedyAllocation n b j hp0 hp1 k :=
  conditionalScore_greedy_eq_sum_gain n b hp0 hp1 j

/-- The weight of the output count `k` when the input flags are `x`. -/
example (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → Fin 2)
    (k : Fin (n + 1)) :
    flagCountWeight n b hp0 hp1 x k =
      Decoupling.Flagged.greedyAllocation n b (bellFlagCountFin x) hp0 hp1 k / (n.choose (k : ℕ) : ℝ) :=
  rfl

/-- The law of the outcome `y` when the input flags are `x`. -/
example (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Fin n → Fin 2) :
    flagChoiceWeight n b hp0 hp1 x y = flagCountWeight n b hp0 hp1 x (bellFlagCountFin y) := rfl

/-- The law is nonnegative. -/
example (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Fin n → Fin 2) :
    0 ≤ flagChoiceWeight n b hp0 hp1 x y :=
  flagChoiceWeight_nonneg n b hp0 hp1 x y

/-- The law of the output flags sums to one. -/
example (n b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → Fin 2) :
    (∑ y : Fin n → Fin 2, flagChoiceWeight n b hp0 hp1 x y) = 1 :=
  sum_flagChoiceWeight n b hp0 hp1 x

/-- Averaging a function of the input count over the input flags gives the
binomial average. -/
example (n : ℕ) (p : unitInterval) (g : Fin (n + 1) → ℝ) :
    (∑ x : Fin n → Fin 2, flaggedWeight p x * g (bellFlagCountFin x)) =
      ∑ j : Fin (n + 1), Decoupling.Flagged.binomialWeight n (p : ℝ) j * g j :=
  sum_flaggedWeight_count n p g

/-- Regression: at `n = 1`, `b = 0`, the law of the output flags is a
probability law. -/
example {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin 1 → Fin 2) :
    (∑ y : Fin 1 → Fin 2, flagChoiceWeight 1 0 hp0 hp1 x y) = 1 :=
  sum_flagChoiceWeight 1 0 hp0 hp1 x

/-- Regression: at `n = 1`, `b = 0`, both output flags have nonnegative weight. -/
example {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ flagChoiceWeight 1 0 hp0 hp1 ![0] ![0] ∧ 0 ≤ flagChoiceWeight 1 0 hp0 hp1 ![0] ![1] :=
  ⟨flagChoiceWeight_nonneg 1 0 hp0 hp1 _ _, flagChoiceWeight_nonneg 1 0 hp0 hp1 _ _⟩

/-- Regression: at `n = 1`, `b = 0`, the count weight of the output count is the
greedy mass divided by the binomial coefficient `1`. -/
example {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin 1 → Fin 2) :
    flagChoiceWeight 1 0 hp0 hp1 x ![1] =
      Decoupling.Flagged.greedyAllocation 1 0 (bellFlagCountFin x) hp0 hp1 (bellFlagCountFin ![1]) /
        ((1 : ℕ).choose (bellFlagCountFin ![1] : ℕ) : ℝ) := rfl

/-- The indicator of the count `1` among the counts `0, 1`. -/
private def indicatorCountOne : Fin 2 → ℝ := fun k => if k = 1 then 1 else 0

/-- Regression: at `n = 1`, the binomial average of the indicator of count `1`
is the flagged weight of the single flag `1`, namely `p`. -/
example (p : unitInterval) :
    (∑ x : Fin 1 → Fin 2, flaggedWeight p x * indicatorCountOne (bellFlagCountFin x)) =
      (p : ℝ) := by
  rw [sum_flaggedWeight_count]
  simp [indicatorCountOne, Decoupling.Flagged.binomialWeight]

end

end Decoupling.LOCC
