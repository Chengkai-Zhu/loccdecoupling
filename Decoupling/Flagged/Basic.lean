import QIT.Util.BinomialTail

open scoped BigOperators

namespace Decoupling.Flagged

noncomputable section

/-- The probability of `j` Bell-pair flags in `n` independent copies. -/
def binomialWeight (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

/-- The squared-overlap gain `min {1, 2^(j+b-k)}`. -/
def gain (j b k : ℕ) : ℝ :=
  min 1 ((2 : ℝ) ^ ((j : ℤ) + (b : ℤ) - (k : ℤ)))

/-- Real probability vectors on the output counts `0, ..., n`. -/
def ProbabilitySimplex (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {q | (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1}

/-- The target-ray overlap attained by a conditional output law. -/
def conditionalScore (n : ℕ) (p : ℝ) (b : ℕ) (j : Fin (n + 1))
    (q : Fin (n + 1) → ℝ) : ℝ :=
  ∑ k : Fin (n + 1), min (binomialWeight n p k) (gain j b k * q k)

/-- The set of scores attainable by conditional output laws. -/
def scoreSet (n : ℕ) (p : ℝ) (b : ℕ) (j : Fin (n + 1)) : Set ℝ :=
  {x | ∃ q : Fin (n + 1) → ℝ, q ∈ ProbabilitySimplex n ∧ x = conditionalScore n p b j q}

/-- Optimal conditional target-ray overlap. -/
def conditionalOptimum (n : ℕ) (p : ℝ) (b : ℕ) (j : Fin (n + 1)) : ℝ :=
  sSup (scoreSet n p b j)

/-- The exact variational error in the locally flagged finite-block model. -/
def flaggedError (n : ℕ) (p : ℝ) (b : ℕ) : ℝ :=
  2 * ∑ j : Fin (n + 1), binomialWeight n p j * (1 - conditionalOptimum n p b j)

/-- `Pr (K - J ≥ t)` for independent counts `J,K`, as an exact finite sum. -/
def independentTailGE (n : ℕ) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ j : Fin (n + 1), ∑ k : Fin (n + 1), if (j : ℕ) + t ≤ (k : ℕ) then
    binomialWeight n p j * binomialWeight n p k else 0

theorem binomialWeight_nonneg {n : ℕ} {p : ℝ} {j : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binomialWeight n p j := by
  exact mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)

theorem sum_binomialWeight (n : ℕ) (p : ℝ) :
    ∑ j : Fin (n + 1), binomialWeight n p j = 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  calc
    ∑ j ∈ Finset.range (n + 1), binomialWeight n p j = (p + (1 - p)) ^ n := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [binomialWeight]
      ring
    _ = 1 := by ring

theorem gain_pos (j b k : ℕ) : 0 < gain j b k := by
  exact lt_min zero_lt_one (zpow_pos (by norm_num) _)

theorem gain_le_one (j b k : ℕ) : gain j b k ≤ 1 := by
  exact min_le_left _ _

theorem gain_eq_one_of_le {j b k : ℕ} (h : k ≤ j + b) : gain j b k = 1 := by
  apply min_eq_left
  exact one_le_zpow₀ (by norm_num) (by omega)

theorem gain_le_zpow_neg {j b k s : ℕ} (h : j + b + s ≤ k) :
    gain j b k ≤ (2 : ℝ) ^ (-(s : ℤ)) := by
  calc
    gain j b k ≤ (2 : ℝ) ^ ((j : ℤ) + (b : ℤ) - (k : ℤ)) := min_le_right _ _
    _ ≤ (2 : ℝ) ^ (-(s : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- A point mass on one output count. -/
def pointMass (n : ℕ) (j : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  fun k => if k = j then 1 else 0

theorem pointMass_mem_simplex (n : ℕ) (j : Fin (n + 1)) :
    pointMass n j ∈ ProbabilitySimplex n := by
  constructor
  · intro k
    by_cases h : k = j <;> simp [pointMass, h]
  · simp [pointMass]

theorem conditionalScore_le_one (n : ℕ) (p : ℝ) (b : ℕ) (j : Fin (n + 1))
    (q : Fin (n + 1) → ℝ) : conditionalScore n p b j q ≤ 1 := by
  calc
    conditionalScore n p b j q ≤ ∑ k : Fin (n + 1), binomialWeight n p k := by
      apply Finset.sum_le_sum
      intro k hk
      exact min_le_left _ _
    _ = 1 := sum_binomialWeight n p

theorem scoreSet_nonempty (n : ℕ) (p : ℝ) (b : ℕ) (j : Fin (n + 1)) :
    (scoreSet n p b j).Nonempty := by
  exact ⟨conditionalScore n p b j (pointMass n j),
    ⟨pointMass n j, pointMass_mem_simplex n j, rfl⟩⟩

theorem scoreSet_bddAbove (n : ℕ) (p : ℝ) (b : ℕ) (j : Fin (n + 1)) :
    BddAbove (scoreSet n p b j) := by
  refine ⟨1, ?_⟩
  rintro x ⟨q, hq, rfl⟩
  exact conditionalScore_le_one n p b j q

theorem le_conditionalOptimum (n : ℕ) (p : ℝ) (b : ℕ) (j : Fin (n + 1))
    {q : Fin (n + 1) → ℝ} (hq : q ∈ ProbabilitySimplex n) :
    conditionalScore n p b j q ≤ conditionalOptimum n p b j := by
  apply le_csSup (scoreSet_bddAbove n p b j)
  exact ⟨q, hq, rfl⟩

theorem conditionalOptimum_le (n : ℕ) (p : ℝ) (b : ℕ) (j : Fin (n + 1))
    {a : ℝ} (h : ∀ q : Fin (n + 1) → ℝ, q ∈ ProbabilitySimplex n →
      conditionalScore n p b j q ≤ a) :
    conditionalOptimum n p b j ≤ a := by
  apply csSup_le (scoreSet_nonempty n p b j)
  rintro x ⟨q, hq, rfl⟩
  exact h q hq

theorem conditionalOptimum_le_one (n : ℕ) (p : ℝ) (b : ℕ) (j : Fin (n + 1)) :
    conditionalOptimum n p b j ≤ 1 := by
  exact conditionalOptimum_le n p b j
    (fun q hq => conditionalScore_le_one n p b j q)

theorem flaggedError_nonneg {n : ℕ} {p : ℝ} {b : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ flaggedError n p b := by
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (binomialWeight_nonneg hp0 hp1)
    (sub_nonneg.mpr (conditionalOptimum_le_one n p b j))

theorem independentTailGE_nonneg {n : ℕ} {p : ℝ} {t : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ independentTailGE n p t := by
  apply Finset.sum_nonneg
  intro j hj
  apply Finset.sum_nonneg
  intro k hk
  split_ifs with h
  · exact mul_nonneg (binomialWeight_nonneg hp0 hp1) (binomialWeight_nonneg hp0 hp1)
  · exact le_rfl

end

end Decoupling.Flagged
