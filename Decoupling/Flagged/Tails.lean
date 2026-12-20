import Decoupling.Flagged.Basic

open scoped BigOperators

namespace Decoupling.Flagged

noncomputable section

/-- A freshly sampled output-count law, independent of the input count. -/
def freshLaw (n : ℕ) (p : ℝ) : Fin (n + 1) → ℝ :=
  fun k => binomialWeight n p k

theorem freshLaw_mem_simplex {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    freshLaw n p ∈ ProbabilitySimplex n := by
  exact ⟨fun k => binomialWeight_nonneg hp0 hp1, sum_binomialWeight n p⟩

/-- The conditional upper tail `Pr (K ≥ j+t)`. -/
def conditionalTail (n : ℕ) (p : ℝ) (j t : ℕ) : ℝ :=
  ∑ k : Fin (n + 1), if j + t ≤ (k : ℕ) then binomialWeight n p k else 0

theorem conditionalTail_nonneg {n : ℕ} {p : ℝ} {j t : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ conditionalTail n p j t := by
  apply Finset.sum_nonneg
  intro k hk
  split_ifs with h
  · exact binomialWeight_nonneg hp0 hp1
  · exact le_rfl

theorem sum_complementWeights (n : ℕ) (p : ℝ) (j t : ℕ) :
    (∑ k : Fin (n + 1), if j + t ≤ (k : ℕ) then 0 else binomialWeight n p k) =
      1 - conditionalTail n p j t := by
  calc
    (∑ k : Fin (n + 1), if j + t ≤ (k : ℕ) then 0 else binomialWeight n p k) =
        ∑ k : Fin (n + 1),
          (binomialWeight n p k -
            if j + t ≤ (k : ℕ) then binomialWeight n p k else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      split_ifs with h <;> simp
    _ = (∑ k : Fin (n + 1), binomialWeight n p k) - conditionalTail n p j t := by
      rw [Finset.sum_sub_distrib]
      rfl
    _ = 1 - conditionalTail n p j t := by rw [sum_binomialWeight]

theorem independentTailGE_eq_sum_conditionalTail (n : ℕ) (p : ℝ) (t : ℕ) :
    independentTailGE n p t =
      ∑ j : Fin (n + 1), binomialWeight n p j * conditionalTail n p j t := by
  unfold independentTailGE conditionalTail
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs with h <;> simp

theorem one_sub_conditionalOptimum_le_conditionalTail {n : ℕ} {p : ℝ} {b : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin (n + 1)) :
    1 - conditionalOptimum n p b j ≤ conditionalTail n p j (b + 1) := by
  have hsum : 1 - conditionalTail n p j (b + 1) ≤
      conditionalScore n p b j (freshLaw n p) := by
    calc
      1 - conditionalTail n p j (b + 1) =
          ∑ k : Fin (n + 1),
            (binomialWeight n p k -
              if (j : ℕ) + b + 1 ≤ (k : ℕ) then binomialWeight n p k else 0) := by
        rw [Finset.sum_sub_distrib, sum_binomialWeight]
        rfl
      _ ≤ conditionalScore n p b j (freshLaw n p) := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases h : (j : ℕ) + b + 1 ≤ (k : ℕ)
        · simp only [h, ite_true, sub_self]
          exact le_min (binomialWeight_nonneg hp0 hp1)
            (mul_nonneg (gain_pos _ _ _).le (binomialWeight_nonneg hp0 hp1))
        · have hk : (k : ℕ) ≤ (j : ℕ) + b := by omega
          rw [gain_eq_one_of_le hk]
          simp [h, freshLaw]
  have hfresh := le_conditionalOptimum n p b j (freshLaw_mem_simplex hp0 hp1)
  linarith

theorem flaggedError_le_two_independentTail {n : ℕ} {p : ℝ} {b : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    flaggedError n p b ≤ 2 * independentTailGE n p (b + 1) := by
  rw [independentTailGE_eq_sum_conditionalTail]
  unfold flaggedError
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left
    (one_sub_conditionalOptimum_le_conditionalTail hp0 hp1 j)
    (binomialWeight_nonneg hp0 hp1)

theorem min_le_convex {a x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    min x y ≤ a * y + (1 - a) * x := by
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy]
    have h := mul_nonneg ha0 (sub_nonneg.mpr hxy)
    nlinarith
  · rw [min_eq_right hyx]
    have h := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hyx)
    nlinarith

theorem conditionalScore_le_one_sub {n : ℕ} {p : ℝ} {b s : ℕ}
    (hs : 1 ≤ s) (j : Fin (n + 1)) (q : Fin (n + 1) → ℝ)
    (hq : q ∈ ProbabilitySimplex n) :
    conditionalScore n p b j q ≤
      1 - (1 - (2 : ℝ) ^ (-(s : ℤ))) * conditionalTail n p j (b + s) := by
  let a : ℝ := (2 : ℝ) ^ (-(s : ℤ))
  have ha0 : 0 ≤ a := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
  have ha1 : a ≤ 1 := by
    calc
      a ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 := by simp
  have hq0 : ∀ k, 0 ≤ q k := hq.1
  have hqsum : ∑ k : Fin (n + 1), q k = 1 := hq.2
  change conditionalScore n p b j q ≤ 1 - (1 - a) * conditionalTail n p j (b + s)
  calc
    conditionalScore n p b j q ≤
        ∑ k : Fin (n + 1),
          (a * q k + (1 - a) *
            if (j : ℕ) + (b + s) ≤ (k : ℕ) then 0 else binomialWeight n p k) := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases h : (j : ℕ) + (b + s) ≤ (k : ℕ)
      · simp only [h, ite_true, mul_zero, add_zero]
        exact (min_le_right _ _).trans
          (mul_le_mul_of_nonneg_right
            (gain_le_zpow_neg (by omega : (j : ℕ) + b + s ≤ (k : ℕ))) (hq0 k))
      · simp only [h, ite_false]
        calc
          min (binomialWeight n p k) (gain j b k * q k) ≤
              min (binomialWeight n p k) (q k) := by
            apply min_le_min le_rfl
            simpa using mul_le_mul_of_nonneg_right (gain_le_one j b k) (hq0 k)
          _ ≤ a * q k + (1 - a) * binomialWeight n p k := min_le_convex ha0 ha1
    _ = a * (∑ k : Fin (n + 1), q k) +
        (1 - a) * (∑ k : Fin (n + 1),
          if (j : ℕ) + (b + s) ≤ (k : ℕ) then 0 else binomialWeight n p k) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 1 - (1 - a) * conditionalTail n p j (b + s) := by
      rw [hqsum, sum_complementWeights]
      ring

theorem conditionalOptimum_le_one_sub {n : ℕ} {p : ℝ} {b s : ℕ}
    (hs : 1 ≤ s) (j : Fin (n + 1)) :
    conditionalOptimum n p b j ≤
      1 - (1 - (2 : ℝ) ^ (-(s : ℤ))) * conditionalTail n p j (b + s) := by
  exact conditionalOptimum_le n p b j (fun q hq => conditionalScore_le_one_sub hs j q hq)

theorem two_mul_one_sub_zpow_mul_independentTail_le_flaggedError
    {n : ℕ} {p : ℝ} {b s : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 1 ≤ s) :
    2 * (1 - (2 : ℝ) ^ (-(s : ℤ))) * independentTailGE n p (b + s) ≤
      flaggedError n p b := by
  rw [independentTailGE_eq_sum_conditionalTail]
  have havg :
      (1 - (2 : ℝ) ^ (-(s : ℤ))) *
          (∑ j : Fin (n + 1), binomialWeight n p j * conditionalTail n p j (b + s)) ≤
        ∑ j : Fin (n + 1), binomialWeight n p j * (1 - conditionalOptimum n p b j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hopt := conditionalOptimum_le_one_sub (n := n) (p := p) (b := b) hs j
    calc
      (1 - (2 : ℝ) ^ (-(s : ℤ))) *
          (binomialWeight n p j * conditionalTail n p j (b + s)) =
          binomialWeight n p j *
            ((1 - (2 : ℝ) ^ (-(s : ℤ))) * conditionalTail n p j (b + s)) := by ring
      _ ≤ binomialWeight n p j * (1 - conditionalOptimum n p b j) := by
        apply mul_le_mul_of_nonneg_left _ (binomialWeight_nonneg hp0 hp1)
        linarith
  unfold flaggedError
  nlinarith

theorem conditionalOptimum_eq_one_of_budget {n : ℕ} {p : ℝ} {b : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : n ≤ b) (j : Fin (n + 1)) :
    conditionalOptimum n p b j = 1 := by
  apply le_antisymm (conditionalOptimum_le_one n p b j)
  have hscore : conditionalScore n p b j (freshLaw n p) = 1 := by
    calc
      conditionalScore n p b j (freshLaw n p) =
          ∑ k : Fin (n + 1), binomialWeight n p k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [gain_eq_one_of_le (by omega : (k : ℕ) ≤ (j : ℕ) + b)]
        simp [freshLaw]
      _ = 1 := sum_binomialWeight n p
  have hfresh := le_conditionalOptimum n p b j (freshLaw_mem_simplex hp0 hp1)
  rw [hscore] at hfresh
  exact hfresh

theorem flaggedError_eq_zero_of_budget {n : ℕ} {p : ℝ} {b : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : n ≤ b) : flaggedError n p b = 0 := by
  unfold flaggedError
  simp [conditionalOptimum_eq_one_of_budget hp0 hp1 h]

theorem independentTailGE_pos_of_budget_lt {n : ℕ} {p : ℝ} {b : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1) (h : b < n) :
    0 < independentTailGE n p (b + 1) := by
  unfold independentTailGE
  apply Finset.sum_pos'
  · intro j hj
    apply Finset.sum_nonneg
    intro k hk
    split_ifs with hjk
    · exact mul_nonneg (binomialWeight_nonneg hp0.le hp1.le)
        (binomialWeight_nonneg hp0.le hp1.le)
    · exact le_rfl
  · refine ⟨0, Finset.mem_univ _, ?_⟩
    apply Finset.sum_pos'
    · intro k hk
      split_ifs with hjk
      · exact mul_nonneg (binomialWeight_nonneg hp0.le hp1.le)
          (binomialWeight_nonneg hp0.le hp1.le)
      · exact le_rfl
    · refine ⟨Fin.last n, Finset.mem_univ _, ?_⟩
      simp only [Fin.val_zero, Fin.val_last, zero_add]
      split_ifs with hevent
      · simpa [binomialWeight] using
          mul_pos (pow_pos (sub_pos.mpr hp1) n) (pow_pos hp0 n)
      · exfalso
        omega

theorem flaggedError_pos_of_budget_lt {n : ℕ} {p : ℝ} {b : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1) (h : b < n) : 0 < flaggedError n p b := by
  have hbound := two_mul_one_sub_zpow_mul_independentTail_le_flaggedError
    (n := n) (p := p) (b := b) (s := 1) hp0.le hp1.le (le_refl 1)
  norm_num at hbound
  exact lt_of_lt_of_le (independentTailGE_pos_of_budget_lt hp0 hp1 h) hbound

theorem flaggedError_eq_zero_iff {n : ℕ} {p : ℝ} {b : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1) : flaggedError n p b = 0 ↔ n ≤ b := by
  constructor
  · intro hzero
    by_contra hnb
    have hb : b < n := by omega
    have hpos := flaggedError_pos_of_budget_lt hp0 hp1 hb
    linarith
  · exact flaggedError_eq_zero_of_budget hp0.le hp1.le

end

end Decoupling.Flagged
