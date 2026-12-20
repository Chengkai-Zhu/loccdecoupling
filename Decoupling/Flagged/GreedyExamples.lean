import Decoupling.Flagged.Greedy

open scoped BigOperators

open Decoupling.Flagged

example : prefixCapacity (fun _ : ℕ => (1 : ℝ)) (fun _ => 1) 3 = 3 := by
  simp [prefixCapacity, capacity]

example (P f : ℕ → ℝ) (N : ℕ)
    (hP : ∀ k, 0 ≤ P k) (hf : ∀ k, 0 < f k) (hfanti : Antitone f)
    (hN : 1 ≤ prefixCapacity P f N) :
    ∃ q : ℕ → ℝ,
      (∀ k, 0 ≤ q k) ∧
      (∀ k, q k ≤ capacity P f k) ∧
      (∑ k ∈ Finset.range N, q k = 1) ∧
      ∀ x : ℕ → ℝ, (∀ k, 0 ≤ x k) →
        (∑ k ∈ Finset.range N, x k = 1) →
        (∑ k ∈ Finset.range N, min (P k) (f k * x k)) ≤
          ∑ k ∈ Finset.range N, min (P k) (f k * q k) := by
  exact exists_greedy_optimum P f N hP hf hfanti hN

example (n b : ℕ) (j : Fin (n + 1)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    greedyAllocation n b j hp0 hp1 ∈ ProbabilitySimplex n := by
  exact greedyAllocation_mem_probabilitySimplex n b j hp0 hp1

example (n b : ℕ) (j : Fin (n + 1)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    conditionalOptimum n p b j = conditionalScore n p b j (greedyAllocation n b j hp0 hp1) := by
  exact conditionalOptimum_eq_greedyAllocation n b j hp0 hp1

example : flaggedError 2 (1 / 2 : ℝ) 0 =
    2 * ∑ j : Fin (2 + 1), binomialWeight 2 (1 / 2 : ℝ) j *
      (1 - conditionalScore 2 (1 / 2 : ℝ) 0 j
        (greedyAllocation 2 0 j (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num))) := by
  rw [flaggedError_eq_two_sum_one_sub_greedyAllocation 2 0 (by norm_num) (by norm_num)]

/-- A partial-fill regression: capacities are `1/4, 1, 1`, so the cutoff is one. -/
example :
    greedyAllocation 2 0 (0 : Fin 3) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 0 = 1 / 4 ∧
    greedyAllocation 2 0 (0 : Fin 3) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 1 = 3 / 4 ∧
    greedyAllocation 2 0 (0 : Fin 3) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 2 = 0 := by
  classical
  let h := flaggedGreedyCrossExists 2 0 (0 : Fin 3) (p := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  have hcut : greedyCutoff (binomialWeight 2 (1 / 2 : ℝ)) (gain (0 : Fin 3) 0) h = 1 := by
    unfold greedyCutoff
    rw [Nat.find_eq_iff]
    constructor
    · norm_num [GreedyCross, prefixCapacity, capacity, binomialWeight, gain,
        Finset.sum_range_succ]
    · intro m hm
      have hm0 : m = 0 := by omega
      subst m
      norm_num [GreedyCross, prefixCapacity, capacity, binomialWeight, gain,
        Finset.sum_range_succ]
  have h0 : greedyMass (binomialWeight 2 (1 / 2 : ℝ)) (gain (0 : Fin 3) 0) h 0 = 1 / 4 := by
    rw [greedyMass_eq_capacity_of_lt _ _ h (by omega)]
    norm_num [capacity, binomialWeight, gain]
  have h1 : greedyMass (binomialWeight 2 (1 / 2 : ℝ)) (gain (0 : Fin 3) 0) h 1 = 3 / 4 := by
    unfold greedyMass
    dsimp only
    rw [ite_eq_right (show ¬ 1 < greedyCutoff (binomialWeight 2 (1 / 2 : ℝ))
      (gain (0 : Fin 3) 0) h by omega)]
    rw [ite_eq_left (show 1 = greedyCutoff (binomialWeight 2 (1 / 2 : ℝ))
      (gain (0 : Fin 3) 0) h by omega)]
    rw [hcut]
    norm_num [prefixCapacity, capacity, binomialWeight, gain, Finset.sum_range_succ]
  have h2 : greedyMass (binomialWeight 2 (1 / 2 : ℝ)) (gain (0 : Fin 3) 0) h 2 = 0 := by
    apply greedyMass_eq_zero_of_gt
    omega
  exact ⟨h0, h1, h2⟩
