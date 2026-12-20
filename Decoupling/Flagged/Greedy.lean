import Decoupling.Flagged.Basic

open scoped BigOperators

namespace Decoupling.Flagged

noncomputable section

/-- Per-coordinate mass capacity `P k / f k`. -/
def capacity (P f : ℕ → ℝ) (k : ℕ) : ℝ := P k / f k

/-- Total capacity of the coordinates below `m`. -/
def prefixCapacity (P f : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, capacity P f k

@[simp] theorem prefixCapacity_zero (P f : ℕ → ℝ) : prefixCapacity P f 0 = 0 := by
  simp [prefixCapacity]

theorem prefixCapacity_succ (P f : ℕ → ℝ) (m : ℕ) :
    prefixCapacity P f (m + 1) = prefixCapacity P f m + capacity P f m := by
  simp [prefixCapacity, Finset.sum_range_succ]

/-- The first coordinate at which the remaining unit mass fits. -/
def GreedyCross (P f : ℕ → ℝ) (m : ℕ) : Prop :=
  1 ≤ prefixCapacity P f (m + 1)

/-- The least crossing coordinate, with the final partial allocation at this coordinate. -/
def greedyCutoff (P f : ℕ → ℝ) (h : ∃ m, GreedyCross P f m) : ℕ := by
  classical
  exact Nat.find h

/-- Fill capacities from left to right, leaving the residual mass at the cutoff. -/
def greedyMass (P f : ℕ → ℝ) (h : ∃ m, GreedyCross P f m) (k : ℕ) : ℝ :=
  let m := greedyCutoff P f h
  if k < m then capacity P f k else if k = m then 1 - prefixCapacity P f m else 0

theorem greedyCutoff_spec (P f : ℕ → ℝ) (h : ∃ m, GreedyCross P f m) :
    1 ≤ prefixCapacity P f (greedyCutoff P f h + 1) := by
  classical
  exact Nat.find_spec h

theorem prefixCapacity_cutoff_lt_one (P f : ℕ → ℝ) (h : ∃ m, GreedyCross P f m) :
    prefixCapacity P f (greedyCutoff P f h) < 1 := by
  classical
  by_cases hm : greedyCutoff P f h = 0
  · simp [hm]
  · have hmpos : 0 < greedyCutoff P f h := Nat.pos_of_ne_zero hm
    have hmin := Nat.find_min h (m := greedyCutoff P f h - 1)
      (Nat.sub_lt hmpos zero_lt_one)
    change ¬ 1 ≤ prefixCapacity P f (greedyCutoff P f h - 1 + 1) at hmin
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)] at hmin
    exact lt_of_not_ge hmin

theorem greedyMass_eq_capacity_of_lt (P f : ℕ → ℝ) (h : ∃ m, GreedyCross P f m)
    {k : ℕ} (hk : k < greedyCutoff P f h) : greedyMass P f h k = capacity P f k := by
  simp [greedyMass, hk]

theorem greedyMass_at_cutoff (P f : ℕ → ℝ) (h : ∃ m, GreedyCross P f m) :
    greedyMass P f h (greedyCutoff P f h) =
      1 - prefixCapacity P f (greedyCutoff P f h) := by
  simp [greedyMass]

theorem greedyMass_eq_zero_of_gt (P f : ℕ → ℝ) (h : ∃ m, GreedyCross P f m)
    {k : ℕ} (hk : greedyCutoff P f h < k) : greedyMass P f h k = 0 := by
  have hnotlt : ¬ k < greedyCutoff P f h := by omega
  have hne : k ≠ greedyCutoff P f h := by omega
  simp [greedyMass, hnotlt, hne]

theorem capacity_nonneg {P f : ℕ → ℝ} (hP : ∀ k, 0 ≤ P k) (hf : ∀ k, 0 < f k) (k : ℕ) :
    0 ≤ capacity P f k := div_nonneg (hP k) (hf k).le

theorem mul_capacity {P f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (k : ℕ) :
    f k * capacity P f k = P k := by
  unfold capacity
  field_simp [(hf k).ne']

theorem greedyMass_nonneg {P f : ℕ → ℝ} (hP : ∀ k, 0 ≤ P k) (hf : ∀ k, 0 < f k)
    (h : ∃ m, GreedyCross P f m) (k : ℕ) : 0 ≤ greedyMass P f h k := by
  by_cases hk : k < greedyCutoff P f h
  · rw [greedyMass_eq_capacity_of_lt P f h hk]
    exact capacity_nonneg hP hf k
  · by_cases hk' : k = greedyCutoff P f h
    · subst k
      rw [greedyMass_at_cutoff]
      exact sub_nonneg.mpr (prefixCapacity_cutoff_lt_one P f h).le
    · have hk'' : greedyCutoff P f h < k := by omega
      rw [greedyMass_eq_zero_of_gt P f h hk'']

theorem greedyMass_le_capacity {P f : ℕ → ℝ} (hP : ∀ k, 0 ≤ P k) (hf : ∀ k, 0 < f k)
    (h : ∃ m, GreedyCross P f m) (k : ℕ) : greedyMass P f h k ≤ capacity P f k := by
  by_cases hk : k < greedyCutoff P f h
  · rw [greedyMass_eq_capacity_of_lt P f h hk]
  · by_cases hk' : k = greedyCutoff P f h
    · subst k
      rw [greedyMass_at_cutoff]
      have hc := greedyCutoff_spec P f h
      rw [prefixCapacity_succ] at hc
      linarith
    · have hk'' : greedyCutoff P f h < k := by omega
      rw [greedyMass_eq_zero_of_gt P f h hk'']
      exact capacity_nonneg hP hf k

theorem sum_greedyMass_range_cutoff (P f : ℕ → ℝ) (h : ∃ m, GreedyCross P f m) :
    ∑ k ∈ Finset.range (greedyCutoff P f h + 1), greedyMass P f h k = 1 := by
  rw [Finset.sum_range_succ]
  have hsum : ∑ k ∈ Finset.range (greedyCutoff P f h), greedyMass P f h k =
      prefixCapacity P f (greedyCutoff P f h) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact greedyMass_eq_capacity_of_lt P f h (Finset.mem_range.mp hk)
  rw [hsum, greedyMass_at_cutoff]
  ring

theorem sum_greedyMass_range (P f : ℕ → ℝ) (h : ∃ m, GreedyCross P f m) {N : ℕ}
    (hmN : greedyCutoff P f h + 1 ≤ N) : ∑ k ∈ Finset.range N, greedyMass P f h k = 1 := by
  have hsub : Finset.range (greedyCutoff P f h + 1) ⊆ Finset.range N := by
    intro k hk
    exact Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hmN)
  have heq : ∑ k ∈ Finset.range (greedyCutoff P f h + 1), greedyMass P f h k =
      ∑ k ∈ Finset.range N, greedyMass P f h k := by
    apply Finset.sum_subset hsub
    intro k hkN hk
    apply greedyMass_eq_zero_of_gt
    have hkle : greedyCutoff P f h + 1 ≤ k := by
      simpa only [Finset.mem_range, not_lt] using hk
    omega
  rw [← heq]
  exact sum_greedyMass_range_cutoff P f h

/-- Supergradient at a saturated coordinate whose gain is at least the dual price. -/
private lemma min_capacity_supergradient {P f l x c : ℝ}
    (hf : 0 < f) (hl : 0 ≤ l) (hfc : f * c = P) (hfl : l ≤ f) :
    min P (f * x) ≤ P + l * (x - c) := by
  by_cases hx : P ≤ f * x
  · rw [min_eq_left hx]
    have hcx : c ≤ x := by
      apply (mul_le_mul_iff_of_pos_left hf).mp
      rw [hfc]
      exact hx
    have hnonneg := mul_nonneg hl (sub_nonneg.mpr hcx)
    linarith
  · have hx' : f * x ≤ P := (lt_of_not_ge hx).le
    rw [min_eq_right hx']
    have hxc : x ≤ c := by
      apply (mul_le_mul_iff_of_pos_left hf).mp
      rw [hfc]
      exact hx'
    have hnonneg := mul_nonneg (sub_nonneg.mpr hfl) (sub_nonneg.mpr hxc)
    nlinarith

/-- A zero-mass coordinate with gain below the dual price obeys the same certificate. -/
private lemma min_zero_supergradient {P f l x : ℝ} (hx : 0 ≤ x) (hfl : f ≤ l) :
    min P (f * x) ≤ l * x := by
  exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right hfl hx)

/-- At the cutoff, the gain itself is a valid dual price. -/
private lemma min_cutoff_supergradient {P f x q c : ℝ}
    (hf : 0 < f) (hfc : f * c = P) (hqc : q ≤ c) :
    min P (f * x) ≤ min P (f * q) + f * (x - q) := by
  by_cases hq : P ≤ f * q
  · have hcq : c ≤ q := by
      apply (mul_le_mul_iff_of_pos_left hf).mp
      rw [hfc]
      exact hq
    have hqeq : q = c := le_antisymm hqc hcq
    rw [min_eq_left hq, hqeq]
    exact min_capacity_supergradient hf hf.le hfc le_rfl
  · have hq' : f * q ≤ P := (lt_of_not_ge hq).le
    rw [min_eq_right hq']
    calc
      min P (f * x) ≤ f * x := min_le_right _ _
      _ = f * q + f * (x - q) := by ring

/-- Pointwise dual certificate for the ordered greedy allocation. -/
private lemma greedyMass_pointwise_certificate {P f : ℕ → ℝ}
    (hP : ∀ k, 0 ≤ P k) (hf : ∀ k, 0 < f k) (hfanti : Antitone f)
    (h : ∃ m, GreedyCross P f m) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    min (P k) (f k * x) ≤
      min (P k) (f k * greedyMass P f h k) +
        f (greedyCutoff P f h) * (x - greedyMass P f h k) := by
  let m := greedyCutoff P f h
  by_cases hkm : k < m
  · rw [greedyMass_eq_capacity_of_lt P f h hkm]
    have hfmk : f m ≤ f k := hfanti (Nat.le_of_lt hkm)
    rw [mul_capacity hf k, min_self]
    simpa only [m] using
      (min_capacity_supergradient (P := P k) (f := f k) (l := f m) (x := x)
        (c := capacity P f k) (hf k) (hf m).le (mul_capacity hf k) hfmk)
  · by_cases hk : k = m
    · subst k
      rw [greedyMass_at_cutoff]
      exact min_cutoff_supergradient (hf m) (mul_capacity hf m)
        (by
          rw [← greedyMass_at_cutoff P f h]
          exact greedyMass_le_capacity hP hf h m)
    · have hmk : m < k := by omega
      rw [greedyMass_eq_zero_of_gt P f h hmk]
      have hfkm : f k ≤ f m := hfanti (Nat.le_of_lt hmk)
      simp only [mul_zero, sub_zero]
      rw [min_eq_right (hP k)]
      simpa only [m, zero_add] using
        (min_zero_supergradient (P := P k) (f := f k) (l := f m) (x := x) hx hfkm)

/-- Ordered greedy allocation maximizes the separable capped objective. -/
theorem greedyMass_optimal {P f : ℕ → ℝ} (N : ℕ)
    (hP : ∀ k, 0 ≤ P k) (hf : ∀ k, 0 < f k) (hfanti : Antitone f)
    (h : ∃ m, GreedyCross P f m) (hmN : greedyCutoff P f h + 1 ≤ N)
    (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k) (hxsum : ∑ k ∈ Finset.range N, x k = 1) :
    (∑ k ∈ Finset.range N, min (P k) (f k * x k)) ≤
      ∑ k ∈ Finset.range N, min (P k) (f k * greedyMass P f h k) := by
  let l := f (greedyCutoff P f h)
  have hqsum : ∑ k ∈ Finset.range N, greedyMass P f h k = 1 :=
    sum_greedyMass_range P f h hmN
  calc
    (∑ k ∈ Finset.range N, min (P k) (f k * x k)) ≤
        ∑ k ∈ Finset.range N,
          (min (P k) (f k * greedyMass P f h k) +
            l * (x k - greedyMass P f h k)) := by
      apply Finset.sum_le_sum
      intro k hk
      exact greedyMass_pointwise_certificate hP hf hfanti h k (hx k)
    _ = (∑ k ∈ Finset.range N, min (P k) (f k * greedyMass P f h k)) +
        (l * (∑ k ∈ Finset.range N, x k) -
          l * (∑ k ∈ Finset.range N, greedyMass P f h k)) := by
      simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ∑ k ∈ Finset.range N, min (P k) (f k * greedyMass P f h k) := by
      rw [hxsum, hqsum]
      ring

/-- Existence of a finite crossing follows from a prefix with at least unit capacity. -/
theorem greedyCrossExists_of_prefix (P f : ℕ → ℝ) {N : ℕ}
    (hN : 1 ≤ prefixCapacity P f N) : ∃ m, GreedyCross P f m := by
  have hN0 : N ≠ 0 := by
    intro hzero
    subst N
    norm_num at hN
  exact ⟨N - 1, by
    unfold GreedyCross
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN0)]
    exact hN⟩

theorem greedyCutoff_add_one_le_of_prefix (P f : ℕ → ℝ) {N : ℕ}
    (hN : 1 ≤ prefixCapacity P f N) :
    greedyCutoff P f (greedyCrossExists_of_prefix P f hN) + 1 ≤ N := by
  classical
  have hN0 : N ≠ 0 := by
    intro hzero
    subst N
    norm_num at hN
  have hle : greedyCutoff P f (greedyCrossExists_of_prefix P f hN) ≤ N - 1 := by
    unfold greedyCutoff
    apply Nat.find_min'
    unfold GreedyCross
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN0)]
    exact hN
  omega

/-- A finite ordered water-filling maximizer with mass one and coordinatewise capacities. -/
theorem exists_greedy_optimum (P f : ℕ → ℝ) (N : ℕ)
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
  let h := greedyCrossExists_of_prefix P f hN
  refine ⟨greedyMass P f h, greedyMass_nonneg hP hf h,
    greedyMass_le_capacity hP hf h, sum_greedyMass_range P f h
      (greedyCutoff_add_one_le_of_prefix P f hN), ?_⟩
  intro x hx hxsum
  exact greedyMass_optimal N hP hf hfanti h
    (greedyCutoff_add_one_le_of_prefix P f hN) x hx hxsum

/-- The flagged gain is nonincreasing in the output count. -/
theorem gain_antitone (j b : ℕ) : Antitone (gain j b) := by
  intro k l hkl
  unfold gain
  apply min_le_min le_rfl
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- The total flagged capacity is at least one because every gain is at most one. -/
theorem one_le_flaggedPrefixCapacity (n b : ℕ) (j : Fin (n + 1)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 ≤ prefixCapacity (binomialWeight n p) (gain j b) (n + 1) := by
  have hsum : ∑ k ∈ Finset.range (n + 1), binomialWeight n p k = 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_binomialWeight n p
  calc
    1 = ∑ k ∈ Finset.range (n + 1), binomialWeight n p k := hsum.symm
    _ ≤ ∑ k ∈ Finset.range (n + 1), capacity (binomialWeight n p) (gain j b) k := by
      apply Finset.sum_le_sum
      intro k hk
      apply (le_div_iff₀ (gain_pos j b k)).2
      simpa using mul_le_mul_of_nonneg_left (gain_le_one j b k)
        (binomialWeight_nonneg (n := n) (j := k) hp0 hp1)
    _ = prefixCapacity (binomialWeight n p) (gain j b) (n + 1) := rfl

/-- The explicit least-crossing witness used for the flagged greedy allocation. -/
theorem flaggedGreedyCrossExists (n b : ℕ) (j : Fin (n + 1)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ m, GreedyCross (binomialWeight n p) (gain j b) m :=
  greedyCrossExists_of_prefix _ _ (one_le_flaggedPrefixCapacity n b j hp0 hp1)

/-- Greedy output law: fill low-count coordinates to capacity, then place the residual mass. -/
def greedyAllocation (n b : ℕ) (j : Fin (n + 1)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Fin (n + 1) → ℝ :=
  fun k => greedyMass (binomialWeight n p) (gain j b)
    (flaggedGreedyCrossExists n b j hp0 hp1) k

/-- Extend a finite output law by zero to all natural-number coordinates. -/
private def finExtend {n : ℕ} (q : Fin (n + 1) → ℝ) : ℕ → ℝ :=
  fun k => if hk : k < n + 1 then q ⟨k, hk⟩ else 0

private lemma finExtend_nonneg {n : ℕ} {q : Fin (n + 1) → ℝ}
    (hq : ∀ k, 0 ≤ q k) (k : ℕ) : 0 ≤ finExtend q k := by
  by_cases hk : k < n + 1
  · simp [finExtend, hk, hq]
  · simp [finExtend, hk]

private lemma sum_range_finExtend {n : ℕ} (q : Fin (n + 1) → ℝ) :
    ∑ k ∈ Finset.range (n + 1), finExtend q k = ∑ k, q k := by
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp [finExtend, Finset.mem_range.mp hk]

/-- The explicit greedy allocation is a probability law. -/
theorem greedyAllocation_mem_probabilitySimplex (n b : ℕ) (j : Fin (n + 1)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    greedyAllocation n b j hp0 hp1 ∈ ProbabilitySimplex n := by
  constructor
  · intro k
    exact greedyMass_nonneg (fun k => binomialWeight_nonneg (n := n) (j := k) hp0 hp1)
      (gain_pos j b) (flaggedGreedyCrossExists n b j hp0 hp1) k
  · rw [← sum_range_finExtend]
    calc
      (∑ k ∈ Finset.range (n + 1), finExtend (greedyAllocation n b j hp0 hp1) k) =
          ∑ k ∈ Finset.range (n + 1),
            greedyMass (binomialWeight n p) (gain j b)
              (flaggedGreedyCrossExists n b j hp0 hp1) k := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [finExtend, greedyAllocation, Finset.mem_range.mp hk]
      _ = 1 := sum_greedyMass_range _ _ (flaggedGreedyCrossExists n b j hp0 hp1)
        (greedyCutoff_add_one_le_of_prefix _ _ (one_le_flaggedPrefixCapacity n b j hp0 hp1))

/-- No other conditional output law scores above the explicit greedy allocation. -/
theorem conditionalScore_le_greedyAllocation (n b : ℕ) (j : Fin (n + 1)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : Fin (n + 1) → ℝ)
    (hq : q ∈ ProbabilitySimplex n) :
    conditionalScore n p b j q ≤ conditionalScore n p b j (greedyAllocation n b j hp0 hp1) := by
  have hopt := greedyMass_optimal (n + 1)
    (fun k => binomialWeight_nonneg (n := n) (j := k) hp0 hp1) (gain_pos j b)
    (gain_antitone j b) (flaggedGreedyCrossExists n b j hp0 hp1)
    (greedyCutoff_add_one_le_of_prefix _ _ (one_le_flaggedPrefixCapacity n b j hp0 hp1))
    (finExtend q) (finExtend_nonneg hq.1) (by rw [sum_range_finExtend, hq.2])
  calc
    conditionalScore n p b j q =
        ∑ k ∈ Finset.range (n + 1),
          min (binomialWeight n p k) (gain j b k * finExtend q k) := by
      rw [conditionalScore, Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k hk
      simp [finExtend, Finset.mem_range.mp hk]
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          min (binomialWeight n p k) (gain j b k *
            greedyMass (binomialWeight n p) (gain j b)
              (flaggedGreedyCrossExists n b j hp0 hp1) k) := hopt
    _ = conditionalScore n p b j (greedyAllocation n b j hp0 hp1) := by
      rw [conditionalScore, Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k hk
      simp [greedyAllocation, Finset.mem_range.mp hk]

/-- The conditional supremum is exactly the score of the explicit greedy allocation. -/
theorem conditionalOptimum_eq_greedyAllocation (n b : ℕ) (j : Fin (n + 1)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    conditionalOptimum n p b j = conditionalScore n p b j (greedyAllocation n b j hp0 hp1) := by
  apply le_antisymm
  · apply conditionalOptimum_le
    intro q hq
    exact conditionalScore_le_greedyAllocation n b j hp0 hp1 q hq
  · exact le_conditionalOptimum n p b j (greedyAllocation_mem_probabilitySimplex n b j hp0 hp1)

/-- The total finite flagged error written with its explicit conditional greedy maximizers. -/
theorem flaggedError_eq_two_sum_one_sub_greedyAllocation (n b : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    flaggedError n p b = 2 * ∑ j : Fin (n + 1), binomialWeight n p j *
      (1 - conditionalScore n p b j (greedyAllocation n b j hp0 hp1)) := by
  unfold flaggedError
  apply congrArg (fun x : ℝ => 2 * x)
  apply Finset.sum_congr rfl
  intro j hj
  rw [conditionalOptimum_eq_greedyAllocation n b j hp0 hp1]

end

end Decoupling.Flagged
