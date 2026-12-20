import Decoupling.Probability.FiniteFlagModel

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-- One-copy weights are nonnegative for a probability parameter. -/
theorem flagSampleWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : FlagSample) : 0 ≤ flagSampleWeight p x := by
  unfold flagSampleWeight
  apply mul_nonneg <;> split_ifs <;> linarith

/-- Product weights are nonnegative for a probability parameter. -/
theorem flagBlockWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    (ω : FlagBlock n) : 0 ≤ flagBlockWeight p ω := by
  unfold flagBlockWeight
  exact Finset.prod_nonneg fun i _ => flagSampleWeight_nonneg hp0 hp1 (ω i)

/-- Events have nonnegative product probability. -/
theorem flagProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (A : FlagBlock n → Prop) [DecidablePred A] : 0 ≤ flagProb p n A := by
  classical
  unfold flagProb
  apply Finset.sum_nonneg
  intro ω _
  exact mul_nonneg (flagBlockWeight_nonneg hp0 hp1 ω) (by split_ifs <;> norm_num)

/-- Product probability is monotone in the event. -/
theorem flagProb_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    (A B : FlagBlock n → Prop) [DecidablePred A] [DecidablePred B]
    (hAB : ∀ ω, A ω → B ω) : flagProb p n A ≤ flagProb p n B := by
  classical
  unfold flagProb
  apply Finset.sum_le_sum
  intro ω _
  by_cases hA : A ω
  · have hB : B ω := hAB ω hA
    simp only [hA, hB, ite_true]
    exact le_rfl
  · by_cases hB : B ω
    · simp only [hA, hB, ite_true, ite_false, mul_zero, mul_one]
      exact flagBlockWeight_nonneg hp0 hp1 ω
    · simp only [hA, hB, ite_false, mul_zero]
      exact le_rfl

/-- Every product probability is at most one. -/
theorem flagProb_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (A : FlagBlock n → Prop) [DecidablePred A] : flagProb p n A ≤ 1 := by
  classical
  calc
    flagProb p n A ≤ ∑ ω : FlagBlock n, flagBlockWeight p ω := by
      unfold flagProb
      apply Finset.sum_le_sum
      intro ω _
      by_cases hA : A ω
      · simp only [hA, ite_true, mul_one]
        exact le_rfl
      · simp only [hA, ite_false, mul_zero]
        exact flagBlockWeight_nonneg hp0 hp1 ω
    _ = 1 := sum_flagBlockWeight p n

/-- The constant block with no supplied pair and one demanded pair in every copy. -/
def flagAllPlusBlock (n : ℕ) : FlagBlock n := fun _ => ![False, True]

/-- The signed sum of the constant all-`+1` block is `n`. -/
theorem flagBlockSum_allPlus (n : ℕ) : flagBlockSum (flagAllPlusBlock n) = n := by
  classical
  simp [flagBlockSum, flagAllPlusBlock, flagSampleValue]

/-- The product weight of the constant all-`+1` block is `(p * (1 - p)) ^ n`. -/
theorem flagBlockWeight_allPlus (p : ℝ) (n : ℕ) :
    flagBlockWeight p (flagAllPlusBlock n) = (p * (1 - p)) ^ n := by
  classical
  calc
    flagBlockWeight p (flagAllPlusBlock n) = ∏ _i : Fin n, p * (1 - p) := by
      unfold flagBlockWeight
      apply Finset.prod_congr rfl
      intro i _
      simp [flagAllPlusBlock, flagSampleWeight]
      ring
    _ = (p * (1 - p)) ^ n := by simp

/-- The all-`+1` atom belongs to every tail whose real threshold is at most `n`. -/
private lemma flagProb_ge_atom_of_budget_le (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {n : ℕ} (b : ℝ) (hb : b ≤ (n : ℝ)) :
    ((p : ℝ) * (1 - (p : ℝ))) ^ n ≤
      flagProb p n (fun ω => b ≤ flagBlockSum ω) := by
  classical
  have hmem : b ≤ flagBlockSum (flagAllPlusBlock n) := by
    rw [flagBlockSum_allPlus]
    exact hb
  calc
    ((p : ℝ) * (1 - (p : ℝ))) ^ n =
        flagBlockWeight (p : ℝ) (flagAllPlusBlock n) *
          (if b ≤ flagBlockSum (flagAllPlusBlock n) then 1 else 0) := by
      rw [ite_eq_left hmem, mul_one, flagBlockWeight_allPlus]
    _ ≤ ∑ ω : FlagBlock n, flagBlockWeight (p : ℝ) ω *
          (if b ≤ flagBlockSum ω then 1 else 0) := by
      apply Finset.single_le_sum
        (s := Finset.univ)
        (f := fun ω : FlagBlock n => flagBlockWeight (p : ℝ) ω *
          (if b ≤ flagBlockSum ω then 1 else 0))
      · intro ω _
        exact mul_nonneg (flagBlockWeight_nonneg hp0.le hp1.le ω)
          (by split_ifs <;> norm_num)
      · exact Finset.mem_univ _

/-- The all-`+1` atom gives a uniform lower bound on every nonempty tail event. -/
theorem flagProb_tail_ge_atom (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {n t : ℕ} (ht : t ≤ n) :
    ((p : ℝ) * (1 - (p : ℝ))) ^ n ≤
      flagProb p n (fun ω => (t : ℝ) ≤ flagBlockSum ω) := by
  exact flagProb_ge_atom_of_budget_le p hp0 hp1 (t : ℝ) (by exact_mod_cast ht)

/-- Minus the logarithm of a product probability is nonnegative. -/
private lemma neg_log_flagProb_nonneg (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (n : ℕ) (b : ℤ) :
    0 ≤ -Real.log (flagProb p n (fun ω => (b : ℝ) ≤ flagBlockSum ω)) := by
  rw [neg_nonneg]
  exact Real.log_nonpos (flagProb_nonneg hp0.le hp1.le n _)
    (flagProb_le_one hp0.le hp1.le n _)

/-- The atom bound gives a linear upper bound on minus the log tail probability. -/
private lemma neg_log_flagProb_le_of_budget_le (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {n : ℕ} (b : ℤ) (hb : (b : ℝ) ≤ (n : ℝ)) :
    -Real.log (flagProb p n (fun ω => (b : ℝ) ≤ flagBlockSum ω)) ≤
      (n : ℝ) * -Real.log ((p : ℝ) * (1 - (p : ℝ))) := by
  let v : ℝ := (p : ℝ) * (1 - (p : ℝ))
  have hv : 0 < v := mul_pos hp0 (sub_pos.mpr hp1)
  have hatom : v ^ n ≤ flagProb p n (fun ω => (b : ℝ) ≤ flagBlockSum ω) :=
    flagProb_ge_atom_of_budget_le p hp0 hp1 (b : ℝ) hb
  have hlog : (n : ℝ) * Real.log v ≤
      Real.log (flagProb p n (fun ω => (b : ℝ) ≤ flagBlockSum ω)) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hv n) hatom
  change -Real.log (flagProb p n (fun ω => (b : ℝ) ≤ flagBlockSum ω)) ≤
    (n : ℝ) * -Real.log v
  calc
    -Real.log (flagProb p n (fun ω => (b : ℝ) ≤ flagBlockSum ω)) ≤
        -((n : ℝ) * Real.log v) := neg_le_neg hlog
    _ = (n : ℝ) * -Real.log v := by ring

/-- Eventual constant lower bound for the large-deviation normalization. -/
theorem flagProb_log_div_eventual_lower (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (b : ℕ → ℤ) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      C ≤ -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / (n : ℝ) := by
  refine ⟨0, ?_⟩
  filter_upwards [] with n
  exact div_nonneg (neg_log_flagProb_nonneg p hp0 hp1 n (b n)) (Nat.cast_nonneg n)

/-- Eventual constant upper bound for the large-deviation normalization. -/
theorem flagProb_log_div_eventual_upper (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (b : ℕ → ℤ) {β : ℝ}
    (hb : Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 β)) (hβ : β < 1) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) / (n : ℝ) ≤ C := by
  refine ⟨-Real.log ((p : ℝ) * (1 - (p : ℝ))), ?_⟩
  have hratio : ∀ᶠ n in atTop, (b n : ℝ) / (n : ℝ) < 1 :=
    (tendsto_order.1 hb).2 1 hβ
  filter_upwards [hratio, eventually_gt_atTop 0] with n hn hnpos
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hbn : (b n : ℝ) ≤ (n : ℝ) := ((div_lt_one hnreal).mp hn).le
  apply (div_le_iff₀ hnreal).2
  simpa only [mul_comm] using neg_log_flagProb_le_of_budget_le p hp0 hp1 (b n) hbn

/-- Positivity of the moderate-deviation denominator from positivity of `b²/n`. -/
private lemma moderate_denominator_pos (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {n : ℕ} (b : ℤ)
    (hbn : 0 < (b : ℝ) ^ 2 / (n : ℝ)) :
    0 < (b : ℝ) ^ 2 / (4 * (p : ℝ) * (1 - (p : ℝ)) * (n : ℝ)) := by
  have hn0 : n ≠ 0 := by
    intro hn
    subst n
    norm_num at hbn
  have hnreal : 0 < (n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hn0
  have hbpos : 0 < (b : ℝ) ^ 2 := (div_pos_iff_of_pos_right hnreal).mp hbn
  have hv : 0 < 4 * (p : ℝ) * (1 - (p : ℝ)) :=
    mul_pos (mul_pos (by norm_num) hp0) (sub_pos.mpr hp1)
  exact div_pos hbpos (mul_pos hv hnreal)

/-- Eventual constant lower bound for the moderate-deviation normalization. -/
theorem flagProb_log_div_md_eventual_lower (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (b : ℕ → ℤ)
    (hb2 : Tendsto (fun n => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      C ≤ -Real.log (flagProb p n (fun ω => (b n : ℝ) ≤ flagBlockSum ω)) /
        ((b n : ℝ) ^ 2 / (4 * (p : ℝ) * (1 - (p : ℝ)) * (n : ℝ))) := by
  refine ⟨0, ?_⟩
  filter_upwards [hb2.eventually_gt_atTop 0] with n hn
  exact div_nonneg (neg_log_flagProb_nonneg p hp0 hp1 n (b n))
    (moderate_denominator_pos p hp0 hp1 (b n) hn).le

end

end Decoupling.Probability
