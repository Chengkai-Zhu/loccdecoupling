import Decoupling.LOCC.SignCorrectionTruncation

/-! Regression checks for weak-stock truncation, including zero Schmidt probabilities,
a tie at the cutoff, an empty register and the smallest adaptive value of M. -/

open Decoupling.LOCC.WeakStock

example (i : Fin 2) : i ∈ kept (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 1 := by
  simp [kept, Real.rpow_neg, one_div]

example : discarded (fun i : Fin 2 ↦ if i = 0 then 1 else 0) 0 = 0 := by
  rw [discarded, Finset.sum_filter, Fin.sum_univ_two]
  norm_num

example : (groups (1 / 32) 0).length = 0 := by
  simp [groups]

example (H : ℕ) :
    ∑ s, prob (groups (1 / 32) H) s ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1700 * (1 / 32 : ℝ)) :=
  power_sum_le le_rfl H

example (H : ℕ) :
    2 * Real.sqrt (discarded (prob (groups (1 / 32) H)) (10000 * (1 / 32))) ≤ 1 / 2 :=
  truncation_error_le (M := 1 / 32) (δ := 1) le_rfl (by norm_num) (by norm_num) H

example (M δ T : ℝ) (hM : 1 / 32 ≤ M) (hT : 0 ≤ T)
    (he : M = T + Real.logb 2 (1 / δ)) (hδ : 0 < δ) (H : ℕ) :
    ∃ q : (Fin (groups M H).length → Fin 2) → ℝ,
      (∀ s, 0 ≤ q s) ∧ (∑ s, q s) = 1 ∧
      (Finset.univ.filter (fun s ↦ q s ≠ 0)).card ≤ 2 ^ ⌈10000 * M⌉₊ ∧
      2 * Real.sqrt (1 - (∑ s, Real.sqrt (prob (groups M H) s) * Real.sqrt (q s)) ^ 2) ≤
        δ / 2 :=
  exists_truncation hM hδ (by linarith) H

example (M : ℝ) (hM : 1 / 32 ≤ M) :
    ⌈10000 * M⌉₊ + 2 * ⌈400 * M⌉₊ ≤ ⌈11000 * M⌉₊ :=
  total_budget_le hM

#print axioms Decoupling.LOCC.WeakStock.kept_add_discarded
#print axioms Decoupling.LOCC.WeakStock.card_kept_le
#print axioms Decoupling.LOCC.WeakStock.discarded_le
#print axioms Decoupling.LOCC.WeakStock.normalized_nonneg
#print axioms Decoupling.LOCC.WeakStock.card_normalized_le
#print axioms Decoupling.LOCC.WeakStock.sum_normalized
#print axioms Decoupling.LOCC.WeakStock.overlap_sq
#print axioms Decoupling.LOCC.WeakStock.prob_nonneg
#print axioms Decoupling.LOCC.WeakStock.sum_prob
#print axioms Decoupling.LOCC.WeakStock.power_sum_le
#print axioms Decoupling.LOCC.WeakStock.discarded_groups_le
#print axioms Decoupling.LOCC.WeakStock.discarded_groups_lt_one
#print axioms Decoupling.LOCC.WeakStock.truncation_error_le
#print axioms Decoupling.LOCC.WeakStock.total_budget_le
#print axioms Decoupling.LOCC.WeakStock.exists_truncation
