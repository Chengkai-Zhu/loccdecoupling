import Decoupling.LOCC.SignCorrectionRank

/-! Take the actual finite cutoff of a gate list in the real-valued stock bounds. -/

open Decoupling.LOCC Decoupling.LOCC.WeakStock

example {a b : Type} (gates : List (Gate a b)) {M : ℝ} (hM : m0 ≤ M) :
    4 * Real.logb 2 (∑ s, prob (stockList M gates) s ^ (3 / 4 : ℝ)) ≤ 6800 * M :=
  renyi_three_quarters_le hM (hmax gates)

example {a b : Type} (gates : List (Gate a b)) {M : ℝ} (hM : m0 ≤ M) :
    let hd : discarded (prob (stockList M gates)) (10000 * M) < 1 :=
      discarded_groups_lt_one hM (hmax gates)
    ((truncated (stockList M gates) (10000 * M) hd).amplitudeMatrix.rank : ℝ) ≤
      (2 : ℝ) ^ (10000 * M) :=
  truncated_rank_real_le _ _ _

#print axioms Decoupling.LOCC.WeakStock.renyi_three_quarters_le
#print axioms Decoupling.LOCC.WeakStock.truncated_rank_real_le
