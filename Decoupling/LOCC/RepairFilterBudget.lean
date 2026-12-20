import Decoupling.LOCC.RepairFilterOperator

/-!
# Choosing a block for a sublinear rank exponent

Taking B = 2^(2t) leaves room for a degree of order √B and a rank
exponent of order √B log B. The choice below uses only integer inequalities.
-/

namespace Decoupling.LOCC

private theorem sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith

/-- The exponent d(1+j+k), where B = 2^j and d ≤ K√B, can be made
at most B/L uniformly over all degrees up to the bound. -/
theorem repairFilter_budget (K : ℝ) (k L : ℕ) :
    ∃ B j d : ℕ, L ≤ B ∧ B ≤ 2^j ∧ K * Real.sqrt B ≤ d ∧ d * (1+j+k) * L ≤ B := by
  let N := ⌈K⌉₊
  let t := max 4 (max L (N * (3+k) * L))
  have ht : 4 ≤ t := le_max_left _ _
  have htL : L ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have hNk : N * (3+k) * L ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have ht1 : 1 ≤ t := by omega
  refine ⟨2^(t+t), t+t, N * 2^t, ?_, le_rfl, ?_, ?_⟩
  · exact htL.trans ((Nat.le_add_right t t).trans (Nat.lt_two_pow_self).le)
  · rw [pow_add, Nat.cast_mul, Real.sqrt_mul_self (by positivity), Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil K) (by positivity)
  · have htk : 1 + (t+t) + k ≤ (3+k)*t := by nlinarith
    calc
      _ ≤ N * 2^t * ((3+k)*t) * L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htk)
      _ = (N * (3+k) * L) * t * 2^t := by ring
      _ ≤ t^2 * 2^t := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hNk)
      _ ≤ 2^t * 2^t := Nat.mul_le_mul_right _ (sq_le_two_pow ht)
      _ = _ := (pow_add _ _ _).symm

end Decoupling.LOCC
