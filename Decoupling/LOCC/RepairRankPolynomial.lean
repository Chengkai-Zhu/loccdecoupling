import Decoupling.LOCC.RepairRankTensor

/-!
# Polynomial filters at low operator rank

The cost depends on the degree and the number of sites in the block.
The local operator in a single site only incurs its one-pair rank.
-/

open QIT Matrix

namespace Decoupling.LOCC.OpRankLE
noncomputable section

variable {a b : Type} [DecidableEq a] [DecidableEq b] {m r d : ℕ}

theorem tensor_site (i : Fin m) (P : CMatrix (a × b)) (hP : OpRankLE P r) :
    OpRankLE (RepairRankCut.tensor (fun j ↦ if i = j then P else 1)) r := by
  have h (j : Fin m) : OpRankLE (if i = j then P else 1) (if i = j then r else 1) := by
    by_cases h : i = j
    · simpa [h] using hP
    simpa [h] using one a b
  simpa using tensor _ _ h

variable [Fintype a] [Fintype b]

/-- Polynomial evaluation can be bounded term by term over the reals. -/
theorem aeval {A : CMatrix (a × b)} (h : OpRankLE A r) (hr : 1 ≤ r)
    (p : Polynomial ℝ) (hd : p.natDegree ≤ d) :
    OpRankLE (Polynomial.aeval A p) ((d+1) * r^d) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  have hsum := sum_le (Finset.range (d+1)) (fun i ↦ p.coeff i • A^i) (n := r^d)
    (fun i hi ↦ ((h.pow i).real_smul _).mono
      (Nat.pow_le_pow_right hr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
  rwa [Finset.card_range] at hsum

theorem aeval_sum_compl (S : Fin m → CMatrix (a × b)) (h : ∀ i, OpRankLE (S i) r)
    (hm : 1 ≤ m) (p : Polynomial ℝ) (hd : p.natDegree ≤ d) :
    OpRankLE (Polynomial.aeval (∑ i, (1 - S i)) p) ((d+1) * (m * (1+r))^d) := by
  have hs := sum_le Finset.univ (fun i ↦ 1 - S i) (fun i _ ↦ (one a b).sub (h i))
  rw [Finset.card_univ, Fintype.card_fin] at hs
  exact hs.aeval (Nat.one_le_iff_ne_zero.mpr (by positivity)) p hd

/-- Binary-logarithmic form, allowing the block length to be a power of two. -/
theorem aeval_sum_compl_pow (S : Fin m → CMatrix (a × b)) (h : ∀ i, OpRankLE (S i) r)
    (hm : 1 ≤ m) (p : Polynomial ℝ) (hd : p.natDegree ≤ d) (j k : ℕ)
    (hj : m ≤ 2^j) (hk : 1+r ≤ 2^k) :
    OpRankLE (Polynomial.aeval (∑ i, (1 - S i)) p) (2^(d * (1+j+k))) := by
  apply (aeval_sum_compl S h hm p hd).mono
  calc
    _ ≤ 2^d * (2^j * 2^k)^d := Nat.mul_le_mul d.lt_two_pow_self
      (Nat.pow_le_pow_left (Nat.mul_le_mul hj hk) _)
    _ = _ := by rw [← pow_add, ← pow_mul, ← pow_add]; congr 1; ring

end
end Decoupling.LOCC.OpRankLE
