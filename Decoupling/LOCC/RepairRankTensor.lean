import Decoupling.LOCC.RepairRank
import Decoupling.LOCC.RepairRankCut

/-!
# Operator rank of regrouped blocks and sparse truncations

The local decomposition can have different lengths on different sites.
A retained term of the cut pays for at most k expensive error factors.
-/

open QIT Matrix
open scoped Kronecker

namespace Decoupling.LOCC.OpRankLE
noncomputable section

variable {a b : Type}
  {m r d : ℕ}

/-- A heterogeneous tensor of product decompositions can be regrouped
by laboratory, with a single dependent tuple indexing the local terms. -/
theorem tensor (A : Fin m → CMatrix (a × b)) (n : Fin m → ℕ)
    (h : ∀ i, OpRankLE (A i) (n i)) :
    OpRankLE (RepairRankCut.tensor A) (∏ i, n i) := by
  unfold OpRankLE OperatorTerms at h
  choose F G he using h
  let L (p : ∀ i, Fin (n i)) : CMatrix (TensorPower a m) :=
    Matrix.of fun x y ↦ ∏ i, F i (p i) (tensorPowerEquiv m x i) (tensorPowerEquiv m y i)
  let R (p : ∀ i, Fin (n i)) : CMatrix (TensorPower b m) :=
    Matrix.of fun x y ↦ ∏ i, G i (p i) (tensorPowerEquiv m x i) (tensorPowerEquiv m y i)
  refine of_sum L R ?_ (by simp)
  ext x y
  simp only [RepairRankCut.tensor, he, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    L, R, Matrix.of_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.prod_mul_distrib

theorem tensor_const (A : Fin m → CMatrix (a × b)) (h : ∀ i, OpRankLE (A i) r) :
    OpRankLE (RepairRankCut.tensor A) (r^m) := by
  simpa using tensor A (fun _ ↦ r) h

private theorem sparse_bound (S : Finset (Fin m)) (k : ℕ) (hk : S.card ≤ k)
    (hr : 1 ≤ r) (hd : 1 ≤ d) :
    (∏ i, if i ∈ S then d else r) ≤ r^m * d^k := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    show Finset.univ.filter (fun i ↦ i ∈ S) = S by ext; simp, mul_comm]
  have hle : (Finset.univ.filter (fun i ↦ i ∉ S)).card ≤ m := by
    exact (Finset.card_filter_le _ _).trans (by simp)
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_right hr hle)
    (Nat.pow_le_pow_right hd hk)

/-- Truncation with a uniform inexpensive part and arbitrary error matrices. -/
theorem cut (A B : Fin m → CMatrix (a × b)) (k : ℕ)
    (hB : ∀ i, OpRankLE (B i) r) (hD : ∀ i, OpRankLE (A i - B i) d)
    (hr : 1 ≤ r) (hd : 1 ≤ d) :
    OpRankLE (RepairRankCut.cut A B k) (2^m * r^m * d^k) := by
  let s := (Finset.univ : Finset (Fin m)).powerset.filter (fun S ↦ S.card ≤ k)
  have hs : s.card ≤ 2^m := by
    exact (Finset.card_filter_le _ _).trans (by simp)
  rw [Nat.mul_assoc]
  refine mono (sum_le (n := r^m * d^k) s
    (fun S ↦ RepairRankCut.tensor (fun i ↦ if i ∈ S then A i - B i else B i)) ?_)
    (Nat.mul_le_mul_right _ hs)
  intro S hS
  apply mono _ (sparse_bound S k (Finset.mem_filter.mp hS).2 hr hd)
  apply tensor
  intro i
  by_cases hi : i ∈ S
  · simpa only [ite_eq_left hi] using hD i
  simpa only [ite_eq_right hi] using hB i

end
end Decoupling.LOCC.OpRankLE
