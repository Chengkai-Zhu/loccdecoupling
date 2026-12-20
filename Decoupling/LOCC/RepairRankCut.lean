import QIT.Util.Matrix.KroneckerNorm
import QIT.Util.TensorPower

/-!
# Truncating operator tensor products by the number of errors

The order of the output registers is Alice first and Bob second. Each
summand can therefore be used directly in a bipartite Schmidt-rank bound.
-/

open QIT
open scoped Matrix Matrix.Norms.L2Operator
namespace Decoupling.LOCC.RepairRankCut
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {m : ℕ}

/-- Tensor a possibly different bipartite operator at each site. -/
def tensor (A : Fin m → CMatrix (a × b)) : CMatrix (TensorPower a m × TensorPower b m) :=
  fun x y ↦ ∏ i, A i (tensorPowerEquiv m x.1 i, tensorPowerEquiv m x.2 i)
    (tensorPowerEquiv m y.1 i, tensorPowerEquiv m y.2 i)

/-- Keep only words with at most `k` error operators in the expansion of
the exact tensor as the product of `B i + (A i - B i)`. -/
def cut (A B : Fin m → CMatrix (a × b)) (k : ℕ) :
    CMatrix (TensorPower a m × TensorPower b m) :=
  ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun S ↦ S.card ≤ k),
    tensor (fun i ↦ if i ∈ S then A i - B i else B i)

private theorem reindex_norm (e : a ≃ b) (M : CMatrix a) :
    ‖Matrix.reindex e e M‖ = ‖M‖ := by
  let E : CMatrix a ≃⋆ₐ[ℂ] CMatrix b :=
    { Matrix.reindexAlgEquiv ℂ ℂ e with
      map_star' := fun _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Isometry E := NonUnitalStarAlgHom.isometry _ E.injective
  exact hi.norm_map_of_map_zero (map_zero _) M

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
/-- Splitting off a site regroups Alice and Bob after the Kronecker product. -/
theorem tensor_succ (A : Fin (m+1) → CMatrix (a × b)) :
    tensor A =
      let e := Equiv.prodProdProdComm a b (TensorPower a m) (TensorPower b m)
      Matrix.reindex e e (Matrix.kronecker (A 0) (tensor (fun i : Fin m ↦ A i.succ))) := by
  ext x y
  unfold tensor
  rw [Fin.prod_univ_succ]
  rfl

/-- The operator norm is the product of the local operator norms. -/
theorem norm_tensor (A : Fin m → CMatrix (a × b)) :
    ‖tensor A‖ = ∏ i, ‖A i‖ := by
  induction m with
  | zero =>
    have he : tensor A = (1 : CMatrix (PUnit × PUnit)) := by
      ext i j
      change PUnit.{1} × PUnit.{1} at i j
      rw [Subsingleton.elim i j, Matrix.one_apply_eq]
      simp [tensor]
    rw [he]
    change ‖(1 : CMatrix (PUnit.{1} × PUnit.{1}))‖ = _
    simp
  | succ m ih =>
    rw [tensor_succ]
    refine (reindex_norm (Equiv.prodProdProdComm a b (TensorPower a m) (TensorPower b m))
      (Matrix.kronecker (A 0) (tensor (fun i : Fin m ↦ A i.succ)))).trans ?_
    rw [matrix_l2_opNorm_kronecker, ih, Fin.prod_univ_succ]

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem tensor_expand (A B : Fin m → CMatrix (a × b)) :
    tensor A = ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
      tensor (fun i ↦ if i ∈ S then A i - B i else B i) := by
  ext x y
  let f (i : Fin m) (M : CMatrix (a × b)) :=
    M (tensorPowerEquiv m x.1 i, tensorPowerEquiv m x.2 i)
      (tensorPowerEquiv m y.1 i, tensorPowerEquiv m y.2 i)
  have h (i : Fin m) : f i (A i) = f i (A i - B i) + f i (B i) := by
    simp [f]
  rw [Matrix.sum_apply]
  change (∏ i, f i (A i)) =
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
      ∏ i, f i (if i ∈ S then A i - B i else B i)
  simp_rw [h]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp_rw [apply_ite (f _) ]
  rw [Finset.prod_ite]
  simp [Finset.sdiff_eq_filter]

theorem norm_word_le (A B : Fin m → CMatrix (a × b)) (S : Finset (Fin m))
    {δ : ℝ} (hb : ∀ i, ‖B i‖ ≤ 1) (he : ∀ i, ‖A i - B i‖ ≤ δ) :
    ‖tensor (fun i ↦ if i ∈ S then A i - B i else B i)‖ ≤ δ ^ S.card := by
  rw [norm_tensor]
  calc
    _ ≤ ∏ i, if i ∈ S then δ else 1 := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
      split
      · exact he i
      · exact hb i
    _ = δ ^ S.card := by
      rw [Finset.prod_ite_mem (Finset.univ : Finset (Fin m)) S (fun _ ↦ δ)]
      simp

/-- No independence is assumed of the input on which the operators act. -/
theorem cut_error (A B : Fin m → CMatrix (a × b)) (k : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hb : ∀ i, ‖B i‖ ≤ 1) (he : ∀ i, ‖A i - B i‖ ≤ δ) :
    ‖tensor A - cut A B k‖ ≤ 2 ^ m * δ ^ (k+1) := by
  let W (S : Finset (Fin m)) := tensor (fun i ↦ if i ∈ S then A i - B i else B i)
  let U := (Finset.univ : Finset (Fin m)).powerset
  let T := U.filter (fun S ↦ ¬ S.card ≤ k)
  have ht : tensor A = cut A B k + ∑ S ∈ T, W S := by
    rw [tensor_expand A B]
    exact (Finset.sum_filter_add_sum_filter_not U (fun S ↦ S.card ≤ k) W).symm
  have hc : (T.card : ℝ) ≤ 2 ^ m := by
    have h := Finset.card_le_card (Finset.filter_subset (fun S ↦ ¬ S.card ≤ k) U)
    simp only [U, Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  rw [ht, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _S ∈ T, δ ^ (k+1) := by
      refine Finset.sum_le_sum fun S hS ↦ (norm_word_le A B S hb he).trans ?_
      exact pow_le_pow_of_le_one hδ hδ' (Nat.lt_of_not_le (Finset.mem_filter.mp hS).2)
    _ = T.card * δ ^ (k+1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

end
end Decoupling.LOCC.RepairRankCut
