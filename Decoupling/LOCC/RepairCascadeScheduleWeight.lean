import Decoupling.LOCC.RepairCascadeScheduleGood
import Decoupling.LOCC.RepairOracleCollision

/-!
# Probability of a bad word under an independent bit law

At a single layer the row words are independent. The row failure indicators
therefore satisfy the two-row collision estimate. For several requested
subwords, only a union bound is needed, so their embeddings may overlap.
-/

open scoped Classical

namespace Decoupling.LOCC

noncomputable section

variable {f : ℕ → ℕ} {g : ℝ}

/-- Words good on every requested embedding. -/
def cascadeGoodSet (S : RepairCascadeSchedule f g) (i : ℕ) {n t : ℕ}
    (e : Fin t → (Fin (S.m i) ↪ Fin n)) : Finset (Fin n → Fin 2) :=
  Finset.univ.filter (fun x => ∀ j, CascadeGood S i (x ∘ e j))

@[simp] theorem mem_cascadeGoodSet {S : RepairCascadeSchedule f g} {i n t : ℕ}
    {e : Fin t → (Fin (S.m i) ↪ Fin n)} {x : Fin n → Fin 2} :
    x ∈ cascadeGoodSet S i e ↔ ∀ j, CascadeGood S i (x ∘ e j) := by
  simp only [cascadeGoodSet, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem sum_iid_weights (I : Type) [Fintype I] [DecidableEq I]
    (w : Fin 2 → ℝ) (hw : ∑ j, w j = 1) :
    ∑ x : I → Fin 2, ∏ i, w (x i) = 1 := by
  rw [← Fintype.prod_sum (fun _ : I => w)]
  simp only [hw, Finset.prod_const_one]

private theorem sum_embedded {m n : ℕ} (e : Fin m ↪ Fin n)
    (w : Fin 2 → ℝ) (hw : ∑ j, w j = 1) (u : (Fin m → Fin 2) → ℝ) :
    (∑ x : Fin n → Fin 2, u (x ∘ e) * ∏ j, w (x j)) =
      ∑ y : Fin m → Fin 2, u y * ∏ j, w (y j) := by
  let K := {j : Fin n // j ∉ Set.range e}
  let E : Fin m ⊕ K ≃ Fin n :=
    ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl K)).trans
      (Equiv.sumCompl (fun j => j ∈ Set.range e))
  let F : (Fin n → Fin 2) ≃ (Fin m → Fin 2) × (K → Fin 2) :=
    (E.symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  trans ∑ z : (Fin m → Fin 2) × (K → Fin 2),
    (u z.1 * ∏ j, w (z.1 j)) * ∏ j, w (z.2 j)
  · refine Fintype.sum_equiv F _ _ fun x => ?_
    rw [← E.prod_comp (fun j => w (x j)), Fintype.prod_sum_type, ← mul_assoc]
    rfl
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, sum_iid_weights K w hw, mul_one]

private theorem sum_bad_first {m : ℕ} (hm : m = 1)
    (w : Fin 2 → ℝ) :
    (∑ x : Fin m → Fin 2, if x ≠ 0 then ∏ j, w (x j) else 0) = w 1 := by
  subst m
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm, Fin.sum_univ_two]
  have h : (Equiv.funUnique (Fin 1) (Fin 2)).symm 1 ≠ 0 := by
    intro he
    exact one_ne_zero (congrFun he 0)
  have h0 : (Equiv.funUnique (Fin 1) (Fin 2)).symm 0 = 0 := rfl
  rw [h0, ite_eq_right (not_not.mpr rfl), zero_add, ite_eq_left h, Fin.prod_univ_one]
  rfl

/-- A single word drawn from the bit law fails with probability at most q i. -/
theorem cascadeBadWeight_le (S : RepairCascadeSchedule f g) (w : Fin 2 → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw : ∑ j, w j = 1) (hb : w 1 ≤ S.q 0) (i : ℕ) :
    (∑ x : Fin (S.m i) → Fin 2, if ¬CascadeGood S i x then ∏ j, w (x j) else 0) ≤ S.q i := by
  induction i with
  | zero =>
    refine le_trans (le_of_eq ?_) ((sum_bad_first S.m_zero w).trans_le hb)
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0 <;> simp [CascadeGood, hx]
  | succ i ih =>
    let W (x : Fin (S.m i) → Fin 2) := ∏ j, w (x j)
    let flag (x : Fin (S.m i) → Fin 2) : Fin 1 → Fin 2 :=
      if CascadeGood S i x then 0 else 1
    have hflag (x) : flag x ≠ 0 ↔ ¬CascadeGood S i x := by
      have hone : (1 : Fin 1 → Fin 2) ≠ 0 := fun he => one_ne_zero (congrFun he 0)
      by_cases h : CascadeGood S i x <;> simp [flag, h, hone]
    have hW : (∑ x, if flag x ≠ 0 then W x else 0) ≤ S.q i := by
      simpa only [hflag, W] using ih
    have h := oracleCollision_bound W flag (fun x => Finset.prod_nonneg fun j _ => hw0 _)
      (sum_iid_weights _ w hw) hW (S.B i)
    refine le_trans (le_of_eq ?_) (h.trans (S.q_succ i))
    let E := cascadeIndex S i
    let F : (Fin (S.m (i+1)) → Fin 2) ≃ (Fin (S.B i) → Fin (S.m i) → Fin 2) :=
      (E.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)
    refine Fintype.sum_equiv F _ _ fun x => ?_
    have he : ¬CascadeGood S (i+1) x ↔ oracleCollision (fun j => flag (F x j)) := by
      simp only [CascadeGood, oracleCollision, hflag]
      change (¬∀ j k, ¬CascadeGood S i (F x j) → ¬CascadeGood S i (F x k) → j = k) ↔ _
      constructor
      · intro hn
        by_contra hc
        apply hn
        intro j k hj hk
        exact by_contra fun hne => hc ⟨j, k, hne, hj, hk⟩
      · rintro ⟨j, k, hne, hj, hk⟩ h
        exact hne (h j k hj hk)
    refine ite_congr (propext he) (fun _ => ?_) (fun _ => rfl)
    rw [← E.prod_comp (fun j => w (x j)), Fintype.prod_prod_type]
    rfl

/-- Union bound for an arbitrary family of embeddings. No disjointness is assumed. -/
theorem cascadeGoodSet_weight (S : RepairCascadeSchedule f g) (i : ℕ) {n t : ℕ}
    (e : Fin t → (Fin (S.m i) ↪ Fin n)) (w : Fin 2 → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw : ∑ j, w j = 1) (hb : w 1 ≤ S.q 0) :
    1 - (t:ℝ) * S.q i ≤ ∑ x ∈ cascadeGoodSet S i e, ∏ j, w (x j) := by
  let W (x : Fin n → Fin 2) := ∏ j, w (x j)
  let bad (x : Fin (S.m i) → Fin 2) : ℝ := if ¬CascadeGood S i x then 1 else 0
  have hW (x) : 0 ≤ W x := Finset.prod_nonneg fun _ _ => hw0 _
  have hbad (x) : 0 ≤ bad x := by unfold bad; split <;> norm_num
  have hsingle (j : Fin t) : (∑ x, bad (x ∘ e j) * W x) ≤ S.q i := by
    unfold W
    rw [sum_embedded (e j) w hw bad]
    simpa only [bad, ite_mul, one_mul, zero_mul] using cascadeBadWeight_le S w hw0 hw hb i
  have hunion : (∑ x : Fin n → Fin 2, ∑ j, bad (x ∘ e j) * W x) ≤ (t:ℝ)*S.q i := by
    rw [Finset.sum_comm]
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ => hsingle j)
  rw [sub_le_iff_le_add, ← sum_iid_weights (Fin n) w hw, cascadeGoodSet, Finset.sum_filter]
  refine le_trans ?_ (add_le_add le_rfl hunion)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hn (j) := mul_nonneg (hbad (x ∘ e j)) (hW x)
  split
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hn j)
  · rename_i h
    obtain ⟨j, hj⟩ := not_forall.mp h
    rw [zero_add]
    exact (show W x = bad (x ∘ e j) * W x by simp [bad, hj]).le.trans
      (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ j))

end
end Decoupling.LOCC
