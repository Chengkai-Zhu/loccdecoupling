import Decoupling.LOCC.RepairOracleSingle

/-! A two-row union bound. The law on each row may have arbitrarily
correlated sites. Only the rows are sampled independently. -/
open QIT Matrix
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n q B : ℕ} {ρ σ : State (a × b)} {p : ℝ}
variable {ι : Type} [Fintype ι]

def oracleCollision (x : Fin B → Fin q → Fin 2) : Prop :=
  ∃ i j : Fin B, i ≠ j ∧ x i ≠ 0 ∧ x j ≠ 0

theorem oracleNoCollision {x : Fin B → Fin q → Fin 2} (h : ¬ oracleCollision x) (i : Fin q) :
    bellFlagCount (fun j ↦ x j i) ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro j hj k hk
  by_contra hjk
  exact h ⟨j,k,hjk,fun he ↦ by simp [he] at hj,fun he ↦ by simp [he] at hk⟩

open scoped Classical in
private theorem oraclePairProb (w : ι → ℝ) (x : ι → Fin q → Fin 2)
    (hw : ∑ i, w i = 1) (i j : Fin B) (hij : i ≠ j) :
    (∑ z : Fin B → ι, if x (z i) ≠ 0 ∧ x (z j) ≠ 0 then ∏ l, w (z l) else 0) =
      (∑ k, if x k ≠ 0 then w k else 0)^2 := by
  let g (k : Fin B) (s : ι) : ℝ :=
    w s * (if k = i then (if x s ≠ 0 then 1 else 0) else 1) *
      (if k = j then (if x s ≠ 0 then 1 else 0) else 1)
  let d := ∑ k, if x k ≠ 0 then w k else 0
  calc
    _ = ∑ z : Fin B → ι, ∏ k, g k (z k) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      by_cases hi : x (z i) = 0 <;> by_cases hj : x (z j) = 0 <;> simp [hi,hj]
    _ = ∏ k : Fin B, ∑ s, g k s := (Fintype.prod_sum g).symm
    _ = ∏ k : Fin B, (if k = i then d else 1) * (if k = j then d else 1) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases h : k = i
      · subst k
        simp [g,d,hij,mul_ite]
      by_cases h' : k = j
      · subst k
        simp [g,d,h,mul_ite]
      simp [g,h,h',hw]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [d,pow_two]

open scoped Classical in
theorem oracleCollision_bound (w : ι → ℝ) (x : ι → Fin q → Fin 2)
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (ht : (∑ i, if x i ≠ 0 then w i else 0) ≤ p) (B : ℕ) :
    (∑ z : Fin B → ι, if oracleCollision (fun j ↦ x (z j)) then ∏ j, w (z j) else 0) ≤
      (B : ℝ)^2 * p^2 := by
  let t (i j : Fin B) (z : Fin B → ι) : ℝ :=
    if i ≠ j ∧ x (z i) ≠ 0 ∧ x (z j) ≠ 0 then ∏ k, w (z k) else 0
  have ht0 (i j : Fin B) (z) : 0 ≤ t i j z := by
    unfold t
    split
    · exact Finset.prod_nonneg fun k _ ↦ hw0 _
    exact le_rfl
  calc
    _ ≤ ∑ z : Fin B → ι, ∑ i, ∑ j, t i j z := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      split
      · rename_i he
        obtain ⟨i,j,hij,h₁,h₂⟩ := he
        apply le_trans _ (Finset.single_le_sum (f := fun i ↦ ∑ j, t i j z)
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ht0 i j z) (Finset.mem_univ i))
        apply le_trans _ (Finset.single_le_sum (f := fun j ↦ t i j z)
          (fun j _ ↦ ht0 i j z) (Finset.mem_univ j))
        simp [t,hij,h₁,h₂]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ht0 i j z
    _ ≤ ∑ _i : Fin B, ∑ _j : Fin B, p^2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [t,hij,sq_nonneg]
      simp only [t,hij,ne_eq,not_false_eq_true,true_and]
      rw [oraclePairProb w x hw i j hij]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ by split; exact hw0 _; exact le_rfl) ht 2
    _ = _ := by simp [pow_two,mul_assoc]

end
end Decoupling.LOCC
