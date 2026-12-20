import Decoupling.Representation.DoubleCentralizer
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Polynomial density of products of triangular matrices

Eliminate entries below the diagonal from left to right, top to bottom in
each column. A row operation on the right factor is undone by a column
operation on the lower unitriangular factor. At a zero pivot we interpolate
in that diagonal entry, without changing the entries already eliminated.
-/

open QIT Matrix MvPolynomial

namespace Decoupling.Representation

variable {r : ℕ} (p : MvPolynomial (Fin r × Fin r) ℂ)

namespace WeylTriangular

private theorem line (A B : CMatrix (Fin r))
    (h : ∀ z : ℂ, z ≠ 0 → eval (fun ij ↦ (A + z • B) ij.1 ij.2) p = 0) :
    eval (fun ij ↦ A ij.1 ij.2) p = 0 := by
  let f : Fin r × Fin r → MvPolynomial Unit ℂ :=
    fun ij ↦ C (A ij.1 ij.2) + X () * C (B ij.1 ij.2)
  have he (x : Unit → ℂ) : eval x (bind₁ f p) =
      eval (fun ij ↦ (A + x () • B) ij.1 ij.2) p := by
    have he' := aeval_bind₁ x f p
    simpa only [aeval_eq_eval, f, map_add, map_mul, eval_C, eval_X, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] using he'
  have hz : bind₁ f p = 0 := by
    apply funext_set (fun _ ↦ ({0} : Set ℂ)ᶜ) (fun _ ↦ (Set.finite_singleton _).infinite_compl)
    intro x hx
    rw [he, h _ (hx () (Set.mem_univ _)), map_zero]
  simpa only [hz, map_zero, zero_smul, add_zero] using (he (fun _ ↦ 0)).symm

/-- The entries already eliminated before row `l` in column `k`. -/
private def cleared (k l : ℕ) (V : CMatrix (Fin r)) : Prop :=
  ∀ a b, b < a → (b.val < k ∨ b.val = k ∧ a.val < l) → V a b = 0

private def vanishes (k l : ℕ) : Prop :=
  ∀ L V : CMatrix (Fin r), (∀ i j, i < j → L i j = 0) → (∀ i, L i i = 1) →
    cleared k l V → eval (fun ij ↦ (L * V) ij.1 ij.2) p = 0

private theorem step (i j : Fin r) (h : vanishes p j.val (i.val + 1)) :
    vanishes p j.val i.val := by
  intro L V hl hd hv
  by_cases hij : j < i
  · have pivot (W : CMatrix (Fin r)) (hw : cleared j.val i.val W) (hn : W j j ≠ 0) :
        eval (fun ij ↦ (L * W) ij.1 ij.2) p = 0 := by
      let t := W i j / W j j
      have he : L * W = (L * transvection i j t) * (transvection i j (-t) * W) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (transvection i j t),
          transvection_mul_transvection_same i j hij.ne', add_neg_cancel,
          transvection_zero, Matrix.one_mul]
      rw [he]
      apply h
      · intro a b hab
        by_cases hb : b = j
        · subst b
          rw [mul_transvection_apply_same, hl a j hab, hl a i (hab.trans hij), mul_zero,
            add_zero]
        · rw [mul_transvection_apply_of_ne _ _ _ _ hb, hl a b hab]
      · intro a
        by_cases ha : a = j
        · subst a
          rw [mul_transvection_apply_same, hd j, hl j i hij, mul_zero, add_zero]
        · rw [mul_transvection_apply_of_ne _ _ _ _ ha, hd a]
      · intro a b hba hp
        by_cases ha : a = i
        · subst a
          rw [transvection_mul_apply_same]
          rcases hp with hb | ⟨hb, _⟩
          · rw [hw i b hba (.inl hb), hw j b hb (.inl hb), mul_zero, add_zero]
          · obtain rfl := Fin.ext hb
            rw [neg_mul, show t * W b b = W i b from div_mul_cancel₀ _ hn, add_neg_cancel]
        · rw [transvection_mul_apply_of_ne _ _ _ _ ha]
          exact hw a b hba (by omega)
    by_cases hn : V j j = 0
    · apply line p (L * V) (L * Matrix.single j j 1)
      intro z hz
      rw [← Matrix.mul_smul, ← Matrix.mul_add]
      apply pivot
      · intro a b hba hp
        have hne : ¬ (j = a ∧ j = b) := by omega
        simp [hne, hv a b hba hp]
      · simpa [hn] using hz
    · exact pivot V hv hn
  · apply h L V hl hd
    intro a b hba hp
    exact hv a b hba (by omega)

end WeylTriangular

open WeylTriangular

/-- Products of lower unitriangular and upper triangular complex matrices
determine polynomial functions on the entire matrix space. -/
theorem polynomial_zero_of_lower_upper
    (h : ∀ L U : CMatrix (Fin r), (∀ i j, i < j → L i j = 0) → (∀ i, L i i = 1) →
      (∀ i j, j < i → U i j = 0) → eval (fun ij ↦ (L * U) ij.1 ij.2) p = 0)
    (A : CMatrix (Fin r)) : eval (fun ij ↦ A ij.1 ij.2) p = 0 := by
  have start : vanishes p 0 0 := by
    refine Nat.decreasingInduction' (P := fun k ↦ vanishes p k 0) ?_ (Nat.zero_le r) ?_
    · intro k hk _ ih
      refine Nat.decreasingInduction' (P := vanishes p k) ?_ (Nat.zero_le r) ?_
      · intro l hl _ ih'
        exact step p ⟨l, hl⟩ ⟨k, hk⟩ ih'
      · intro L V hl hd hv
        apply ih L V hl hd
        intro a b hba hp
        exact hv a b hba (by omega)
    · intro L V hl hd hv
      exact h L V hl hd fun i j hji ↦ hv i j hji (.inl j.isLt)
  have he := start 1 A (fun _ _ hij ↦ Matrix.one_apply_ne hij.ne)
    (fun _ ↦ Matrix.one_apply_eq _) (by intro a b _ hp; omega)
  rwa [Matrix.one_mul] at he

end Decoupling.Representation
