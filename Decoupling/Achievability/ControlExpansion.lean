import Decoupling.Achievability.ControlSites
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import QIT.Util.Matrix.KroneckerNorm

/-!
# Product-unitary expansion for a shared finite control

Collect the coefficients of each matrix unit into one diagonal matrix on
Alice's control. Its norm is a maximum over labels. This keeps the cost
independent of the size of the quadrature, even with complex entries.
-/

open QIT Matrix Decoupling.LOCC
open scoped Matrix.Norms.L2Operator

namespace Decoupling.Achievability
noncomputable section

variable {a b ι : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype ι] {s : ℕ}
local instance {a : Type} [Fintype a] [DecidableEq a] : CStarAlgebra (CMatrix a) := {}

/-- Convert a finite sum of simple tensors to the gate-simulation input.
The factor four comes from expanding both local operators. -/
theorem productUnitaryExpansion (A : ι → CMatrix a) (B : ι → CMatrix b) :
    ∃ (D : ℕ) (U : Fin D → CMatrix a) (V : Fin D → CMatrix b) (w : Fin D → ℂ),
      (∀ j, U j ∈ Matrix.unitaryGroup a ℂ) ∧ (∀ j, V j ∈ Matrix.unitaryGroup b ℂ) ∧
      (∑ i, Matrix.kronecker (A i) (B i)) =
        ∑ j, w j • Matrix.kronecker (U j) (V j) ∧
      (∑ j, ‖w j‖) ≤ ∑ i, 4 * ‖A i‖ * ‖B i‖ := by
  choose u c hu hc using fun i ↦ CStarAlgebra.exists_sum_four_unitary (A i)
  choose v d hv hd using fun i ↦ CStarAlgebra.exists_sum_four_unitary (B i)
  let e := Fintype.equivFin (ι × Fin 4 × Fin 4)
  refine ⟨_,fun j ↦ (u (e.symm j).1 (e.symm j).2.1).val,
    fun j ↦ (v (e.symm j).1 (e.symm j).2.2).val,
    fun j ↦ c (e.symm j).1 (e.symm j).2.1 * d (e.symm j).1 (e.symm j).2.2,
    fun _ ↦ (u _ _).property,fun _ ↦ (v _ _).property,?_,?_⟩
  · rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hu, hv]
    ext p q
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      _ ≤ ∑ _j : Fin 4, ∑ _k : Fin 4, ‖A i‖ / 2 * (‖B i‖ / 2) := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul (hc i j) (hd i k) (norm_nonneg _) (by positivity)
      _ = _ := by simp; ring

private theorem entry_bound (H : CMatrix a) (i j : a) : ‖H i j‖ ≤ 2 * ‖H‖ := by
  obtain ⟨u,c,hu,hc⟩ := CStarAlgebra.exists_sum_four_unitary H
  conv_lhs => rw [hu, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 4, ‖H‖ / 2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (entry_norm_bound_of_unitary
        (u k).property _ _)).trans (hc k)
    _ = _ := by simp; ring

private theorem site_single_le (j : Fin s) (u v : a) :
    ‖siteMatrix j (Matrix.single u v (1 : ℂ))‖ ≤ 1 := by
  let E : CMatrix a := Matrix.single u v 1
  have he : Eᴴ * E = Matrix.single v v (1 : ℂ) := by simp [E]
  have hd : siteMatrix j (Matrix.single v v (1 : ℂ)) =
      Matrix.diagonal (fun x : Fin s → a ↦ if x j = v then (1 : ℂ) else 0) := by
    ext x y
    rw [siteMatrix, slotProd_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst y
      rw [ite_eq_left rfl, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl]
      have ht : (∏ k ∈ Finset.univ.erase j,
          (if k = j then (Matrix.single v v (1 : ℂ)) else (1 : CMatrix a)) (x k) (x k)) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
      rw [ht, mul_one]
      simp [Matrix.single_apply, eq_comm]
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    split
    · simp [Matrix.single_apply, eq_comm]
      grind
    · exact Matrix.one_apply_ne hk
  change ‖siteMatrix j E‖ ≤ 1
  rw [← sq_le_one_iff₀ (norm_nonneg _), sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
    siteMatrix_adjoint, siteMatrix_mul, he, hd, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    fun x ↦ by split <;> simp

variable {m : Type} [Fintype m] [DecidableEq m]

private abbrev Wires (a b : Type) (s : ℕ) := Fin s × a × a × b × b

private def leftTerm (H : m → CMatrix (a × b)) (i : Wires a b s) :
    CMatrix (m × (Fin s → a)) :=
  Matrix.kronecker
    (Matrix.diagonal fun l ↦ H l (i.2.1,i.2.2.2.1) (i.2.2.1,i.2.2.2.2))
    (siteMatrix i.1 (Matrix.single i.2.1 i.2.2.1 1))

private def rightTerm (i : Wires a b s) : CMatrix (Fin s → b) :=
  siteMatrix i.1 (Matrix.single i.2.2.2.1 i.2.2.2.2 1)

private theorem sum_guard {ι : Type} [Fintype ι] (p : Prop) [Decidable p] (f : ι → ℂ) :
    (∑ i, if p then f i else 0) = if p then ∑ i, f i else 0 := by
  by_cases h : p <;> simp [h]

omit [Fintype m] in
private theorem control_terms (s : ℕ) (H : m → CMatrix (a × b)) :
    controlHamiltonian s H = ∑ i : Wires a b s, Matrix.kronecker (leftTerm H i) (rightTerm i) := by
  ext ⟨⟨l,x⟩,u⟩ ⟨⟨k,y⟩,v⟩
  by_cases hl : l = k
  · subst k
    simp only [controlHamiltonian, Matrix.of_apply, ite_true, Matrix.sum_apply, Wires,
      Fintype.sum_prod_type, Matrix.kronecker, Matrix.kroneckerMap_apply, leftTerm, rightTerm,
      Matrix.diagonal_apply_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [siteMatrix_apply, Matrix.single_apply, Matrix.one_apply, Prod.mk.injEq,
      ite_and, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, sum_guard, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases h : x k = y k <;> simp [h]
  simp [controlHamiltonian, hl, leftTerm, Matrix.kronecker, Matrix.sum_apply]

/-- The number of labels never appears in the bound. -/
theorem control_unitary_expansion (s : ℕ) (H : m → CMatrix (a × b))
    {δ : ℝ} (hδ : 0 ≤ δ) (hn : ∀ l, ‖H l‖ ≤ δ) :
    ∃ (D : ℕ) (U : Fin D → CMatrix (m × (Fin s → a))) (V : Fin D → CMatrix (Fin s → b))
      (w : Fin D → ℂ),
      (∀ j, U j ∈ Matrix.unitaryGroup _ ℂ) ∧ (∀ j, V j ∈ Matrix.unitaryGroup _ ℂ) ∧
      controlHamiltonian s H = ∑ j, w j • Matrix.kronecker (U j) (V j) ∧
      (∑ j, ‖w j‖) ≤ 8 * (Fintype.card a : ℝ)^2 * (Fintype.card b : ℝ)^2 * s * δ := by
  obtain ⟨D,U,V,w,hu,hv,he,hw⟩ := productUnitaryExpansion (leftTerm (s := s) H) rightTerm
  refine ⟨D,U,V,w,hu,hv,(control_terms s H).trans he,hw.trans ?_⟩
  calc
    _ ≤ ∑ _ : Wires a b s, 4 * (2 * δ) * 1 := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul
        (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (site_single_le _ _ _)
        (norm_nonneg _) (by positivity)
      rw [leftTerm, matrix_l2_opNorm_kronecker, Matrix.l2_opNorm_diagonal]
      apply (mul_le_of_le_one_right (norm_nonneg _) (site_single_le _ _ _)).trans
      exact (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * δ)).mpr fun l ↦
        (entry_bound _ _ _).trans (by gcongr; exact hn l)
    _ = _ := by simp [Wires]; ring

end
end Decoupling.Achievability
