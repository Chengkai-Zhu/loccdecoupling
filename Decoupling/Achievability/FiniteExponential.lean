import Decoupling.Achievability.ControlSites
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Exponentiating the controlled sum of local generators

The one-site placement is a continuous ring homomorphism. Different sites
commute, so the exponential of their sum is a tensor product. Reindexing
the direct sum then gives the exact block formula in laboratory order.
-/

open QIT Matrix Decoupling.LOCC
open scoped Matrix.Norms.Operator

namespace Decoupling.Achievability
noncomputable section

variable {a b m : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype m] [DecidableEq m] {s : ℕ}

private def siteHom (j : Fin s) : CMatrix a →+* CMatrix (Fin s → a) where
  toFun := siteMatrix j
  map_one' := by simpa only [siteMatrix, ite_self] using slotProd_one (α := a) s
  map_mul' M N := (siteMatrix_mul j M N).symm
  map_zero' := by ext x y; simp [siteMatrix_apply]
  map_add' M N := by ext x y; simp [siteMatrix_apply, add_mul]

theorem exp_siteMatrix (j : Fin s) (M : CMatrix a) :
    NormedSpace.exp (siteMatrix j M) = siteMatrix j (NormedSpace.exp M) := by
  have hc : Continuous (siteHom (a := a) j) := by
    apply continuous_matrix
    intro x y
    simp only [siteHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, siteMatrix_apply]
    exact (continuous_id.matrix_elem (x j) (y j)).mul continuous_const
  exact (NormedSpace.map_exp _ hc M).symm

private theorem commute_sites (i j : Fin s) (M : CMatrix a) :
    Commute (siteMatrix i M) (siteMatrix j M) := by
  change siteMatrix i M * siteMatrix j M = siteMatrix j M * siteMatrix i M
  simp only [siteMatrix, slotProd_mul]
  congr 1
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [hi, hj]

private theorem exp_summands (S : Finset (Fin s)) (M : CMatrix a) :
    NormedSpace.exp (∑ j ∈ S, siteMatrix j M) =
      slotProd (fun j ↦ if j ∈ S then NormedSpace.exp M else 1) := by
  induction S using Finset.induction_on with
  | empty => simp [slotProd_one]
  | @insert i S hi ih =>
    have h : Commute (siteMatrix i M) (∑ j ∈ S, siteMatrix j M) :=
      Commute.sum_right _ _ _ fun j _ ↦ commute_sites i j M
    rw [Finset.sum_insert hi, Matrix.exp_add_of_commute _ _ h, exp_siteMatrix, ih,
      siteMatrix, slotProd_mul]
    congr 1
    funext k
    by_cases hk : k = i
    · subst k
      simp [hi]
    simp [hk]

theorem exp_sum_siteMatrix (s : ℕ) (M : CMatrix a) :
    NormedSpace.exp (Complex.I • ∑ j : Fin s, siteMatrix j M) =
      slotProd (fun _ : Fin s ↦ NormedSpace.exp (Complex.I • M)) := by
  have he (j : Fin s) : Complex.I • siteMatrix j M = siteMatrix j (Complex.I • M) := by
    ext x y
    simp [siteMatrix_apply, mul_assoc]
  simp only [Finset.smul_sum, he, exp_summands, Finset.mem_univ, ite_true]

private def laboratory (a b m : Type) (s : ℕ) :
    ((Fin s → a × b) × m) ≃ ((m × (Fin s → a)) × (Fin s → b)) where
  toFun x := ((x.2, fun j ↦ (x.1 j).1), fun j ↦ (x.1 j).2)
  invFun x := (fun j ↦ (x.1.2 j, x.2 j), x.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each control block is exactly the tensor power of the one-pair exponential,
including the empty tensor power. -/
theorem exp_controlHamiltonian_apply (s : ℕ) (H : m → CMatrix (a × b)) (l k : m)
    (x y : Fin s → a) (u v : Fin s → b) :
    NormedSpace.exp (Complex.I • controlHamiltonian s H) ((l,x),u) ((k,y),v) =
      if l = k then ∏ j, NormedSpace.exp (Complex.I • H l) (x j, u j) (y j, v j) else 0 := by
  let B (i : m) := Complex.I • ∑ j : Fin s, siteMatrix j (H i)
  let e := laboratory a b m s
  let T := Matrix.reindexAlgEquiv ℂ ℂ e
  have hc : Continuous T := T.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have he : Complex.I • controlHamiltonian s H = T (Matrix.blockDiagonal B) := by
    ext ⟨⟨l, x⟩, u⟩ ⟨⟨k, y⟩, v⟩
    change _ = Matrix.blockDiagonal B ((fun j ↦ (x j, u j)), l) ((fun j ↦ (y j, v j)), k)
    simp only [controlHamiltonian, Matrix.smul_apply, Matrix.of_apply, Matrix.blockDiagonal_apply,
      B, Matrix.sum_apply, smul_ite, smul_zero]
  have hexp : NormedSpace.exp (Complex.I • controlHamiltonian s H) =
      T (Matrix.blockDiagonal (NormedSpace.exp B)) := by
    rw [he, ← Matrix.exp_blockDiagonal]
    exact (NormedSpace.map_exp T hc _).symm
  rw [hexp]
  change Matrix.blockDiagonal (NormedSpace.exp B) ((fun j ↦ (x j, u j)), l)
    ((fun j ↦ (y j, v j)), k) = _
  have hel : NormedSpace.exp B l =
      slotProd (fun _ : Fin s ↦ NormedSpace.exp (Complex.I • H l)) :=
    (Pi.coe_exp B l).trans (exp_sum_siteMatrix s (H l))
  rw [Matrix.blockDiagonal_apply', hel, slotProd_apply]

end
end Decoupling.Achievability
