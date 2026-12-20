import Decoupling.LOCC.SlotModel

/-! # Local site operators and their controlled sum in laboratory order -/

open QIT Matrix Decoupling.LOCC
namespace Decoupling.Achievability
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {s : ℕ}

/-- Place one operator at a specified site. -/
def siteMatrix (j : Fin s) (M : CMatrix a) : CMatrix (Fin s → a) :=
  slotProd fun k ↦ if k = j then M else 1

theorem siteMatrix_mul (j : Fin s) (M N : CMatrix a) :
    siteMatrix j M * siteMatrix j N = siteMatrix j (M * N) := by
  unfold siteMatrix
  rw [slotProd_mul]
  congr 1
  funext k
  by_cases h : k = j <;> simp [h]

theorem siteMatrix_adjoint (j : Fin s) (M : CMatrix a) :
    (siteMatrix j M)ᴴ = siteMatrix j Mᴴ := by
  unfold siteMatrix
  rw [slotProd_conjTranspose]
  congr 1
  funext k
  by_cases h : k = j <;> simp [h]

theorem siteMatrix_apply (j : Fin s) (M : CMatrix a) (u v : Fin s → a) :
    siteMatrix j M u v = M (u j) (v j) *
      ∏ k ∈ Finset.univ.erase j, (1 : CMatrix a) (u k) (v k) := by
  rw [siteMatrix, slotProd_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl]
  congr 1
  exact Finset.prod_congr rfl fun k hk ↦ by rw [ite_eq_right (Finset.mem_erase.mp hk).1]

variable {m : Type} [DecidableEq m]

/-- The sum of the site generators at each label, in laboratory order. -/
def controlHamiltonian (s : ℕ) (H : m → CMatrix (a × b)) :
    CMatrix ((m × (Fin s → a)) × (Fin s → b)) :=
  Matrix.of fun p q ↦ if p.1.1 = q.1.1 then
    ∑ j : Fin s, siteMatrix j (H p.1.1) (fun k ↦ (p.1.2 k,p.2 k))
      (fun k ↦ (q.1.2 k,q.2 k)) else 0

theorem controlHamiltonian_hermitian (s : ℕ) (H : m → CMatrix (a × b))
    (hh : ∀ l, (H l).IsHermitian) : (controlHamiltonian s H).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro p q
  simp only [controlHamiltonian, Matrix.of_apply]
  by_cases h : q.1.1 = p.1.1
  · rw [ite_eq_left h, ite_eq_left h.symm, h, star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have he := (siteMatrix_adjoint j (H p.1.1)).trans (congrArg (siteMatrix j) (hh _).eq)
    exact congrFun (congrFun he _) _
  simp [h, Ne.symm h]

end
end Decoupling.Achievability
