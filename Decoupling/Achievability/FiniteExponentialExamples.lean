import Decoupling.Achievability.FiniteExponential

open QIT Matrix Decoupling.Achievability
open scoped Matrix.Norms.L2Operator

variable {a b m : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype m] [DecidableEq m]

-- The site formula is also valid in the operator-norm scope used by simulation.
example (H : m → CMatrix (a × b)) (l : m) (x y : Fin 1 → a) (u v : Fin 1 → b) :
    NormedSpace.exp (Complex.I • controlHamiltonian 1 H) ((l,x),u) ((l,y),v) =
      NormedSpace.exp (Complex.I • H l) (x 0, u 0) (y 0, v 0) := by
  rw [exp_controlHamiltonian_apply]
  simp

-- No site is needed for the zero-length tensor product.
example (H : m → CMatrix (a × b)) :
    NormedSpace.exp (Complex.I • controlHamiltonian 0 H) = 1 := by
  ext ⟨⟨l,x⟩,u⟩ ⟨⟨k,y⟩,v⟩
  rw [exp_controlHamiltonian_apply]
  simp [Matrix.one_apply, Subsingleton.elim x y, Subsingleton.elim u v]

-- Distinct control blocks never mix.
example (s : ℕ) (H : m → CMatrix (a × b)) (l k : m) (hlk : l ≠ k)
    (x y : Fin s → a) (u v : Fin s → b) :
    NormedSpace.exp (Complex.I • controlHamiltonian s H) ((l,x),u) ((k,y),v) = 0 := by
  rw [exp_controlHamiltonian_apply, ite_eq_right hlk]

#print axioms exp_siteMatrix
#print axioms exp_sum_siteMatrix
#print axioms exp_controlHamiltonian_apply
