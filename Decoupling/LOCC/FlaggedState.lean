import Decoupling.LOCC.Operational
import QIT.States.Geometry.FidelityConcavity

/-!
# The physical locally flagged qutrit state

This module constructs the state used by the paper's exact finite-block flagged
model,
`ω_p = p |Φ⟩⟨Φ| + (1-p) |22⟩⟨22|`.
The Bell vector is embedded in levels zero and one of two qutrits, while the
second component is the computational-basis state on levels two and two.
-/

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

universe u

/-- A normalized computational-basis pure vector. -/
def computationalBasisVector {a : Type u} [Fintype a] [DecidableEq a] (i : a) :
    PureVector a where
  amp := Pi.single i 1
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    simp [dotProduct, Pi.single_apply]

private lemma qutritBellCoefficient_mul_star :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  have hsqrt : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hsqrt_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqrt
  rw [star_inv₀]
  simp
  field_simp [hsqrt_ne]
  rw [← Complex.ofReal_pow]
  exact congrArg Complex.ofReal (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm

private lemma qutritBellCoefficient_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  simpa using qutritBellCoefficient_mul_star

/-- The two-qubit Bell vector embedded in levels zero and one of two qutrits. -/
def qutritBellVector : PureVector (Prod (Fin 3) (Fin 3)) where
  amp x := if x = (0, 0) ∨ x = (1, 1) then
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num [qutritBellCoefficient_mul_self]

/-- The paper's locally flagged qutrit state `ω_p`. -/
def flaggedQutritState (p : unitInterval) : State (Prod (Fin 3) (Fin 3)) :=
  State.convexCombination (p : ℝ) qutritBellVector.state
    (computationalBasisVector (2, 2)).state p.2.1 p.2.2

@[simp] theorem flaggedQutritState_matrix_00_00 (p : unitInterval) :
    (flaggedQutritState p).matrix (0, 0) (0, 0) = (((p : ℝ) / 2 : ℝ) : ℂ) := by
  simp [flaggedQutritState, State.convexCombination, qutritBellVector,
    computationalBasisVector, rankOneMatrix_apply, qutritBellCoefficient_mul_self]
  ring

@[simp] theorem flaggedQutritState_matrix_00_11 (p : unitInterval) :
    (flaggedQutritState p).matrix (0, 0) (1, 1) = (((p : ℝ) / 2 : ℝ) : ℂ) := by
  simp [flaggedQutritState, State.convexCombination, qutritBellVector,
    computationalBasisVector, rankOneMatrix_apply, qutritBellCoefficient_mul_self]
  ring

@[simp] theorem flaggedQutritState_matrix_22_22 (p : unitInterval) :
    (flaggedQutritState p).matrix (2, 2) (2, 2) = ((1 - (p : ℝ) : ℝ) : ℂ) := by
  simp [flaggedQutritState, State.convexCombination, qutritBellVector,
    computationalBasisVector, rankOneMatrix_apply]

@[simp] theorem flaggedQutritState_matrix_diagonal (p : unitInterval) (i j : Fin 3) :
    (flaggedQutritState p).matrix (i, j) (i, j) =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then (((p : ℝ) / 2 : ℝ) : ℂ)
      else if i = 2 ∧ j = 2 then ((1 - (p : ℝ) : ℝ) : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [flaggedQutritState, State.convexCombination, qutritBellVector,
      computationalBasisVector, rankOneMatrix_apply, qutritBellCoefficient_mul_self] <;>
    ring

@[simp] theorem flaggedQutritState_zero :
    flaggedQutritState 0 = (computationalBasisVector (2, 2)).state := by
  apply State.ext
  simp [flaggedQutritState, State.convexCombination]

@[simp] theorem flaggedQutritState_one :
    flaggedQutritState 1 = qutritBellVector.state := by
  apply State.ext
  simp [flaggedQutritState, State.convexCombination]

end

end Decoupling.LOCC
