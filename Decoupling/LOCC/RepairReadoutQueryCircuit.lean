import Decoupling.LOCC.RepairOracleSearch
import Decoupling.LOCC.RepairOracleReadout

/-!
# Suppressing known addresses and checking a candidate

The local phase for the recorded set cancels its oracle phase. The verifier
uses the never-marked null address as a reference arm, and spends exactly
one unmodified query.
-/

open QIT Matrix

namespace Decoupling.LOCC.RepairGrover
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Cancelling a known set costs no additional queries. -/
theorem Uses.cancel {q : ℕ} {F : Finset α → CMatrix (Option α)}
    (h : Uses q F) (R : Finset α) :
    Uses q (fun S ↦ F ((S \ R) ∪ (R \ S))) := by
  induction h with
  | localGate U hu => exact Uses.localGate U hu
  | query =>
    have he : (fun S ↦ oracle ((S \ R) ∪ (R \ S))) =
        (fun S ↦ oracle S * oracle R) := by
      funext S
      rw [oracle, oracle, oracle, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      cases i with
      | none => simp [sign]
      | some i => by_cases hs : i ∈ S <;> by_cases hr : i ∈ R <;> simp [sign, hs, hr]
    rw [he]
    exact Uses.query.product (Uses.localGate _ (oracle_unitary R))
  | product _ _ ih₁ ih₂ => exact ih₁.product ih₂

private def halfAmp : ℂ := Real.sqrt (1/2)

private theorem halfAmp_sq : halfAmp * halfAmp = 1/2 := by
  unfold halfAmp
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- A Hadamard on the null address and the candidate address. -/
def checkGate (i : α) : CMatrix (Option α)
  | none, none => halfAmp
  | none, some k => if k = i then halfAmp else 0
  | some j, none => if j = i then halfAmp else 0
  | some j, some k => if k = j then (if j = i then -halfAmp else 1) else 0

omit [Fintype α] in
private theorem checkGate_adjoint (i : α) : (checkGate i)ᴴ = checkGate i := by
  ext j k
  have hs : star halfAmp = halfAmp := by simp [halfAmp]
  cases j with
  | none => cases k <;> simp [checkGate, hs, apply_ite star]
  | some j =>
    cases k with
    | none => simp [checkGate, hs, apply_ite star]
    | some k =>
      by_cases h : j = k
      · subst j
        simp [checkGate, hs, apply_ite star]
      simp [checkGate, h, Ne.symm h]

private theorem checkGate_none (i : α) (v : Option α → ℂ) :
    (checkGate i *ᵥ v) none = halfAmp * v none + halfAmp * v (some i) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option, checkGate, ite_mul]

private theorem checkGate_some (i j : α) (v : Option α → ℂ) :
    (checkGate i *ᵥ v) (some j) =
      if j = i then halfAmp * v none - halfAmp * v (some i) else v (some j) := by
  by_cases he : j = i
  · subst j
    simp [Matrix.mulVec, dotProduct, Fintype.sum_option, checkGate, ite_mul, sub_eq_add_neg]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option, checkGate, ite_mul, he]

theorem checkGate_unitary (i : α) : checkGate i ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, checkGate_adjoint]
  have h (v : Option α → ℂ) : checkGate i *ᵥ checkGate i *ᵥ v = v := by
    funext j
    cases j with
    | none =>
      rw [checkGate_none, checkGate_none, checkGate_some, ite_eq_left rfl, mul_add, mul_sub,
        ← mul_assoc, ← mul_assoc, halfAmp_sq]
      ring
    | some j =>
      by_cases he : j = i
      · subst j
        rw [checkGate_some, ite_eq_left rfl, checkGate_none, checkGate_some, ite_eq_left rfl,
          mul_add, mul_sub, ← mul_assoc, ← mul_assoc, halfAmp_sq]
        ring
      rw [checkGate_some, ite_eq_right he, checkGate_some, ite_eq_right he]
  ext j k
  have hh := h (Pi.single k 1)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hh
  simpa [Pi.single_apply, Matrix.one_apply] using congrFun hh j

/-- One query suffices to test a single classical candidate. -/
def checkAddress (i : α) (S : Finset α) := checkGate i * oracle S * checkGate i

theorem checkAddress_uses (i : α) : Uses 1 (checkAddress i) := by
  have h := Uses.localGate _ (checkGate_unitary i)
  exact (h.product Uses.query).product h

theorem checkAddress_exact (i : α) (S : Finset α) :
    checkAddress i S *ᵥ Pi.single none 1 =
      Pi.single (if i ∈ S then some i else none) 1 := by
  rw [checkAddress, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, oracle]
  funext j
  cases j with
  | none =>
    rw [checkGate_none, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal,
      checkGate_none, checkGate_some]
    by_cases he : i ∈ S <;> simp [sign, he, halfAmp_sq]
    ring
  | some j =>
    rw [checkGate_some]
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal,
        checkGate_none, checkGate_some]
      by_cases he : i ∈ S <;> simp [sign, he, halfAmp_sq]
      ring
    rw [ite_eq_right hj, Matrix.mulVec_diagonal, checkGate_some, ite_eq_right hj]
    by_cases he : i ∈ S <;> simp [he, hj]

end
end Decoupling.LOCC.RepairGrover
