import Decoupling.Achievability.ConcentrationModuloPhase
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Principal generators after removal of a scalar phase

The bound is in operator norm and has no dependence on the number of
control labels. Only the retained rotations need a logarithm.
-/

open scoped Matrix.Norms.L2Operator Real Matrix
open Complex

namespace Decoupling.Achievability
noncomputable section

private theorem arg_bound {z : ℂ} (hz : ‖z‖ = 1) :
    |arg z| ≤ π / 2 * ‖z - 1‖ := by
  have he : Complex.exp (I * arg z) = z := by
    simpa [hz, mul_comm I] using Complex.norm_mul_exp_arg_mul_I z
  have ht := Complex.norm_exp_I_mul_ofReal_sub_one (arg z)
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
  have hs := Real.mul_abs_le_abs_sin (x := arg z / 2) (by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_arg_le_pi z) (by norm_num))
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  rw [ht]
  field_simp at hs
  linarith

private theorem unitary_log_bound {A : Type} [CStarAlgebra A] (u : unitary A) :
    ‖Unitary.argSelfAdjoint u‖ ≤ π / 2 * ‖(u : A) - 1‖ := by
  refine norm_cfc_le (by positivity) fun z hz ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (arg_bound (spectrum.norm_eq_one_of_unitary u.2 hz)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have he := norm_apply_le_norm_cfc (fun w : ℂ ↦ w - 1) (u : A) hz
  rwa [cfc_sub .., cfc_id' .., cfc_const_one ..] at he

variable {r : ℕ}
local instance : CStarAlgebra (Mat r) := {}

/-- Choose a minimizing phase and a Hermitian principal generator. -/
theorem exists_small_generator (X : Matrix.unitaryGroup (Fin r) ℂ)
    (hX : phaseDistance (X : Mat r) < 2) :
    ∃ (z : ℂ) (B : Mat r), ‖z‖ = 1 ∧ B.IsHermitian ∧
      ‖B‖ ≤ π / 2 * phaseDistance (X : Mat r) ∧
      (X : Mat r) = z • NormedSpace.exp (I • B) := by
  obtain ⟨z,hz,hd⟩ := phaseDistance_attained (X : Mat r)
  have hz' : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  let U : unitary (Mat r) := ⟨star z • (X : Mat r), by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [star_smul, star_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (star z),
      hz', one_smul, Matrix.mem_unitaryGroup_iff.mp X.property]⟩
  have hd' : ‖(U : Mat r) - 1‖ = phaseDistance (X : Mat r) := by
    have hs : z • ((U : Mat r) - 1) = (X : Mat r) - z • (1 : Mat r) := by
      rw [smul_sub, show z • (U : Mat r) = (X : Mat r) by
        change z • (star z • (X : Mat r)) = _
        rw [smul_smul, hz', one_smul]]
    rw [hd, ← hs]
    change _ = ‖z • ((U : Mat r) - 1)‖
    rw [norm_smul, hz, one_mul]
  refine ⟨z, (Unitary.argSelfAdjoint U).val, hz, (Unitary.argSelfAdjoint U).property,
    hd' ▸ unitary_log_bound U, ?_⟩
  have he := congrArg Subtype.val (expUnitary_argSelfAdjoint (u := U) (hd'.trans_lt hX))
  rw [selfAdjoint.expUnitary_coe] at he
  rw [he]
  change _ = z • star z • (X : Mat r)
  rw [smul_smul, hz', one_smul]

end
end Decoupling.Achievability
