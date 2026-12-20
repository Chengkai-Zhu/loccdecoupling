import Decoupling.Achievability.FiniteControl

/-!
# Removing large rotations

The exponential moment of the sampled register controls the probability
discarded by replacing rotations outside the phase-distance cutoff by the
identity. The cutoff keeps equality, including both endpoints.
-/

open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder Matrix
open Decoupling.Representation QIT

namespace Decoupling.Achievability
noncomputable section

variable {r n s M : ℕ} {D : Mat r} {C : PolarControl r} {p : ℝ}

/-- Keep rotations within the cutoff and set all other blocks to the identity. -/
def cutControl (n h : ℕ) (x : Fin M → Matrix.unitaryGroup (Fin r) ℂ) (l : Fin M) :
    Matrix.unitaryGroup (Fin r) ℂ :=
  if phaseDistance (x l : Mat r) ≤ (h : ℝ) / n then x l else 1

theorem cutControl_distance (n h : ℕ) (x : Fin M → Matrix.unitaryGroup (Fin r) ℂ)
    (l : Fin M) : phaseDistance (cutControl n h x l : Mat r) ≤ (h : ℝ) / n := by
  unfold cutControl
  split
  · assumption
  · rw [Matrix.UnitaryGroup.one_val]
    apply (phaseDistance_le_frobenius _ 1 norm_one).trans
    rw [one_smul, sub_self, norm_zero]
    positivity

/-- Controlled output in the same index order as `omegaMat`, with a spectator reference. -/
def finiteOutput {R : Type} [Fintype R] [DecidableEq R]
    (x : Fin M → Matrix.unitaryGroup (Fin r) ℂ) (g : PureVector (Fin M))
    (ω : State (Word r s × R)) : CMatrix ((Fin M × Word r s) × R) :=
  let U := Matrix.kronecker (finiteGate s x) (1 : CMatrix R)
  let e := (Equiv.prodAssoc (Fin M) (Word r s) R).symm
  U * Matrix.reindex e e (Matrix.kronecker g.state.matrix ω.matrix) * Uᴴ

namespace FiniteControl

/-- Total squared amplitude of the replaced blocks. -/
def cutMass (F : FiniteControl r n s D C p) (h : ℕ) : ℝ :=
  ∑ l, if phaseDistance (F.x l : Mat r) ≤ (h : ℝ) / n then 0 else ‖F.g.amp l‖ ^ 2

theorem cutMass_nonneg (F : FiniteControl r n s D C p) (h : ℕ) : 0 ≤ F.cutMass h :=
  Finset.sum_nonneg fun _ _ ↦ ite_nonneg le_rfl (sq_nonneg _)

/-- Exponential Markov bound in Eq. `sm:eq:cut`, without any label-count factor. -/
theorem cutMass_le (F : FiniteControl r n s D C p) (hn : 1 ≤ n) (hp : 0 < p) (h : ℕ) :
    F.cutMass h ≤ (2 : ℝ) ^ (r * r - 1) * Real.exp (-(p * (h : ℝ)^2 / (16 * n))) := by
  have hn' : (0 : ℝ) < n := by positivity
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), cutMass, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) F.moment
  intro l _
  split
  · rw [zero_mul]
    positivity
  · rename_i hlarge
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    calc
      _ = (n : ℝ) * p * ((h : ℝ) / n) ^ 2 / 16 := by field_simp
      _ ≤ _ := by
        gcongr
        exact (not_le.mp hlarge).le

end FiniteControl
end
end Decoupling.Achievability
