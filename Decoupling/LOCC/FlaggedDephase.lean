import Decoupling.LOCC.FlaggedDephaseChannel

/-!
# Supported states after local flag dephasing

The balanced reference is supported on the span of the embedded Bell vector
and the product flag. On that span each local sector reduces to one ray.
-/

open QIT Matrix
open scoped ComplexOrder MatrixOrder

namespace Decoupling.LOCC

noncomputable section

namespace FlaggedDephase

private theorem pure_block {X : Type} [Fintype X] [DecidableEq X]
    (v : PureVector X) (ξ : State X) :
    ∃ t : ℝ, 0 ≤ t ∧ v.state.matrix * ξ.matrix * v.state.matrix = (t:ℂ) • v.state.matrix := by
  let z := star v.amp ⬝ᵥ (ξ.matrix *ᵥ v.amp)
  have hz : 0 ≤ z := ξ.pos.dotProduct_mulVec_nonneg v.amp
  have he : (z.re:ℂ) = z := Complex.ext rfl hz.2
  refine ⟨z.re, hz.1, ?_⟩
  rw [he, Matrix.mul_assoc, PureVector.state_matrix, rankOneMatrix, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  rfl

private theorem reference_fixes (p : unitInterval) :
    (flaggedQutritState p).matrix * (bell + flag) = (flaggedQutritState p).matrix := by
  have hbf : bell * flag = 0 := by
    have h1 : bell * sector false = bell := bell_sector false
    have h2 : sector false * flag = 0 := sector_flag false
    rw [← h1, Matrix.mul_assoc, h2, Matrix.mul_zero]
  have hfb : flag * bell = 0 := by
    have h := congrArg Matrix.conjTranspose hbf
    rwa [Matrix.conjTranspose_mul, bell_hermitian.eq, flag_hermitian.eq,
      Matrix.conjTranspose_zero] at h
  have hbb : bell * bell = bell := qutritBellVector.state_matrix_mul_self
  have hff : flag * flag = flag := (computationalBasisVector (2, 2)).state_matrix_mul_self
  let M := (p:ℂ) • bell + ((1 - (p:ℝ) : ℝ):ℂ) • flag
  change M * (bell + flag) = M
  simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, hbf, hfb, hbb, hff,
    smul_zero, add_zero, zero_add]

private theorem supported_fixes (ξ : State Pair)
    (hξ : Matrix.Supports ξ.matrix (flaggedQutritState flaggedHalfParameter).matrix) :
    (bell + flag) * ξ.matrix = ξ.matrix ∧ ξ.matrix * (bell + flag) = ξ.matrix := by
  let R := bell + flag
  let σ := flaggedQutritState flaggedHalfParameter
  have hσ : σ.matrix * (1-R) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, show σ.matrix * R = σ.matrix from reference_fixes _,
      sub_self]
  have hzero : ξ.matrix * (1-R) = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact hξ _ (by rw [Matrix.mulVec_mulVec, hσ, Matrix.zero_mulVec])
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hzero
  have hh : R.IsHermitian := bell_hermitian.add flag_hermitian
  have h := congrArg Matrix.conjTranspose hzero.symm
  rw [Matrix.conjTranspose_mul, hh.eq, ξ.pos.isHermitian.eq] at h
  exact ⟨h, hzero.symm⟩

theorem supported_matrix (ξ : State Pair)
    (hξ : Matrix.Supports ξ.matrix (flaggedQutritState flaggedHalfParameter).matrix) :
    ((flaggedDephase.prod (Channel.idChannel (Fin 3))).applyState ξ).matrix =
      bell * ξ.matrix * bell + flag * ξ.matrix * flag := by
  obtain ⟨hl, hr⟩ := supported_fixes ξ hξ
  rw [flaggedDephase_matrix]
  have hs (b : Bool) : sector b * ξ.matrix * sector b =
      (sector b * (bell + flag)) * ξ.matrix * ((bell + flag) * sector b) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ξ.matrix, hr, ← Matrix.mul_assoc (bell + flag), hl]
  rw [hs, hs]
  simp only [Matrix.mul_add, Matrix.add_mul, sector_bell, sector_flag, bell_sector, flag_sector,
    Bool.false_eq_true, ite_true, ite_false, add_zero, zero_add]

end FlaggedDephase

open FlaggedDephase

/-- Any state supported on the balanced reference is mapped to a member of the
flagged family by the same local channel, including the two pure endpoints. -/
theorem flaggedDephase_image (ξ : State (Fin 3 × Fin 3))
    (hξ : Matrix.Supports ξ.matrix (flaggedQutritState flaggedHalfParameter).matrix) :
    ∃ q : unitInterval, (flaggedDephase.prod (Channel.idChannel (Fin 3))).applyState ξ =
      flaggedQutritState q := by
  let τ := (flaggedDephase.prod (Channel.idChannel (Fin 3))).applyState ξ
  obtain ⟨u, hu, hbell⟩ := pure_block qutritBellVector ξ
  obtain ⟨v, hv, hflag⟩ := pure_block (computationalBasisVector (2, 2)) ξ
  change bell * ξ.matrix * bell = (u:ℂ) • bell at hbell
  change flag * ξ.matrix * flag = (v:ℂ) • flag at hflag
  have he : τ.matrix = (u:ℂ) • bell + (v:ℂ) • flag := by
    rw [← hbell, ← hflag]
    exact supported_matrix ξ hξ
  have htr := τ.trace_eq_one
  rw [he, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    show bell.trace = 1 from qutritBellVector.state.trace_eq_one,
    show flag.trace = 1 from (computationalBasisVector (2, 2)).state.trace_eq_one,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at htr
  have huv : u + v = 1 := by exact_mod_cast htr
  refine ⟨⟨u, hu, by linarith⟩, State.ext ?_⟩
  change τ.matrix = (u:ℂ) • bell + ((1-u : ℝ):ℂ) • flag
  rw [he, show 1-u = v by linarith]

end
end Decoupling.LOCC
