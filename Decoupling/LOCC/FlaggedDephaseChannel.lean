import Decoupling.LOCC.FlaggedRelativeEntropy
import QIT.Measurements.Projective
import QIT.Channels.Diamond

/-!
# Reading Alice's binary flag

The two outcomes distinguish level 2 from the subspace spanned by
levels 0 and 1. Forgetting the outcome preserves every flagged state.
-/

open QIT Matrix
open scoped ComplexOrder MatrixOrder

namespace Decoupling.LOCC

noncomputable section

namespace FlaggedDephase

abbrev Pair := Fin 3 × Fin 3

private def effect (b : Bool) (i : Fin 3) : ℂ :=
  if decide (i = 2) = b then 1 else 0

private def measurement : ProjectiveMeasurement Bool (Fin 3) where
  effects b := Matrix.diagonal (effect b)
  isHermitian b := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, effect]
    split_ifs <;> simp_all
  idempotent b := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [effect]
  orthogonal b c h := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.zero_apply, effect]
    split_ifs <;> simp_all
  sum_eq_one := by
    ext i j
    simp only [Matrix.sum_apply, Fintype.sum_bool, Matrix.diagonal_apply, Matrix.one_apply, effect]
    cases decide (i = 2) <;> simp

/-- Lifting the two projectors to the bipartite register. -/
def sector (b : Bool) : CMatrix Pair := Matrix.diagonal fun x => effect b x.1

abbrev bell : CMatrix Pair := qutritBellVector.state.matrix
abbrev flag : CMatrix Pair := (computationalBasisVector (2, 2)).state.matrix

theorem sector_bell (b : Bool) : sector b * bell = if b then 0 else bell := by
  ext x y
  by_cases h : x = (0, 0) ∨ x = (1, 1)
  · rcases h with rfl | rfl <;> cases b <;>
      simp [sector, Matrix.diagonal_mul, effect]
  cases b <;> simp [sector, Matrix.diagonal_mul, effect, bell, PureVector.state_matrix_apply,
    qutritBellVector, h]

theorem sector_flag (b : Bool) : sector b * flag = if b then flag else 0 := by
  ext x y
  by_cases h : x = (2, 2)
  · subst x
    cases b <;> simp [sector, Matrix.diagonal_mul, effect]
  cases b <;> simp [sector, Matrix.diagonal_mul, effect, flag, PureVector.state_matrix_apply,
    computationalBasisVector, Pi.single_apply, h]

theorem sector_hermitian (b : Bool) : (sector b).IsHermitian := by
  ext i j
  simp only [sector, Matrix.conjTranspose_apply, Matrix.diagonal_apply, effect]
  split_ifs <;> simp_all

theorem bell_hermitian : bell.IsHermitian := qutritBellVector.state.pos.isHermitian
theorem flag_hermitian : flag.IsHermitian :=
  (computationalBasisVector (2, 2)).state.pos.isHermitian

theorem bell_sector (b : Bool) : bell * sector b = if b then 0 else bell := by
  have h := congrArg Matrix.conjTranspose (sector_bell b)
  cases b <;> simpa only [Bool.false_eq_true, ite_false, ite_true, Matrix.conjTranspose_mul,
    bell_hermitian.eq, (sector_hermitian _).eq, Matrix.conjTranspose_zero] using h

theorem flag_sector (b : Bool) : flag * sector b = if b then flag else 0 := by
  have h := congrArg Matrix.conjTranspose (sector_flag b)
  cases b <;> simpa only [Bool.false_eq_true, ite_false, ite_true, Matrix.conjTranspose_mul,
    flag_hermitian.eq, (sector_hermitian _).eq, Matrix.conjTranspose_zero] using h

end FlaggedDephase

open FlaggedDephase

/-- Alice measures only the two flag sectors and forgets the result. -/
def flaggedDephase : Channel (Fin 3) (Fin 3) :=
  FlaggedDephase.measurement.pinchingChannel

theorem flaggedDephase_matrix (ξ : State Pair) :
    ((flaggedDephase.prod (Channel.idChannel (Fin 3))).applyState ξ).matrix =
      sector false * ξ.matrix * sector false + sector true * ξ.matrix * sector true := by
  ext x y
  change MatrixMap.kron flaggedDephase.map (Channel.idChannel (Fin 3)).map ξ.matrix x y = _
  rw [MatrixMap.kron_idChannel_apply_slice, flaggedDephase]
  let Z : CMatrix (Fin 3) := Matrix.of fun i j => ξ.matrix (i, x.2) (j, y.2)
  change FlaggedDephase.measurement.pinchingChannel.map Z x.1 y.1 = _
  rw [ProjectiveMeasurement.pinchingChannel_map, Fintype.sum_bool, add_comm]
  simp only [FlaggedDephase.measurement, sector, Matrix.add_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  rfl

theorem flaggedDephase_fixed (p : unitInterval) :
    (flaggedDephase.prod (Channel.idChannel (Fin 3))).applyState (flaggedQutritState p) =
      flaggedQutritState p := by
  apply State.ext
  rw [flaggedDephase_matrix]
  let M := (p:ℂ) • bell + ((1 - (p:ℝ) : ℝ):ℂ) • flag
  change sector false * M * sector false + sector true * M * sector true = M
  simp only [M, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, sector_bell,
    sector_flag, bell_sector, flag_sector, Bool.false_eq_true, ite_true, ite_false,
    smul_zero, zero_add, add_zero]

end
end Decoupling.LOCC
