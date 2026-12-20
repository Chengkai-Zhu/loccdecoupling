import QIT.Channels.Diamond
import QIT.Measurements.Instrument
import QIT.States.TraceNorm.BlockMatrix
import QIT.States.PosSqrt

/-!
# Trace norms of block-diagonal operators

An operator on a classical register times a quantum system that is block
diagonal with respect to the register has trace norm equal to the sum of the
trace norms of its blocks.  Reading the register in its own basis (the pinching
channel) therefore gives the inequality "the sum of the block errors is at most
the joint error", with equality when both states are block diagonal.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

open QIT
open Matrix

namespace Decoupling.LOCC

noncomputable section

/-- The block diagonal operator with blocks `Z x` on a classical register. -/
def blockDiagonal {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (Z : ι → CMatrix α) : CMatrix (ι × α) :=
  ∑ x, (Matrix.single x x (1 : ℂ)).kronecker (Z x)

theorem blockDiagonal_apply {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (Z : ι → CMatrix α) (x y : ι) (i i' : α) :
    blockDiagonal Z (x, i) (y, i') = if x = y then Z x i i' else 0 := by
  classical
  simp only [blockDiagonal, Matrix.sum_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.single_apply]
  by_cases h : x = y
  · subst h
    rw [ite_eq_left (t := Z x i i') rfl, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · simp
    · intro z _ hz
      simp [hz]
  · rw [ite_eq_right (t := Z x i i') h]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hx : x = z <;> by_cases hy : y = z
    · exact absurd (hx.trans hy.symm) h
    · rw [ite_eq_right (t := (1 : ℂ)) (fun hc => hy hc.2.symm), zero_mul]
    · rw [ite_eq_right (t := (1 : ℂ)) (fun hc => hx hc.1.symm), zero_mul]
    · rw [ite_eq_right (t := (1 : ℂ)) (fun hc => hx hc.1.symm), zero_mul]

theorem blockDiagonal_sub {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (Z W : ι → CMatrix α) : blockDiagonal Z - blockDiagonal W = blockDiagonal (Z - W) := by
  ext ⟨x, i⟩ ⟨y, i'⟩
  by_cases h : x = y <;> simp [blockDiagonal_apply, h]

section BlockNorm

/-- Block-diagonal operators multiply blockwise. -/
theorem blockDiagonal_mul {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (A B : ι → CMatrix α) :
    blockDiagonal A * blockDiagonal B = blockDiagonal fun x => A x * B x := by
  simp only [blockDiagonal, Matrix.kronecker]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · rw [← Matrix.mul_kronecker_mul, Matrix.single_mul_single_same, mul_one]
  · intro y _ h
    rw [← Matrix.mul_kronecker_mul, Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm h),
      Matrix.zero_kronecker]

/-- Block-diagonal operators are adjointed blockwise. -/
theorem blockDiagonal_conjTranspose {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (A : ι → CMatrix α) :
    Matrix.conjTranspose (blockDiagonal A) = blockDiagonal (fun x => (A x)ᴴ) := by
  simp only [blockDiagonal, Matrix.kronecker]
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single, star_one]

/-- The positive square root of a block-diagonal positive operator is the
block diagonal of the block roots. -/
theorem blockDiagonal_psdSqrt {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (S : ι → CMatrix α) (hS : ∀ x, (S x).PosSemidef) :
    psdSqrt (blockDiagonal S) = blockDiagonal (fun x => psdSqrt (S x)) := by
  have hsq : blockDiagonal (fun x => psdSqrt (S x)) * blockDiagonal (fun x => psdSqrt (S x)) =
      blockDiagonal S := by
    rw [blockDiagonal_mul]
    apply Finset.sum_congr rfl
    intro x _
    show (Matrix.single x x (1 : ℂ)).kronecker (psdSqrt (S x) * psdSqrt (S x)) =
      (Matrix.single x x (1 : ℂ)).kronecker (S x)
    rw [psdSqrt_mul_self_of_posSemidef (hS x)]
  have hpos : (blockDiagonal (fun x => psdSqrt (S x))).PosSemidef :=
    Matrix.posSemidef_sum _ fun x _ =>
      Matrix.PosSemidef.kronecker (posSemidef_single x) (psdSqrt_pos (S x))
  exact CFC.sqrt_unique hsq hpos.nonneg

/-- The trace of a block-diagonal operator is the sum of the block traces. -/
theorem blockDiagonal_trace {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (Z : ι → CMatrix α) :
    (blockDiagonal Z).trace = ∑ x, (Z x).trace := by
  have hsingle : ∀ x : ι, (Matrix.single x x (1 : ℂ)).trace = 1 := fun x => by simp
  simp only [blockDiagonal, Matrix.kronecker, Matrix.trace_sum, Matrix.trace_kronecker,
    hsingle, one_mul]

/-- The trace norm of an operator that is block diagonal with respect to a
classical register is the sum of the trace norms of the blocks. -/
theorem traceNorm_blockDiagonal {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (Z : ι → CMatrix α) :
    traceNorm (blockDiagonal Z) = ∑ x, traceNorm (Z x) := by
  classical
  show (psdSqrt ((blockDiagonal Z)ᴴ * blockDiagonal Z)).trace.re = _
  have hpsd : ∀ x : ι, ((Z x)ᴴ * Z x).PosSemidef :=
    fun x => Matrix.posSemidef_conjTranspose_mul_self (Z x)
  rw [blockDiagonal_conjTranspose, blockDiagonal_mul, blockDiagonal_psdSqrt _ hpsd,
    blockDiagonal_trace, Complex.re_sum]
  exact Finset.sum_congr rfl fun x _ => rfl

/-- The trace norm of a block-diagonal operator, in Kronecker form. -/
theorem traceNorm_sum_single_kronecker {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (Z : ι → CMatrix α) :
    traceNorm (∑ x, (Matrix.single x x (1 : ℂ)).kronecker (Z x)) = ∑ x, traceNorm (Z x) :=
  traceNorm_blockDiagonal Z

end BlockNorm

section Pinching

/-- Reading a classical register in its own coordinate basis. -/
def pinchChannel {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] :
    Channel (Prod ι α) (Prod ι α) :=
  (Channel.measure (POVM.coordinate ι)).prod (Channel.idChannel α)

/-- The pinching map keeps exactly the diagonal register entries. -/
theorem measure_coordinate_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (Y : CMatrix ι) (r r' : ι) :
    (Channel.measure (POVM.coordinate ι)).map Y r r' = if r = r' then Y r r else 0 := by
  rw [Channel.measure_map]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
    POVM.coordinate_effects]
  by_cases h : r = r'
  · subst h
    rw [ite_eq_left (t := Y r r) rfl, Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
    · rw [Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul]
      simp
    · intro y _ hy
      simp [hy]
  · rw [ite_eq_right (t := Y r r) h]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases h1 : y = r <;> by_cases h2 : y = r'
    · exact absurd (h1 ▸ h2) h
    · rw [ite_eq_right (t := (1 : ℂ)) (fun hc => h2 hc.2), mul_zero]
    · rw [ite_eq_right (t := (1 : ℂ)) (fun hc => h1 hc.1), mul_zero]
    · rw [ite_eq_right (t := (1 : ℂ)) (fun hc => h1 hc.1), mul_zero]

/-- Matrix entries of a pinched state. -/
theorem pinchChannel_applyState_matrix {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (τ : State (Prod ι α)) (r r' : ι) (i i' : α) :
    ((pinchChannel (ι := ι) (α := α)).applyState τ).matrix (r, i) (r', i') =
      if r = r' then τ.matrix (r, i) (r, i') else 0 := by
  have h1 : ((pinchChannel (ι := ι) (α := α)).applyState τ).matrix (r, i) (r', i') =
      (Channel.measure (POVM.coordinate ι)).map (fun c c' => τ.matrix (c, i) (c', i')) r r' := by
    simp only [Channel.applyState, pinchChannel, Channel.prod]
    exact MatrixMap.kron_idChannel_apply_slice _ _ _ _
  rw [h1]
  exact measure_coordinate_apply (ι := ι) (fun c c' => τ.matrix (c, i) (c', i')) r r'

/-- The diagonal block of a state on a classical register. -/
def stateBlock {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (τ : State (Prod ι α)) (x : ι) : CMatrix α :=
  fun i i' => τ.matrix (x, i) (x, i')

/-- A pinched state is block diagonal, with blocks given by the diagonal
register entries. -/
theorem pinchChannel_applyState_matrix_eq {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (τ : State (Prod ι α)) :
    ((pinchChannel (ι := ι) (α := α)).applyState τ).matrix = blockDiagonal (stateBlock τ) := by
  ext ⟨r, i⟩ ⟨r', i'⟩
  rw [pinchChannel_applyState_matrix, blockDiagonal_apply]
  simp [stateBlock]

end Pinching

section BlockStates

/-- A classical register `x` carrying the conditional state `ν x`, chosen with
weight `w x`. -/
def blockState {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (w : ι → ℝ) (ν : ι → State α) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) :
    State (Prod ι α) where
  matrix := blockDiagonal fun x => ((w x : ℝ) : ℂ) • (ν x).matrix
  pos := Matrix.posSemidef_sum _ fun x _ =>
    Matrix.PosSemidef.kronecker (posSemidef_single x)
      ((ν x).pos.smul (by exact_mod_cast hw x))
  trace_eq_one := by
    have htrace : ∀ x : ι, ((ν x).matrix).trace = 1 := fun x => (ν x).trace_eq_one
    show (blockDiagonal fun x => ((w x : ℝ) : ℂ) • (ν x).matrix).trace = 1
    rw [blockDiagonal_trace]
    simp only [Matrix.trace_smul, htrace, smul_eq_mul, mul_one]
    have hcast : ((∑ x, w x : ℝ) : ℂ) = ∑ x, ((w x : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
    rw [← hcast, hsum]
    norm_num

/-- The matrix of a block-diagonal state. -/
theorem blockState_matrix_def {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (w : ι → ℝ) (ν : ι → State α) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) :
    (blockState w ν hw hsum).matrix = blockDiagonal fun x => ((w x : ℝ) : ℂ) • (ν x).matrix := rfl

/-- Matrix entries of a block-diagonal state. -/
theorem blockState_matrix {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (w : ι → ℝ) (ν : ι → State α) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (x y : ι) (i i' : α) :
    (blockState w ν hw hsum).matrix (x, i) (y, i') =
      if x = y then ((w x : ℝ) : ℂ) * (ν x).matrix i i' else 0 := by
  show (blockDiagonal fun z => ((w z : ℝ) : ℂ) • (ν z).matrix) (x, i) (y, i') = _
  rw [blockDiagonal_apply]
  by_cases h : x = y <;> simp [h]

/-- Reading the classical register leaves a block-diagonal state unchanged. -/
theorem pinchChannel_blockState {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (w : ι → ℝ) (ν : ι → State α) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) :
    (pinchChannel (ι := ι) (α := α)).applyState (blockState w ν hw hsum) =
      blockState w ν hw hsum := by
  apply State.ext
  rw [pinchChannel_applyState_matrix_eq, blockState_matrix_def]
  ext ⟨x, i⟩ ⟨y, i'⟩
  by_cases h : x = y <;> simp [h, stateBlock, blockDiagonal_apply, blockState_matrix_def]

end BlockStates

section ErrorBounds

/-- Reading a classical register can only hide trace-norm error: the sum of the
block errors is at most the joint error. -/
theorem sum_block_traceNorm_le {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (τ σ : State (Prod ι α)) :
    (∑ x : ι, traceNorm (stateBlock τ x - stateBlock σ x)) ≤
      traceNorm (τ.matrix - σ.matrix) := by
  have hle := Channel.normalizedTraceDistance_applyState_le
    (pinchChannel (ι := ι) (α := α)) τ σ
  simp only [State.normalizedTraceDistance, QIT.normalizedTraceDistance, QIT.traceNormDistance,
    pinchChannel_applyState_matrix_eq, blockDiagonal_sub] at hle
  rw [traceNorm_blockDiagonal] at hle
  simp only [Pi.sub_apply] at hle
  linarith

/-- Exact joint error between two block-diagonal states: the sum of the block
errors. -/
theorem traceNorm_blockState_sub {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (w w' : ι → ℝ) (ν ν' : ι → State α) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (hw' : ∀ x, 0 ≤ w' x) (hsum' : ∑ x, w' x = 1) :
    traceNorm ((blockState w ν hw hsum).matrix - (blockState w' ν' hw' hsum').matrix) =
      ∑ x, traceNorm (((w x : ℝ) : ℂ) • (ν x).matrix - ((w' x : ℝ) : ℂ) • (ν' x).matrix) := by
  rw [blockState_matrix_def, blockState_matrix_def, blockDiagonal_sub]
  exact traceNorm_blockDiagonal _

/-- With one common weight law, the joint error is the average of the
conditional errors. -/
theorem traceNorm_blockState_sub_same_weight {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α]
    (w : ι → ℝ) (ν ν' : ι → State α) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) :
    traceNorm ((blockState w ν hw hsum).matrix - (blockState w ν' hw hsum).matrix) =
      ∑ x, w x * traceNorm ((ν x).matrix - (ν' x).matrix) := by
  rw [traceNorm_blockState_sub w w ν ν' hw hsum hw hsum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← traceNorm_real_smul_eq (hw x), ← smul_sub]

end ErrorBounds

end

end Decoupling.LOCC
