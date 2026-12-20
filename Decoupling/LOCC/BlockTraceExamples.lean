import Decoupling.LOCC.BlockTrace

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

open QIT

namespace Decoupling.LOCC

section Examples

/-- The trace norm of an operator that is block diagonal with respect to a
classical register is the sum of the trace norms of the blocks. -/
example {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (Z : ι → CMatrix α) :
    traceNorm (∑ x, (Matrix.single x x (1 : ℂ)).kronecker (Z x)) = ∑ x, traceNorm (Z x) :=
  traceNorm_sum_single_kronecker Z

/-- Regression: the zero operator gives zero, so the block formula is not
vacuous on its left-hand side. -/
example : traceNorm (blockDiagonal (fun _ : Fin 3 => (0 : CMatrix (Fin 2)))) = 0 := by
  rw [traceNorm_blockDiagonal]
  simp

/-- Regression: the block form is the Kronecker-sum form. -/
example (Z : Fin 3 → CMatrix (Fin 2)) :
    (∑ x : Fin 3, (Matrix.single x x (1 : ℂ)).kronecker (Z x)) = blockDiagonal Z := rfl

/-- Reading the register in its own coordinate basis only keeps the diagonal. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (Y : CMatrix ι) (r r' : ι) :
    (Channel.measure (POVM.coordinate ι)).map Y r r' = if r = r' then Y r r else 0 :=
  measure_coordinate_apply Y r r'

/-- A classical register with conditional states is a state. -/
example {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (w : ι → ℝ) (ν : ι → State α) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) :
    State (ι × α) :=
  blockState w ν hw hsum

/-- Matrix entries of a block-diagonal state. -/
example {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (w : ι → ℝ) (ν : ι → State α) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (x y : ι) (i i' : α) :
    (blockState w ν hw hsum).matrix (x, i) (y, i') =
      if x = y then ((w x : ℝ) : ℂ) * (ν x).matrix i i' else 0 :=
  blockState_matrix w ν hw hsum x y i i'

/-- Reading the classical register leaves a block-diagonal state unchanged. -/
example {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (w : ι → ℝ) (ν : ι → State α) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) :
    (pinchChannel (ι := ι) (α := α)).applyState (blockState w ν hw hsum) =
      blockState w ν hw hsum :=
  pinchChannel_blockState w ν hw hsum

/-- The diagonal block of a state on a classical register. -/
example {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (τ : State (ι × α)) (x : ι) (i i' : α) :
    stateBlock τ x i i' = τ.matrix (x, i) (x, i') := rfl

/-- A pinched state is block diagonal. -/
example {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (τ : State (ι × α)) :
    ((pinchChannel (ι := ι) (α := α)).applyState τ).matrix = blockDiagonal (stateBlock τ) :=
  pinchChannel_applyState_matrix_eq τ

/-- Lower bound: reading a classical register can only hide error. -/
example {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (τ σ : State (ι × α)) :
    (∑ x : ι, traceNorm (stateBlock τ x - stateBlock σ x)) ≤
      traceNorm (τ.matrix - σ.matrix) :=
  sum_block_traceNorm_le τ σ

/-- Exact formula for the joint error between two block-diagonal states. -/
example {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (w w' : ι → ℝ) (ν ν' : ι → State α) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (hw' : ∀ x, 0 ≤ w' x) (hsum' : ∑ x, w' x = 1) :
    traceNorm ((blockState w ν hw hsum).matrix - (blockState w' ν' hw' hsum').matrix) =
      ∑ x, traceNorm (((w x : ℝ) : ℂ) • (ν x).matrix - ((w' x : ℝ) : ℂ) • (ν' x).matrix) :=
  traceNorm_blockState_sub w w' ν ν' hw hsum hw' hsum'

/-- Regression: a one-outcome register is transparent for the trace norm. -/
example (ν ν' : State (Fin 2)) :
    traceNorm ((blockState (fun _ : PUnit => 1) (fun _ => ν) (fun _ => by norm_num)
        (by simp)).matrix -
      (blockState (fun _ : PUnit => 1) (fun _ => ν') (fun _ => by norm_num)
        (by simp)).matrix) =
      traceNorm (ν.matrix - ν'.matrix) := by
  rw [traceNorm_blockState_sub]
  simp

/-- The same joint error with one common weight law: the average of the
conditional errors. -/
example {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (w : ι → ℝ) (ν ν' : ι → State α) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) :
    traceNorm ((blockState w ν hw hsum).matrix - (blockState w ν' hw hsum).matrix) =
      ∑ x, w x * traceNorm ((ν x).matrix - (ν' x).matrix) :=
  traceNorm_blockState_sub_same_weight w ν ν' hw hsum

end Examples

end Decoupling.LOCC
