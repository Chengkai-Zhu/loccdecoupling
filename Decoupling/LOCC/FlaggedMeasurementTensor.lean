import Decoupling.LOCC.FlaggedMeasurement
import QIT.Information.Renyi.Renyi
import QIT.Util.TensorPower

/-!
# Tensor powers of finite POVMs

This module supplies the finite product and tensor-power constructions for
POVMs and proves their Born-rule product laws.  Applied to the two-party flag
measurement, it gives the complete joint probability of every flag-string
outcome on `n` copies of the physical qutrit state.
-/

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

universe u v w z

/-- The product of two finite POVMs, with Kronecker-product effects. -/
def povmProd {x : Type u} {a : Type v} {y : Type w} {b : Type z}
    [Fintype x] [Fintype a] [DecidableEq a]
    [Fintype y] [Fintype b] [DecidableEq b]
    (M : POVM x a) (N : POVM y b) : POVM (Prod x y) (Prod a b) where
  effects outcome := (M.effects outcome.1).kronecker (N.effects outcome.2)
  pos outcome := (M.pos outcome.1).kronecker (N.pos outcome.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    ext i j
    simp only [Matrix.sum_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hA := congrFun (congrFun M.sum_eq_one i.1) j.1
    have hB := congrFun (congrFun N.sum_eq_one i.2) j.2
    simp only [Matrix.sum_apply, Matrix.one_apply] at hA hB
    rw [hA, hB]
    by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;>
      simp [Matrix.one_apply, Prod.ext_iff, h₁, h₂]

@[simp] theorem povmProd_effects
    {x : Type u} {a : Type v} {y : Type w} {b : Type z}
    [Fintype x] [Fintype a] [DecidableEq a]
    [Fintype y] [Fintype b] [DecidableEq b]
    (M : POVM x a) (N : POVM y b) (outcome : Prod x y) :
    (povmProd M N).effects outcome =
      (M.effects outcome.1).kronecker (N.effects outcome.2) :=
  rfl

/-- The Born rule is multiplicative on product POVMs and product states. -/
theorem povmProd_prob_prod
    {x : Type u} {a : Type v} {y : Type w} {b : Type z}
    [Fintype x] [DecidableEq x] [Fintype a] [DecidableEq a]
    [Fintype y] [DecidableEq y] [Fintype b] [DecidableEq b]
    (M : POVM x a) (N : POVM y b) (ρ : State a) (τ : State b) (u : x) (v : y) :
    ((povmProd M N).prob (ρ.prod τ) (u, v) : ℝ) =
      (M.prob ρ u : ℝ) * (N.prob τ v : ℝ) := by
  rw [POVM.prob_eq_trace_re, POVM.prob_eq_trace_re, POVM.prob_eq_trace_re]
  change Complex.re (((ρ.matrix.kronecker τ.matrix) *
    (M.effects u).kronecker (N.effects v)).trace) = _
  have hmul :
      (ρ.matrix.kronecker τ.matrix) * (M.effects u).kronecker (N.effects v) =
        (ρ.matrix * M.effects u).kronecker (τ.matrix * N.effects v) :=
    (Matrix.mul_kronecker_mul ρ.matrix (M.effects u) τ.matrix (N.effects v)).symm
  have htrace :
      ((ρ.matrix * M.effects u).kronecker (τ.matrix * N.effects v)).trace =
        (ρ.matrix * M.effects u).trace * (τ.matrix * N.effects v).trace :=
    Matrix.trace_kronecker _ _
  rw [hmul, htrace, Complex.mul_re,
    trace_mul_posSemidef_im_eq_zero ρ.pos (M.pos u),
    trace_mul_posSemidef_im_eq_zero τ.pos (N.pos v)]
  ring

/-- The `n`-fold tensor power of a finite POVM on right-nested tensor labels. -/
def povmTensorPower {x : Type u} {a : Type v}
    [Fintype x] [Fintype a] [DecidableEq a]
    (M : POVM x a) : (n : ℕ) → POVM (TensorPower x n) (TensorPower a n)
  | 0 => {
      effects := fun _ => 1
      pos := fun _ => Matrix.PosSemidef.one
      sum_eq_one := by simp [tensorPower_card] }
  | n + 1 => povmProd M (povmTensorPower M n)

/-- Born probabilities on an IID tensor power are the product of the
single-copy probabilities at the coordinate outcomes. -/
theorem povmTensorPower_prob_tensorPower
    {x : Type u} {a : Type v}
    [Fintype x] [DecidableEq x] [Fintype a] [DecidableEq a]
    (M : POVM x a) (ρ : State a) (n : ℕ) (y : TensorPower x n) :
    ((povmTensorPower M n).prob (ρ.tensorPower n) y : ℝ) =
      ∏ i : Fin n, (M.prob ρ (tensorPowerEquiv n y i) : ℝ) := by
  induction n with
  | zero =>
      rw [POVM.prob_eq_trace_re]
      change Complex.re (((ρ.tensorPower 0).matrix *
        (1 : CMatrix (TensorPower a 0))).trace) = _
      rw [Matrix.mul_one, (ρ.tensorPower 0).trace_eq_one]
      simp
  | succ n ih =>
      rcases y with ⟨u, v⟩
      change ((povmProd M (povmTensorPower M n)).prob
        (ρ.prod (ρ.tensorPower n)) (u, v) : ℝ) = _
      rw [povmProd_prob_prod, ih]
      rw [Fin.prod_univ_succ]
      rfl

/-- The joint Alice/Bob flag measurement on `n` physical qutrit copies. -/
def flaggedStringPOVM (n : ℕ) : POVM (TensorPower (Fin 2 × Fin 2) n)
    (TensorPower (Fin 3 × Fin 3) n) :=
  povmTensorPower jointFlagPOVM n

/-- Complete outcome law of the local flag measurements on `ω_p^⊗n`.  A factor
is `p` for `(1,1)`, `1-p` for `(0,0)`, and zero for either mismatched sector. -/
theorem flaggedStringPOVM_prob (p : unitInterval) (n : ℕ)
    (y : TensorPower (Fin 2 × Fin 2) n) :
    ((flaggedStringPOVM n).prob ((flaggedQutritState p).tensorPower n) y : ℝ) =
      ∏ i : Fin n,
        (if tensorPowerEquiv n y i = (1, 1) then (p : ℝ)
         else if tensorPowerEquiv n y i = (0, 0) then 1 - (p : ℝ) else 0) := by
  rw [flaggedStringPOVM, povmTensorPower_prob_tensorPower]
  apply Finset.prod_congr rfl
  intro i _
  generalize h : tensorPowerEquiv n y i = z
  rcases z with ⟨u, v⟩
  fin_cases u <;> fin_cases v <;>
    simp [jointFlagPOVM_prob_bell_bell, jointFlagPOVM_prob_levelTwo_levelTwo,
      jointFlagPOVM_prob_bell_levelTwo, jointFlagPOVM_prob_levelTwo_bell]

end

end Decoupling.LOCC
