import Decoupling.LOCC.Teleportation
import QIT.Entanglement.Separable
import QIT.Util.TensorPower

/-!
# Diagonal separability and the Bell-projector Loewner bound

For a nonempty finite register of dimension `D`, this module constructs the
normalized diagonal state `δ_D = D⁻¹ ∑ i, |ii⟩⟨ii|` as a uniform ensemble of
product states and proves native QIT separability. A covariance decomposition
proves the genuine matrix Loewner inequality `Φ_D ≤ D • δ_D`. The final theorem
specializes this to the physical `bellResource b`, where `D = 2^b`.

This is only the unconditional diagonal-state component of issue #21. The
sequential local test, Piani conditioning, composite effect, preservation of
separability under adaptive LOCC and the additional-copies inequality remain
open; issue #21 is not closed by this module.
-/

open scoped BigOperators ComplexOrder MatrixOrder NNReal

open QIT
open Decoupling.LOCC

namespace Decoupling.Converse

noncomputable section

universe u

/-- The rank-one kernel is convex. The difference is the PSD covariance sum. -/
private theorem rankOneMatrix_convex_sum_le_diagonal
    {ι : Type u} {x : Type u} [Fintype ι] [Fintype x]
    (p : ι → ℝ) (v : ι → x → ℂ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) :
    rankOneMatrix (∑ j, (p j : ℂ) • v j) ≤
      ∑ j, (p j : ℂ) • rankOneMatrix (v j) := by
  classical
  let μ : x → ℂ := ∑ j, (p j : ℂ) • v j
  have hμ (z : x) : ∑ j, (p j : ℂ) * v j z = μ z := by
    simp [μ]
  have hpc : ∑ j, (p j : ℂ) = 1 := by exact_mod_cast hs
  have hvariance : (∑ j, (p j : ℂ) • rankOneMatrix (v j - μ)) =
      (∑ j, (p j : ℂ) • rankOneMatrix (v j)) - rankOneMatrix μ := by
    ext z w
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
      rankOneMatrix_apply, Pi.sub_apply, smul_eq_mul]
    calc
      _ = (∑ j, (p j : ℂ) * (v j z * star (v j w))) -
          (∑ j, (p j : ℂ) * v j z) * star (μ w) -
          μ z * star (∑ j, (p j : ℂ) * v j w) +
          (∑ j, (p j : ℂ)) * (μ z * star (μ w)) := by
        simp only [Finset.sum_mul, Finset.mul_sum, star_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp only [map_sub, star_mul, Complex.star_def, Complex.conj_ofReal]
        ring
      _ = _ := by rw [hμ z, hμ w, hpc]; ring
  rw [Matrix.le_iff, ← hvariance]
  exact Matrix.posSemidef_sum Finset.univ fun j _ =>
    (rankOneMatrix_pos (v j - μ)).smul (by exact_mod_cast hp j)

private def uniformWeight (a : Type u) [Fintype a] [Nonempty a] (_i : a) : ℝ≥0 :=
  (Fintype.card a : ℝ≥0)⁻¹

private theorem sum_uniformWeight (a : Type u) [Fintype a] [Nonempty a] :
    (∑ i : a, uniformWeight a i) = 1 := by
  have hcard_ne_zero : (Fintype.card a : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := a)).ne'
  apply NNReal.eq
  simp [uniformWeight, Finset.sum_const, nsmul_eq_mul]

private def basisVector {a : Type u} [Fintype a] [DecidableEq a] (i : a) :
    PureVector a where
  amp := Pi.single i 1
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    simp [dotProduct, Pi.single_apply]

private def diagonalEnsemble (a : Type u) [Fintype a] [DecidableEq a] [Nonempty a] :
    Ensemble a (Prod a a) where
  probs := uniformWeight a
  weights_sum := sum_uniformWeight a
  states i := (basisVector i).state.prod (basisVector i).state

/-- The normalized diagonal state `|a|⁻¹ ∑ᵢ |ii⟩⟨ii|`, as a uniform convex
mixture of product basis states. -/
def diagonalState (a : Type u) [Fintype a] [DecidableEq a] [Nonempty a] :
    State (Prod a a) :=
  (diagonalEnsemble a).averageState

/-- The normalized diagonal state is natively separable in Lean-QIT. -/
theorem diagonalState_isSeparable (a : Type u) [Fintype a] [DecidableEq a] [Nonempty a] :
    QIT.IsSeparable.{u, u, u} (diagonalState a) := by
  unfold diagonalState
  refine isSeparable_averageState (diagonalEnsemble a) ?_
  intro i
  exact QIT.IsSeparable.product (basisVector i).state (basisVector i).state

private theorem diagonalState_matrix_apply (a : Type u) [Fintype a] [DecidableEq a]
    [Nonempty a] (x y : Prod a a) :
    (diagonalState a).matrix x y =
      if x = y ∧ x.1 = x.2 then ((Fintype.card a : ℝ)⁻¹ : ℂ) else 0 := by
  classical
  simp [diagonalState, diagonalEnsemble, Ensemble.averageState_matrix,
    NNReal.smul_def, State.prod, Matrix.kronecker, Matrix.kroneckerMap_apply,
    basisVector, PureVector.state_matrix, rankOneMatrix_apply, Pi.single_apply,
    Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Prod.ext_iff]
  split_ifs <;> simp_all [uniformWeight]
  all_goals aesop

private def covarianceAmplitude (a : Type u) [Fintype a] [DecidableEq a] (i : a) :
    Prod a a → ℂ :=
  fun x => if x = (i, i) then (Real.sqrt (Fintype.card a : ℝ) : ℂ) else 0

private theorem covariance_mean (a : Type u) [Fintype a] [DecidableEq a] [Nonempty a] :
    (∑ i : a, (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) • covarianceAmplitude a i) =
      (PureVector.maximallyEntangled (Equiv.refl a)).amp := by
  classical
  have hcard_nonneg : 0 ≤ (Fintype.card a : ℝ) := Nat.cast_nonneg _
  have hcard_pos : 0 < (Fintype.card a : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hsqrt_ne : Real.sqrt (Fintype.card a : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hcard_pos)
  have hscalar : (Fintype.card a : ℝ)⁻¹ * Real.sqrt (Fintype.card a : ℝ) =
      (Real.sqrt (Fintype.card a : ℝ))⁻¹ := by
    field_simp [hsqrt_ne]
    nlinarith [Real.mul_self_sqrt hcard_nonneg]
  have hscalarC : (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) *
      (Real.sqrt (Fintype.card a : ℝ) : ℂ) =
      ((Real.sqrt (Fintype.card a : ℝ) : ℂ))⁻¹ := by
    exact_mod_cast hscalar
  funext x
  by_cases hx : x.1 = x.2
  · simp [covarianceAmplitude, PureVector.maximallyEntangled_amp, hx,
      Prod.ext_iff]
    simpa using hscalarC
  · simp only [PureVector.maximallyEntangled_amp, Equiv.refl_apply, hx, ite_false]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, covarianceAmplitude]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hxi : x = (i, i)
    · subst x
      exact (hx rfl).elim
    · simp [hxi]

private theorem covariance_sum (a : Type u) [Fintype a] [DecidableEq a] [Nonempty a] :
    (∑ i : a, (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) •
        rankOneMatrix (covarianceAmplitude a i)) =
      (Fintype.card a : ℝ) • (diagonalState a).matrix := by
  classical
  have hcard_nonneg : 0 ≤ (Fintype.card a : ℝ) := Nat.cast_nonneg _
  have hcard_ne : (Fintype.card a : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := a)).ne'
  have hterm : (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt (Fintype.card a : ℝ) : ℂ) *
        star (Real.sqrt (Fintype.card a : ℝ) : ℂ)) = 1 := by
    simp only [Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast (show (Fintype.card a : ℝ)⁻¹ *
      (Real.sqrt (Fintype.card a : ℝ) * Real.sqrt (Fintype.card a : ℝ)) = 1 by
        rw [Real.mul_self_sqrt hcard_nonneg]
        exact inv_mul_cancel₀ hcard_ne)
  have hcardC_ne : (Fintype.card a : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
  rw [diagonalState_matrix_apply]
  by_cases hxy : x = y ∧ x.1 = x.2
  · rw [ite_eq_left hxy]
    rcases hxy with ⟨rfl, hx⟩
    rcases x with ⟨x1, x2⟩
    simp only at hx
    subst x2
    rw [Finset.sum_eq_single x1]
    · simpa [covarianceAmplitude, rankOneMatrix_apply] using hterm
    · intro i _ hi
      have hx1i : x1 ≠ i := Ne.symm hi
      simp [covarianceAmplitude, rankOneMatrix_apply, Prod.ext_iff, hx1i]
    · simp
  · rw [ite_eq_right hxy]
    simp only [mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hxi : x = (i, i)
    · by_cases hyi : y = (i, i)
      · exfalso
        apply hxy
        constructor
        · rw [hxi, hyi]
        · rw [hxi]
      · simp [covarianceAmplitude, rankOneMatrix_apply, hxi, hyi]
    · simp [covarianceAmplitude, rankOneMatrix_apply, hxi]

/-- The canonical maximally entangled state is bounded by its local dimension
times the normalized diagonal state in the matrix Loewner order. -/
theorem maximallyEntangled_le_card_smul_diagonalState
    (a : Type u) [Fintype a] [DecidableEq a] [Nonempty a] :
    (State.maximallyEntangled (Equiv.refl a)).matrix ≤
      (Fintype.card a : ℝ) • (diagonalState a).matrix := by
  have hcard_nonneg : 0 ≤ (Fintype.card a : ℝ) := Nat.cast_nonneg _
  have hp (i : a) : 0 ≤ (Fintype.card a : ℝ)⁻¹ := inv_nonneg.mpr hcard_nonneg
  have hcard_ne : (Fintype.card a : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := a)).ne'
  have hs : ∑ _i : a, (Fintype.card a : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hcard_ne]
  change rankOneMatrix (PureVector.maximallyEntangled (Equiv.refl a)).amp ≤ _
  rw [← covariance_mean, ← covariance_sum]
  exact rankOneMatrix_convex_sum_le_diagonal
    (fun _i : a => (Fintype.card a : ℝ)⁻¹) (covarianceAmplitude a) hp hs

/-- The normalized diagonal state on the two physical Bell-half registers. -/
def bellDiagonalState (budget : ℕ) :
    State (Prod (BellHalf budget) (BellHalf budget)) :=
  diagonalState (BellHalf budget)

/-- The physical Bell-register diagonal state is natively separable, including
at zero budget, where the register is the one-element unit system. -/
theorem bellDiagonalState_isSeparable (budget : ℕ) :
    QIT.IsSeparable.{0, 0, 0} (bellDiagonalState budget) := by
  exact diagonalState_isSeparable (BellHalf budget)

private theorem bellHalf_card (budget : ℕ) :
    Fintype.card (BellHalf budget) = 2 ^ budget := by
  simpa [BellHalf] using (tensorPower_card (a := Fin 2) budget)

/-- Exact issue-#21 diagonal bound for the repository's `bellResource`, with
scalar `2^budget`. At zero budget both scalar and register dimension are one. -/
theorem bellResource_le_two_pow_smul_bellDiagonalState (budget : ℕ) :
    (bellResource budget).matrix ≤
      (2 ^ budget : ℝ) • (bellDiagonalState budget).matrix := by
  have hcard : (Fintype.card (BellHalf budget) : ℝ) = (2 ^ budget : ℝ) := by
    exact_mod_cast bellHalf_card budget
  rw [bellResource_eq_teleportationEntanglementResource,
    teleportationEntanglementResource_state_eq_maximallyEntangled, ← hcard]
  exact maximallyEntangled_le_card_smul_diagonalState (BellHalf budget)

end

end Decoupling.Converse
