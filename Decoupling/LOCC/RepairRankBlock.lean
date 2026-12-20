import Decoupling.LOCC.RepairRankCut
import Decoupling.LOCC.ReliabilityPositiveRate
import Decoupling.Converse.ForcedInsertion

/-!
# Orthogonal mixtures after grouping copies

The good block is the range of the tensor power of the good projection.
The complement of that projection compresses the mixed state to the positive
remainder. Normalizing it gives the conditional state of a bad block.
-/

open QIT
open scoped Matrix ComplexOrder MatrixOrder
namespace Decoupling.LOCC.RepairRankCut
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {m : ℕ}

/-- Product labels for the paired operators. -/
def siteEquiv (a b : Type) (m : ℕ) :
    (TensorPower a m × TensorPower b m) ≃ (Fin m → a × b) :=
  ((tensorPowerEquiv m).prodCongr (tensorPowerEquiv m)).trans
    (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => a) (fun _ => b)).symm

omit [DecidableEq a] [DecidableEq b] in
theorem tensor_mul (A B : Fin m → CMatrix (a × b)) :
    tensor A * tensor B = tensor (fun i ↦ A i * B i) := by
  ext x y
  let e := siteEquiv a b m
  change (tensor A * tensor B) x y = ∏ i, (A i * B i) (e x i) (e y i)
  simp only [Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv e _ _ fun z ↦ ?_
  rw [Finset.prod_mul_distrib]
  rfl

theorem tensor_one (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (m : ℕ) :
    tensor (fun _ : Fin m ↦ (1 : CMatrix (a × b))) = 1 := by
  ext x y
  let e := siteEquiv a b m
  change (∏ i, (1 : CMatrix (a × b)) (e x i) (e y i)) =
    (1 : CMatrix (TensorPower a m × TensorPower b m)) x y
  by_cases h : x = y
  · subst y
    simp
  rw [Matrix.one_apply_ne h]
  have hn : ¬ ∀ i, e x i = e y i := fun hh ↦ h (e.injective (funext hh))
  obtain ⟨i,hi⟩ := not_forall.mp hn
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem tensor_hermitian (A : Fin m → CMatrix (a × b)) (h : ∀ i, (A i).IsHermitian) :
    (tensor A).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, tensor, star_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (h i).apply _ _

theorem tensor_state (ρ : State (a × b)) (m : ℕ) :
    tensor (fun _ : Fin m ↦ ρ.matrix) = (ρ.tensorPowerBipartite m).matrix := by
  ext x y
  exact (Decoupling.Converse.tensorPowerBipartite_matrix_apply ρ m x y).symm

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem tensor_const_smul (P : CMatrix (a × b)) (c : ℂ) (m : ℕ) :
    tensor (fun _ : Fin m ↦ c • P) = c ^ m • tensor (fun _ : Fin m ↦ P) := by
  ext x y
  simp [tensor, Finset.prod_mul_distrib]

/-- If the good compression is exactly the first summand, the residual is
a positive operator supported on the orthogonal complement. -/
private theorem exists_residual {X : Type} [Fintype X] [DecidableEq X]
    (ρ τ : State X) (Q : CMatrix X) (hQ : Q.IsHermitian)
    (hs : Q * τ.matrix = τ.matrix) (q : unitInterval) (hq : 0 < (q : ℝ))
    (he : Q * ρ.matrix = ((1 - (q : ℝ) : ℝ) : ℂ) • τ.matrix) :
    ∃ ξ : State X, Q * ξ.matrix = 0 ∧ ρ = convexMix q q.2.1 q.2.2 τ ξ := by
  let t : ℂ := ((1 - (q : ℝ) : ℝ) : ℂ)
  let R := ρ.matrix - t • τ.matrix
  have hr : Q * R = 0 := by
    rw [show R = ρ.matrix - t • τ.matrix from rfl, Matrix.mul_sub, Matrix.mul_smul, hs, he]
    exact sub_self _
  have hm : R.IsHermitian := by
    unfold R t
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      ρ.pos.isHermitian.eq, τ.pos.isHermitian.eq]
    simp
  have hr' : R * Q = 0 := by
    have h := congrArg Matrix.conjTranspose hr
    rwa [Matrix.conjTranspose_mul, hQ.eq, hm.eq, Matrix.conjTranspose_zero] at h
  have hR : R.PosSemidef := by
    have h := ρ.pos.mul_mul_conjTranspose_same (1-Q)
    have hsub : (1-Q) * ρ.matrix = R := by rw [Matrix.sub_mul, one_mul, he]
    rwa [hsub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ.eq,
      Matrix.mul_sub, mul_one, hr', sub_zero] at h
  have hq' : (0 : ℂ) < ((q : ℝ) : ℂ) := by exact_mod_cast hq
  let ξ : State X :=
    { matrix := ((q : ℝ) : ℂ)⁻¹ • R
      pos := hR.smul (inv_nonneg.mpr hq'.le)
      trace_eq_one := by
        unfold R t
        rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
          ρ.trace_eq_one, τ.trace_eq_one, smul_eq_mul, smul_eq_mul, mul_one,
          Complex.ofReal_sub, Complex.ofReal_one, sub_sub_cancel, inv_mul_cancel₀ hq'.ne'] }
  refine ⟨ξ, ?_, ?_⟩
  · change Q * (((q : ℝ) : ℂ)⁻¹ • R) = 0
    rw [Matrix.mul_smul, hr, smul_zero]
  apply State.ext
  change ρ.matrix = t • τ.matrix + ((q : ℝ) : ℂ) • (((q : ℝ) : ℂ)⁻¹ • R)
  rw [smul_smul, mul_inv_cancel₀ hq'.ne', one_smul]
  exact (add_sub_cancel _ _).symm

/-- The bad weight is exactly one minus the probability that all sites are good. -/
theorem exists_block_mix (σ χ : State (a × b)) (P : CMatrix (a × b)) (hP : P.IsHermitian)
    (hid : P * P = P) (hs : P * σ.matrix = σ.matrix) (hc : P * χ.matrix = 0)
    (p : unitInterval) (hp : 0 < (p : ℝ)) (B : ℕ) (hB : 1 ≤ B) :
    let Q := tensor (fun _ : Fin B ↦ P)
    Q.IsHermitian ∧ Q * Q = Q ∧
      Q * (σ.tensorPowerBipartite B).matrix = (σ.tensorPowerBipartite B).matrix ∧
      ∃ ξ : State (TensorPower a B × TensorPower b B), ∃ q : unitInterval,
        (q : ℝ) = 1 - (1 - (p : ℝ)) ^ B ∧ Q * ξ.matrix = 0 ∧
        (convexMix p p.2.1 p.2.2 σ χ).tensorPowerBipartite B =
          convexMix q q.2.1 q.2.2 (σ.tensorPowerBipartite B) ξ := by
  let Q := tensor (fun _ : Fin B ↦ P)
  have hQ : Q.IsHermitian := tensor_hermitian _ fun _ ↦ hP
  have hi : Q * Q = Q := by simp only [Q, tensor_mul, hid]
  have hf : Q * (σ.tensorPowerBipartite B).matrix = (σ.tensorPowerBipartite B).matrix := by
    rw [← tensor_state]
    simp only [Q, tensor_mul, hs]
  refine ⟨hQ,hi,hf,?_⟩
  have hn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have ht : (1 - (p : ℝ)) ^ B < 1 := pow_lt_one₀ hn (by linarith) (by omega)
  let q : unitInterval := ⟨1 - (1 - (p : ℝ)) ^ B, sub_nonneg.mpr ht.le,
    sub_le_self _ (pow_nonneg hn _)⟩
  let ρ := convexMix p p.2.1 p.2.2 σ χ
  have hρ : P * ρ.matrix = ((1 - (p : ℝ) : ℝ) : ℂ) • σ.matrix := by
    simp [ρ, convexMix, Matrix.mul_add, hs, hc]
  have he : Q * (ρ.tensorPowerBipartite B).matrix =
      ((1 - (q : ℝ) : ℝ) : ℂ) • (σ.tensorPowerBipartite B).matrix := by
    rw [← tensor_state, ← tensor_state]
    simp only [Q, tensor_mul, hρ, tensor_const_smul, q, sub_sub_cancel, Complex.ofReal_pow]
  obtain ⟨ξ,hξ,hx⟩ := exists_residual _ _ Q hQ hf q (sub_pos.mpr ht) he
  exact ⟨ξ,q,rfl,hξ,hx⟩

end
end Decoupling.LOCC.RepairRankCut
