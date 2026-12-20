import Decoupling.LOCC.ExactReplacementBlock
import QIT.States.TraceNorm.Spectral

/-! # A fixed product component in all tensor powers

A product vector in the range of the state gives a weight independent of the
number of copies. It suffices to bound one rank-one matrix by its trace.
-/

open QIT
open scoped ComplexOrder MatrixOrder Kronecker

namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A product support vector yields a normalized Schmidt-number-one component. -/
theorem exists_weighted_schmidtNumber_one (ρ : State (a × b))
    (hprod : HasProductVectorInSupport ρ) :
    ∃ (σ : State (a × b)) (w : ℝ), 0 < w ∧ schmidtNumber σ = 1 ∧
      (w : ℂ) • σ.matrix ≤ ρ.matrix := by
  obtain ⟨u, v, x, hu, hv, hx⟩ := hprod
  let p : a × b → ℂ := fun i ↦ u i.1 * v i.2
  have hp : p ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    exact Function.ne_iff.mpr ⟨(i, j), mul_ne_zero hi hj⟩
  let y := ρ.sqrtMatrix.mulVec x
  have hy : ρ.sqrtMatrix.mulVec y = p := by
    unfold y
    rw [Matrix.mulVec_mulVec, ρ.sqrtMatrix_mul_self]
    exact hx
  have hyn : y ≠ 0 := by
    intro he
    apply hp
    rw [← hy, he, Matrix.mulVec_zero]
  let t := (rankOneMatrix p).trace.re
  let s := (rankOneMatrix y).trace.re
  have ht : 0 < t := rankOneMatrix_trace_re_pos_of_ne_zero hp
  have hs : 0 < s := rankOneMatrix_trace_re_pos_of_ne_zero hyn
  have hle : rankOneMatrix p ≤ (s : ℂ) • ρ.matrix := by
    have h := (Matrix.le_iff.mp (State.posSemidef_le_trace_re_smul_one
      (rankOneMatrix_pos y))).mul_mul_conjTranspose_same ρ.sqrtMatrix
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      ← rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose, hy,
      ρ.sqrtMatrix_isHermitian.eq, ρ.sqrtMatrix_mul_self] at h
    exact Matrix.le_iff.mpr h
  let σ := (PureVector.normalize p ht).state
  have hσ : σ.matrix = ((t⁻¹ : ℝ) : ℂ) • rankOneMatrix p :=
    PureVector.normalize_state_matrix p ht
  refine ⟨σ, t / s, div_pos ht hs, le_antisymm ?_ (one_le_schmidtNumber σ), ?_⟩
  · rw [schmidtNumber_le_iff, hσ, ← real_smul_cMatrix]
    exact SchmidtClass.smul_rankOne 1 _ _ (inv_nonneg.mpr ht.le)
      (schmidtRank_product_le_one u v)
  · have h := (Matrix.le_iff.mp hle).smul (show (0 : ℂ) ≤ ((s⁻¹ : ℝ) : ℂ) by
      exact_mod_cast (inv_nonneg.mpr hs.le))
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne',
      Complex.ofReal_one, one_smul] at h
    rw [hσ, smul_smul, ← Complex.ofReal_mul, show t / s * t⁻¹ = s⁻¹ by
      field_simp]
    exact Matrix.le_iff.mpr h

private lemma weighted_prod_le {ρ σ : State a} {τ ξ : State b} {u v : ℝ}
    (hu : 0 ≤ u) (h : (u : ℂ) • σ.matrix ≤ ρ.matrix)
    (k : (v : ℂ) • ξ.matrix ≤ τ.matrix) :
    ((u * v : ℝ) : ℂ) • (σ.prod ξ).matrix ≤ (ρ.prod τ).matrix := by
  have h1 := (Matrix.le_iff.mp h).kronecker τ.pos
  have h2 := (σ.pos.smul (show (0 : ℂ) ≤ ↑u by exact_mod_cast hu)).kronecker
    (Matrix.le_iff.mp k)
  rw [Matrix.le_iff]
  convert h1.add h2 using 1
  ext i j
  simp only [State.prod, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- Domination tensorizes at the original single-copy weight raised to the block length. -/
theorem weighted_tensorPowerBipartite_le {ρ σ : State (a × b)} {w : ℝ} (hw : 0 ≤ w)
    (h : (w : ℂ) • σ.matrix ≤ ρ.matrix) (n : ℕ) :
    ((w ^ n : ℝ) : ℂ) • (σ.tensorPowerBipartite n).matrix ≤
      (ρ.tensorPowerBipartite n).matrix := by
  have ht : ((w ^ n : ℝ) : ℂ) • (σ.tensorPower n).matrix ≤ (ρ.tensorPower n).matrix := by
    induction n with
    | zero => simp [State.tensorPower_zero]
    | succ n ih =>
      rw [pow_succ', State.tensorPower_succ, State.tensorPower_succ]
      exact weighted_prod_le hw h ih
  exact Matrix.le_iff.mpr ((Matrix.le_iff.mp ht).submatrix (tensorPowerProdEquiv a b n).symm)

/-- Multiplicative upper bound in the recursive bipartite layout. -/
theorem schmidtNumber_tensorPowerBipartite_le_pow (σ : State (a × b)) (n : ℕ) :
    schmidtNumber (σ.tensorPowerBipartite n) ≤ schmidtNumber σ ^ n := by
  induction n with
  | zero => simp [schmidtNumber_tensorPowerBipartite_zero]
  | succ n ih =>
    rw [pow_succ']
    exact (schmidtNumber_bipartiteProd_le σ (σ.tensorPowerBipartite n)).trans
      (Nat.mul_le_mul_left _ ih)

end
end Decoupling.LOCC
