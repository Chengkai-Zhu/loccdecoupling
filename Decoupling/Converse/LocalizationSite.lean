/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Converse.SubSeparable
import Decoupling.LOCC.AppendMatrix
import QIT.Util.Matrix.MarginalOrder

/-!
# Single-site comparison for localization

After tracing out the reference systems, projection on one purified pair
costs at most the square of the pair dimension against the channel that
resets that pair to the maximally mixed state.
-/

open scoped MatrixOrder ComplexOrder Matrix
open QIT Matrix

namespace Decoupling.Converse.LocalizationSite

noncomputable section

variable {a b c d r s : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]

/-- Pinching in the first register followed by domination of each block
by the sum of the diagonal blocks. -/
theorem marginal_bound (W : CMatrix (a × b)) (hW : 0 ≤ W) :
    W ≤ (Fintype.card a : ℝ) • Matrix.kronecker (1 : CMatrix a) (partialTraceA W) := by
  let D (i : a) : CMatrix (a × b) := Matrix.diagonal (fun x => if x.1 = i then 1 else 0)
  have hd : ∑ i, D i = 1 := by
    ext x y
    by_cases h : x = y <;> simp [D, Matrix.sum_apply, one_apply, h]
  have hstar (i : a) : (D i)ᴴ = D i := by
    ext x y
    by_cases h : x = y <;> simp [D, Matrix.conjTranspose_apply, h, Ne.symm]
  have hp := Matrix.nonneg_iff_posSemidef.mp hW
  have hpair (i j : a) :
      D i * W * D j + D j * W * D i ≤ D i * W * D i + D j * W * D j := by
    have H := hp.mul_mul_conjTranspose_same (D i - D j)
    rw [Matrix.conjTranspose_sub, hstar, hstar] at H
    rw [Matrix.le_iff]
    convert H using 1
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
    abel
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpair i j))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hd,
    Matrix.mul_one, Matrix.one_mul, Finset.sum_const, Finset.card_univ,
    Matrix.mul_smul, ← Finset.smul_sum] at hsum
  have hpinch : W ≤ (Fintype.card a : ℝ) • ∑ i, D i * W * D i := by
    apply (smul_le_smul_iff_of_pos_left (by norm_num : (0:ℝ) < 2)).mp
    rw [two_smul, two_smul, Nat.cast_smul_eq_nsmul]
    exact hsum
  refine hpinch.trans (smul_le_smul_of_nonneg_left ?_ (by positivity))
  let B (i : a) := W.submatrix (Prod.mk i) (Prod.mk i)
  have hb (i : a) : D i * W * D i ≤ Matrix.kronecker (1 : CMatrix a) (B i) := by
    let E : CMatrix a := Matrix.diagonal (fun j => if j = i then 0 else 1)
    have hE : E.PosSemidef := Matrix.PosSemidef.diagonal (by
      intro j
      change (0:ℂ) ≤ if j = i then 0 else 1
      split <;> simp)
    rw [Matrix.le_iff]
    have heq : Matrix.kronecker (1 : CMatrix a) (B i) - D i * W * D i =
        Matrix.kronecker E (B i) := by
      ext ⟨j,k⟩ ⟨l,m⟩
      by_cases h : j = l
      · subst l
        by_cases h' : j = i <;>
          simp [D, B, E, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.kronecker,
            Matrix.kroneckerMap_apply, h']
      · by_cases h' : j = i
        · subst j
          simp [D, E, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.kronecker,
            Matrix.kroneckerMap_apply, h, Ne.symm h]
        · simp [D, E, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.kronecker,
            Matrix.kroneckerMap_apply, h, h']
    rw [heq]
    exact hE.kronecker (hp.submatrix (Prod.mk i))
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)).trans_eq ?_
  ext x y
  simp [B, Matrix.sum_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, partialTraceA,
    Finset.mul_sum]

/-- Discard the first pair on the interleaved cut and prepare maximally mixed
registers in its place. -/
def «replace» (a b c d : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Nonempty a] [Nonempty b] :
    Channel ((a × c) × (b × d)) ((a × c) × (b × d)) :=
  let e := pairProdEquiv a b c d
  (Channel.reindex e).comp (((Channel.replacer (a := a × b) (State.maximallyMixed (a × b))).prod
    (Channel.idChannel (c × d))).comp (Channel.reindex e.symm))

section Reset
variable [Nonempty a] [Nonempty b]

theorem replace_map (W : CMatrix ((a × c) × (b × d))) :
    («replace» a b c d).map W =
    WireFam.matReindex (pairProdEquiv a b c d) (Matrix.kronecker
      (State.maximallyMixed (a × b)).matrix
      (partialTraceA (WireFam.matReindex (pairProdEquiv a c b d) W))) := by
  let e := pairProdEquiv a b c d
  ext x y
  change (Channel.reindex e).map
    (MatrixMap.kron (Channel.replacer (a := a × b) (State.maximallyMixed (a × b))).map
      (Channel.idChannel (c × d)).map ((Channel.reindex e.symm).map W)) x y = _
  rw [LOCC.reindex_map_apply, MatrixMap.kron_idChannel_apply_slice]
  erw [Channel.replacer_map]
  simp [Matrix.smul_apply, Matrix.trace, partialTraceA, LOCC.reindex_map_apply,
    WireFam.matReindex, Matrix.kronecker, Matrix.kroneckerMap_apply, e, pairProdEquiv, mul_comm]
  exact Or.inl rfl

/-- Resetting the selected pair preserves separability across the original cut. -/
theorem replace_separable {σ : State ((a × c) × (b × d))} (h : IsSeparable σ) :
    IsSeparable ((«replace» a b c d).applyState σ) := by
  let ρ := («replace» a b c d).applyState σ
  have hs : SubSeparable ρ.matrix := by
    change SubSeparable ((«replace» a b c d).map σ.matrix)
    rw [replace_map]
    apply subSeparable_kron_pair _ (subSeparable_discardFirstPair (subSeparable_of_isSeparable h))
    apply subSeparable_of_isSeparable
    rw [maximallyMixed_prod]
    exact IsSeparable.product _ _
  obtain ⟨q, τ, hτ, heq⟩ := hs
  have hq : q = 1 := by
    have htr := congrArg Matrix.trace heq
    rw [ρ.trace_eq_one, Matrix.trace_smul, τ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simp [Complex.real_smul] at hre
    exact_mod_cast hre.symm
  have hρ : ρ = τ := State.ext (by simp [heq, hq])
  change IsSeparable ρ
  rw [hρ]
  exact hτ

end Reset

/-- Regroup the selected purification and pair before the idle systems. -/
def siteEquiv (r s a b c d : Type) :
    ((r × (a × b)) × (s × (c × d))) ≃ ((r × s) × ((a × c) × (b × d))) where
  toFun x := ((x.1.1, x.2.1), pairProdEquiv a b c d (x.1.2, x.2.2))
  invFun x := ((x.1.1, (x.2.1.1, x.2.2.1)), (x.1.2, (x.2.1.2, x.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- A test on the selected purification and pair, acting trivially elsewhere. -/
def siteProjection (s c d : Type) [DecidableEq s] [DecidableEq c] [DecidableEq d]
    (P : CMatrix (r × (a × b))) : CMatrix ((r × s) × ((a × c) × (b × d))) :=
  let e := siteEquiv r s a b c d
  (Matrix.kronecker P (1 : CMatrix (s × (c × d)))).submatrix e.symm e.symm

omit [DecidableEq a] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  [DecidableEq r] [DecidableEq s] in
private theorem discard_site (Z : CMatrix ((r × s) × ((a × c) × (b × d)))) :
    partialTraceA ((partialTraceA Z).submatrix (pairProdEquiv a b c d) (pairProdEquiv a b c d)) =
      partialTraceA (partialTraceA
        (Z.submatrix (siteEquiv r s a b c d) (siteEquiv r s a b c d))) := by
  ext x y
  simp only [partialTraceA, Matrix.submatrix_apply]
  rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  rfl

private theorem discard_site_le (P : CMatrix (r × (a × b))) (hP : Pᴴ * P ≤ 1)
    (Z : CMatrix ((r × s) × ((a × c) × (b × d)))) (hZ : 0 ≤ Z) :
    let p := siteProjection s c d P
    let e := pairProdEquiv a b c d
    partialTraceA ((partialTraceA (p * Z * pᴴ)).submatrix e e) ≤
      partialTraceA ((partialTraceA Z).submatrix e e) := by
  let f := siteEquiv r s a b c d
  have heq : (siteProjection s c d P).submatrix f f =
      Matrix.kronecker P (1 : CMatrix (s × (c × d))) := by
    ext i j
    simp [siteProjection, f]
  dsimp only
  rw [discard_site, discard_site, ← Matrix.submatrix_mul_equiv _ _ _ f _,
    ← Matrix.submatrix_mul_equiv _ _ _ f _, ← Matrix.conjTranspose_submatrix, heq]
  simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  exact QIT.partialTraceA_mono (partialTraceA_contraction_le _ P
    ((Matrix.nonneg_iff_posSemidef.mp hZ).submatrix f) hP)

variable [Nonempty a] [Nonempty b]

/-- A positive output whose residual marginal is dominated by the input
marginal is controlled by the reset channel. -/
theorem replace_bound_of_discard_le (W V : CMatrix ((a × c) × (b × d))) (hW : 0 ≤ W)
    (hle : let e := pairProdEquiv a b c d
           partialTraceA (W.submatrix e e) ≤ partialTraceA (V.submatrix e e)) :
    W ≤ (dimAB a b : ℝ)^2 • («replace» a b c d).map V := by
  let e := pairProdEquiv a b c d
  let U := partialTraceA (W.submatrix e e)
  let T := partialTraceA (V.submatrix e e)
  have hUT : Matrix.kronecker (1 : CMatrix (a × b)) U ≤
      Matrix.kronecker (1 : CMatrix (a × b)) T := by
    have hsub : Matrix.kronecker (1 : CMatrix (a × b)) T -
        Matrix.kronecker (1 : CMatrix (a × b)) U =
        Matrix.kronecker (1 : CMatrix (a × b)) (T - U) := by
      ext
      simp [Matrix.kronecker, Matrix.kroneckerMap_apply, mul_sub]
    rw [Matrix.le_iff, hsub]
    exact Matrix.PosSemidef.one.kronecker (Matrix.le_iff.mp hle)
  have hp := marginal_bound (W.submatrix e e)
    ((Matrix.nonneg_iff_posSemidef.mp hW).submatrix e).nonneg
  have hcomp := hp.trans (smul_le_smul_of_nonneg_left hUT (by positivity))
  have hsc : (Fintype.card (a × b) : ℝ) • Matrix.kronecker (1 : CMatrix (a × b)) T =
      (dimAB a b : ℝ)^2 • Matrix.kronecker (State.maximallyMixed (a × b)).matrix T := by
    have hReal (t : ℝ) (M : CMatrix (a × b)) : (t : ℂ) • M = t • M := by
      ext
      simp [Complex.real_smul]
    rw [State.maximallyMixed_matrix, hReal, Matrix.kronecker, Matrix.smul_kronecker, smul_smul]
    have hpos : (0 : ℝ) < Fintype.card (a × b) := by positivity
    rw [show dimAB a b = Fintype.card (a × b) from (Fintype.card_prod a b).symm,
      sq, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
  rw [hsc] at hcomp
  rw [replace_map, Matrix.le_iff]
  exact (Matrix.le_iff.mp hcomp).submatrix e.symm

/-- Identity branch of the single-site comparison. -/
theorem idle_bound (W : CMatrix ((a × c) × (b × d))) (hW : 0 ≤ W) :
    W ≤ (dimAB a b : ℝ)^2 • («replace» a b c d).map W :=
  replace_bound_of_discard_le W W hW le_rfl

/-- Contraction branch of the single-site comparison. -/
theorem site_bound_contraction (s c d : Type) [Fintype s] [DecidableEq s]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (P : CMatrix (r × (a × b))) (hP : Pᴴ * P ≤ 1)
    (Z : CMatrix ((r × s) × ((a × c) × (b × d)))) (hZ : 0 ≤ Z) :
    let p := siteProjection s c d P
    let Φ := Channel.traceOutLeft (r × s) ((a × c) × (b × d))
    Φ.map (p * Z * pᴴ) ≤ (dimAB a b : ℝ)^2 • («replace» a b c d).map (Φ.map Z) := by
  let p := siteProjection s c d P
  exact replace_bound_of_discard_le (partialTraceA (p * Z * pᴴ)) (partialTraceA Z)
    (partialTraceA_posSemidef
      ((Matrix.nonneg_iff_posSemidef.mp hZ).mul_mul_conjTranspose_same p)).nonneg
    (discard_site_le P hP Z hZ)

/-- Projection branch of the single-site comparison. -/
theorem site_bound (s c d : Type) [Fintype s] [DecidableEq s]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (P : CMatrix (r × (a × b))) (hP : 0 ≤ P) (hle : P ≤ 1) (hid : P * P = P)
    (Z : CMatrix ((r × s) × ((a × c) × (b × d)))) (hZ : 0 ≤ Z) :
    let p := siteProjection s c d P
    let Φ := Channel.traceOutLeft (r × s) ((a × c) × (b × d))
    Φ.map (p * Z * pᴴ) ≤ (dimAB a b : ℝ)^2 • («replace» a b c d).map (Φ.map Z) := by
  exact site_bound_contraction s c d P (by
    rw [(Matrix.nonneg_iff_posSemidef.mp hP).isHermitian.eq, hid]
    exact hle) Z hZ

end

end Decoupling.Converse.LocalizationSite
