import QIT.Util.Matrix.PosSqrt
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Tactic.Module

/-!
# Gap for the average of commuting projections

The joint projection is the product of the local projections. On its complement
the average has spectrum at most `1 - 1/n`. Adding `1/n` times the identity
therefore splits the operator into a positive contraction on that complement
and an isolated eigenvalue on the joint range. This is the finite-matrix step
needed before applying a polynomial filter in the smoothing argument.
-/

open scoped ComplexOrder MatrixOrder
open QIT Matrix

namespace Decoupling.Converse

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

omit [DecidableEq X] in
private theorem projection_nonneg {P : CMatrix X} (hh : P.IsHermitian) (hi : P * P = P) :
    0 ≤ P := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self P).nonneg
  rwa [hh.eq, hi] at h

private theorem projection_compl_mul {P : CMatrix X} (hi : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero]

omit [DecidableEq X] in
private theorem product_projection {P Q : CMatrix X} (hp : P.IsHermitian)
    (hi : P * P = P) (hq : Q.IsHermitian) (hj : Q * Q = Q) (hc : Commute P Q) :
    (P * Q).IsHermitian ∧ P * Q * (P * Q) = P * Q := by
  constructor
  · change (P * Q)ᴴ = P * Q
    rw [Matrix.conjTranspose_mul, hq.eq, hp.eq, hc.eq]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc P Q P, ← hc.eq, ← Matrix.mul_assoc,
      hi, Matrix.mul_assoc, hj]

private theorem product_projection_union_bound {P Q : CMatrix X} (hp : P.IsHermitian)
    (hi : P * P = P) (hq : Q.IsHermitian) (hj : Q * Q = Q) (hc : Commute P Q) :
    1 - P * Q ≤ (1 - P) + (1 - Q) := by
  have hcomm : Commute (1 - P) (1 - Q) :=
    (Commute.one_left _).sub_left ((Commute.one_right _).sub_right hc)
  obtain ⟨h, h'⟩ := product_projection (Matrix.isHermitian_one.sub hp)
    (projection_compl_mul hi) (Matrix.isHermitian_one.sub hq) (projection_compl_mul hj) hcomm
  have hnn := projection_nonneg h h'
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one] at hnn
  apply sub_nonneg.mp
  convert hnn using 1
  abel

omit [DecidableEq X] in
private theorem projection_comm (p : Fin n → CMatrix X) (hc : ∀ i j, Commute (p i) (p j))
    (s : Finset (Fin n)) : (s : Set (Fin n)).Pairwise (Function.onFun Commute p) :=
  fun i _ j _ _ ↦ hc i j

/-- The joint projection for a commuting family of local projections. -/
def projectionIntersection (p : Fin n → CMatrix X) (hc : ∀ i j, Commute (p i) (p j)) :
    CMatrix X :=
  Finset.univ.noncommProd p (projection_comm p hc _)

/-- The average of the local projections. -/
def projectionAverage (p : Fin n → CMatrix X) : CMatrix X :=
  (n : ℝ)⁻¹ • ∑ i, p i

private theorem projection_product_bound (p : Fin n → CMatrix X)
    (hh : ∀ i, (p i).IsHermitian) (hi : ∀ i, p i * p i = p i)
    (hc : ∀ i j, Commute (p i) (p j)) (s : Finset (Fin n)) :
    let P := s.noncommProd p (projection_comm p hc _)
    P.IsHermitian ∧ P * P = P ∧ 1 - P ≤ ∑ i ∈ s, (1 - p i) := by
  induction s using Finset.induction_on with
  | empty => simp [Matrix.isHermitian_one]
  | @insert i s his ih =>
    let Q := s.noncommProd p (projection_comm p hc _)
    have hcomm : Commute (p i) Q :=
      Finset.noncommProd_commute s p _ _ (fun j _ ↦ hc i j)
    obtain ⟨hq, hj, hbound⟩ := ih
    obtain ⟨h, h'⟩ := product_projection (hh i) (hi i) hq hj hcomm
    dsimp only
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ his, Finset.sum_insert his]
    exact ⟨h, h', (product_projection_union_bound (hh i) (hi i) hq hj hcomm).trans
      (add_le_add le_rfl hbound)⟩

/-- An operator union bound, valid also for the empty product. -/
theorem projectionIntersection_union_bound (p : Fin n → CMatrix X)
    (hh : ∀ i, (p i).IsHermitian) (hi : ∀ i, p i * p i = p i)
    (hc : ∀ i j, Commute (p i) (p j)) :
    1 - projectionIntersection p hc ≤ ∑ i, (1 - p i) :=
  (projection_product_bound p hh hi hc Finset.univ).2.2

/-- Each factor acts as the identity on the intersection. -/
theorem mul_projectionIntersection (p : Fin n → CMatrix X)
    (hi : ∀ i, p i * p i = p i) (hc : ∀ i j, Commute (p i) (p j)) (i : Fin n) :
    p i * projectionIntersection p hc = projectionIntersection p hc := by
  unfold projectionIntersection
  rw [← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ i) p,
    ← Matrix.mul_assoc, hi]

/-- The intersection fixes exactly the vectors fixed by every local projection. -/
theorem projectionIntersection_fix_iff (p : Fin n → CMatrix X)
    (hi : ∀ i, p i * p i = p i) (hc : ∀ i j, Commute (p i) (p j)) (v : X → ℂ) :
    projectionIntersection p hc *ᵥ v = v ↔ ∀ i, p i *ᵥ v = v := by
  constructor
  · intro h i
    calc
      _ = p i *ᵥ (projectionIntersection p hc *ᵥ v) := congrArg (p i *ᵥ ·) h.symm
      _ = v := by rw [Matrix.mulVec_mulVec, mul_projectionIntersection p hi hc, h]
  · intro h
    suffices ∀ s : Finset (Fin n),
        s.noncommProd p (projection_comm p hc _) *ᵥ v = v from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ his, ← Matrix.mulVec_mulVec, ih, h]

/-- The averaged projection contracts by at least `1/n` on the orthogonal complement. -/
theorem projection_average_gap (hn : 1 ≤ n) (p : Fin n → CMatrix X)
    (hh : ∀ i, (p i).IsHermitian) (hi : ∀ i, p i * p i = p i)
    (hc : ∀ i j, Commute (p i) (p j)) :
    let P := projectionIntersection p hc
    let A := projectionAverage p
    0 ≤ P ∧ P ≤ 1 ∧ P * P = P ∧ A * P = P ∧ P * A = P ∧
      0 ≤ A - P ∧ A - P ≤ (1 - (n : ℝ)⁻¹) • (1 - P) := by
  let P := projectionIntersection p hc
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have ht : 0 ≤ (n : ℝ)⁻¹ := by positivity
  obtain ⟨hP, hid, hbound⟩ := projection_product_bound p hh hi hc Finset.univ
  have hfix (i : Fin n) : p i * P = P := mul_projectionIntersection p hi hc i
  have hfix' (i : Fin n) : P * p i = P := by
    have h := congrArg Matrix.conjTranspose (hfix i)
    rw [Matrix.conjTranspose_mul, (show P.IsHermitian from hP).eq, (hh i).eq] at h
    exact h
  have havg : (n : ℝ)⁻¹ • (∑ _ : Fin n, P) = P := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ hn0]
  refine ⟨projection_nonneg hP hid, sub_nonneg.mp (projection_nonneg
    (Matrix.isHermitian_one.sub hP) (projection_compl_mul hid)), hid, ?_, ?_, ?_, ?_⟩
  · change projectionAverage p * P = P
    simp only [projectionAverage, Matrix.smul_mul, Matrix.sum_mul, hfix, havg]
  · change P * projectionAverage p = P
    simp only [projectionAverage, Matrix.mul_smul, Matrix.mul_sum, hfix', havg]
  · have hle (i : Fin n) : P ≤ p i := by
      have he : (p i - P) * (p i - P) = p i - P := by
        rw [Matrix.sub_mul, Matrix.mul_sub, hi, hfix, Matrix.mul_sub, hfix',
          show P * P = P from hid, sub_self, sub_zero]
      exact sub_nonneg.mp (projection_nonneg ((hh i).sub hP) he)
    apply sub_nonneg.mpr
    calc
      P = (n : ℝ)⁻¹ • (∑ _ : Fin n, P) := havg.symm
      _ ≤ projectionAverage p :=
        smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hle i) ht
  · have h : 1 - P ≤ (n : ℝ) • (1 : CMatrix X) - ∑ i, p i := by
      simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_smul_eq_nsmul] using! hbound
    have h' := smul_le_smul_of_nonneg_left h ht
    rw [smul_sub, smul_sub, inv_smul_smul₀ hn0] at h'
    change (n : ℝ)⁻¹ • (∑ i, p i) - P ≤ (1 - (n : ℝ)⁻¹) • (1 - P)
    rw [sub_smul, one_smul, smul_sub]
    apply sub_nonneg.mp
    convert sub_nonneg.mpr h' using 1
    abel

/-- The exact shifted decomposition for a polynomial filter. The remainder acts
on the complementary subspace and is a positive contraction. -/
theorem projection_average_split (hn : 1 ≤ n) (p : Fin n → CMatrix X)
    (hh : ∀ i, (p i).IsHermitian) (hi : ∀ i, p i * p i = p i)
    (hc : ∀ i j, Commute (p i) (p j)) :
    let P := projectionIntersection p hc
    let A := projectionAverage p
    ∃ B : CMatrix X, 0 ≤ B ∧ B ≤ 1 ∧ B * P = 0 ∧ P * B = 0 ∧
      A + (n : ℝ)⁻¹ • (1 : CMatrix X) = B + (1 + (n : ℝ)⁻¹) • P := by
  obtain ⟨hP, hP1, hid, hAP, hPA, hnonneg, hgap⟩ := projection_average_gap hn p hh hi hc
  let P := projectionIntersection p hc
  let A := projectionAverage p
  let t : ℝ := (n : ℝ)⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨A - P + t • (1 - P), add_nonneg hnonneg
    (smul_nonneg ht (sub_nonneg.mpr hP1)), ?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ (1 - t) • (1 - P) + t • (1 - P) := add_le_add hgap le_rfl
      _ = 1 - P := by rw [← add_smul, sub_add_cancel, one_smul]
      _ ≤ 1 := sub_le_self _ hP
  · dsimp only [A, P]
    rw [Matrix.add_mul, Matrix.sub_mul, hAP, hid, Matrix.smul_mul, Matrix.sub_mul,
      Matrix.one_mul, hid, sub_self, smul_zero, add_zero]
  · dsimp only [A, P]
    rw [Matrix.mul_add, Matrix.mul_sub, hPA, hid, Matrix.mul_smul, Matrix.mul_sub,
      Matrix.mul_one, hid, sub_self, smul_zero, add_zero]
  · dsimp only [A, P, t]
    module

end

end Decoupling.Converse
