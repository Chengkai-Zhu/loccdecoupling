import Decoupling.LOCC.RepairFilter
import Decoupling.Converse.ProjectionGap
import Decoupling.Converse.LocalizationOperator

/-!
# A positive contraction for the all-pass projection

Adding the intersection projection to the failure count puts its entire
spectrum in [1,B]. On the complement this shift changes nothing. The
compression of the polynomial in the shifted count thus gives an exact
formula for the error of the polynomial in the original count.
-/

open QIT Matrix Decoupling.Converse
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Decoupling.LOCC

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]
local instance : CStarAlgebra (CMatrix X) := {}

private theorem repair_intertwine {A B T : CMatrix X} (ht : T * A = B * T)
    (p : Polynomial ℝ) : T * Polynomial.aeval A p = Polynomial.aeval B p * T := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial n x =>
    have ht' : T * A ^ n = B ^ n * T := (show SemiconjBy T A B from ht).pow_right n
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, ht']

private theorem repair_compress {A Q : CMatrix X} (hq : Q * Q = Q)
    (hqa : Q * A = 0) (haq : A * Q = 0) (p : Polynomial ℝ) (h0 : p.eval 0 = 1) :
    Polynomial.aeval A p - Q = (1-Q) * Polynomial.aeval (A+Q) p * (1-Q) := by
  have hz : Polynomial.aeval (0 : CMatrix X) p = 1 := by
    have h := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := CMatrix X) 0 p
    simpa only [map_zero, h0, map_one] using h
  have h2 : Polynomial.aeval A p * Q = Q := by
    rw [← repair_intertwine (show Q * 0 = A * Q by rw [haq, Matrix.mul_zero]), hz,
      Matrix.mul_one]
  have hi : (1-Q) * (A+Q) = A * (1-Q) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, hqa, hq, Matrix.mul_sub,
      Matrix.mul_one, haq]
    abel
  rw [repair_intertwine hi, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub Q,
    Matrix.mul_one, hq, sub_self, sub_zero, Matrix.mul_sub, Matrix.mul_one, h2]

private theorem repair_spectral {A : CMatrix X} {B δ : ℝ}
    (ha : (1 : CMatrix X) ≤ A) (hb : A ≤ B • (1 : CMatrix X))
    (p : Polynomial ℝ) (hp : ∀ t : ℝ, 1 ≤ t → t ≤ B → 0 ≤ p.eval t ∧ p.eval t ≤ δ) :
    0 ≤ Polynomial.aeval A p ∧ Polynomial.aeval A p ≤ δ • (1 : CMatrix X) := by
  have hs : IsSelfAdjoint A := .of_nonneg (zero_le_one.trans ha)
  have hl : algebraMap ℝ (CMatrix X) 1 ≤ A := by rwa [map_one]
  have hu : A ≤ algebraMap ℝ (CMatrix X) B := by rwa [Algebra.algebraMap_eq_smul_one]
  have h (t : ℝ) (ht : t ∈ spectrum ℝ A) :=
    hp t ((algebraMap_le_iff_le_spectrum hs).mp hl t ht)
      ((le_algebraMap_iff_spectrum_le hs).mp hu t ht)
  rw [← cfc_polynomial _ _ hs, ← Algebra.algebraMap_eq_smul_one]
  exact ⟨cfc_nonneg fun t ht => (h t ht).1,
    cfc_le_algebraMap _ _ _ (fun t ht => (h t ht).2) p.continuous.continuousOn hs⟩

/-- The error is positive, supported on the complement and bounded there by δ. -/
theorem repairFilter_order {B : ℕ} (hB : 1 ≤ B) {δ : ℝ}
    (p : Polynomial ℝ) (h0 : p.eval 0 = 1)
    (hp : ∀ t : ℝ, 1 ≤ t → t ≤ B → 0 ≤ p.eval t ∧ p.eval t ≤ δ)
    (S : Fin B → CMatrix X) (hh : ∀ i, (S i).IsHermitian) (hi : ∀ i, S i * S i = S i)
    (hc : ∀ i j, Commute (S i) (S j)) :
    let Q := projectionIntersection S hc
    let R := Polynomial.aeval (∑ i, (1 - S i)) p
    0 ≤ R - Q ∧ R - Q ≤ δ • (1 - Q) := by
  let Q := projectionIntersection S hc
  let A : CMatrix X := ∑ i, (1 - S i)
  obtain ⟨hq, _, hid, _, _, hgap, _⟩ := projection_average_gap hB S hh hi hc
  have hqq : Q.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hq).isHermitian
  have haq : A * Q = 0 := by
    simp only [A, Matrix.sum_mul, Matrix.sub_mul, Matrix.one_mul,
      Q, mul_projectionIntersection S hi hc, sub_self, Finset.sum_const_zero]
  have hqa : Q * A = 0 := by
    have h := congrArg Matrix.conjTranspose haq
    have hs : A.IsHermitian := by
      unfold A
      show (∑ i, (1 - S i))ᴴ = _
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => (Matrix.isHermitian_one.sub (hh i)).eq
    rwa [Matrix.conjTranspose_mul, hs.eq, hqq.eq, Matrix.conjTranspose_zero] at h
  have hl : 1 ≤ A + Q := sub_le_iff_le_add.mp (projectionIntersection_union_bound S hh hi hc)
  have hu : A + Q ≤ (B:ℝ) • (1 : CMatrix X) := by
    have hsum : Q ≤ ∑ i, S i := by
      have hb : 1 ≤ (B:ℝ) := by exact_mod_cast hB
      have he := smul_le_smul_of_nonneg_left (sub_nonneg.mp hgap)
        (show (0:ℝ) ≤ B by positivity)
      rw [projectionAverage, smul_inv_smul₀ (by positivity : (B:ℝ) ≠ 0)] at he
      exact (le_smul_of_one_le_left hq hb).trans he
    unfold A
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    exact (add_le_add_right hsum _).trans_eq (sub_add_cancel _ _)
  have hhq : (1 - Q)ᴴ = 1 - Q := (Matrix.isHermitian_one.sub hqq).eq
  have h1q : (1-Q)*(1-Q) = 1-Q := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, show Q * Q = Q from hid,
      sub_self, sub_zero]
  obtain ⟨hpos, hle⟩ := repair_spectral hl hu p hp
  have h1 := (Matrix.nonneg_iff_posSemidef.mp hpos).mul_mul_conjTranspose_same (1-Q)
  have h2 := (Matrix.le_iff.mp hle).mul_mul_conjTranspose_same (1-Q)
  rw [hhq] at h1
  rw [hhq, Matrix.mul_sub (1-Q), Matrix.sub_mul _ _ (1-Q), Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, h1q] at h2
  change 0 ≤ Polynomial.aeval A p - Q ∧ Polynomial.aeval A p - Q ≤ δ • (1-Q)
  rw [repair_compress hid hqa haq p h0]
  exact ⟨h1.nonneg, Matrix.le_iff.mpr h2⟩

/-- One polynomial works for arbitrary families of B commuting orthogonal projections. -/
theorem exists_repairFilter {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B : ℕ, 1 ≤ B → ∃ p : Polynomial ℝ,
      (p.natDegree:ℝ) ≤ K * Real.sqrt B ∧
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (S : Fin B → CMatrix Y)
        (_hh : ∀ i, (S i).IsHermitian) (_hi : ∀ i, S i * S i = S i)
        (hc : ∀ i j, Commute (S i) (S j)),
        let R := Polynomial.aeval (∑ i, (1 - S i)) p
        0 ≤ R ∧ R ≤ 1 ∧ ‖R - projectionIntersection S hc‖ ≤ δ := by
  obtain ⟨K, hK, h⟩ := exists_repairFilter_polynomial hδ
  refine ⟨K, hK, fun B hB => ?_⟩
  obtain ⟨p, hd, h0, hp⟩ := h B hB
  refine ⟨p, hd, fun {Y} _ _ S hh hi hc => ?_⟩
  obtain ⟨hq, hu, _⟩ := projection_average_gap hB S hh hi hc
  obtain ⟨hl, ht⟩ := repairFilter_order hB p h0 hp S hh hi hc
  refine ⟨hq.trans (sub_nonneg.mp hl), (sub_le_sub_iff_right _).mp (ht.trans ?_), ?_⟩
  · exact smul_le_of_le_one_left (sub_nonneg.mpr hu) (min_le_right _ _)
  · apply (CStarAlgebra.norm_le_iff_le_algebraMap _ hδ.le hl).mpr
    rw [Algebra.algebraMap_eq_smul_one]
    exact ht.trans ((smul_le_smul_of_nonneg_right (min_le_left _ _)
      (sub_nonneg.mpr hu)).trans (smul_le_smul_of_nonneg_left (sub_le_self _ hq) hδ.le))

end
end Decoupling.LOCC
