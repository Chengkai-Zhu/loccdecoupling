import Decoupling.Converse.ProjectionGap

/-! Regression tests for the joint projection and the shifted average. -/

open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Decoupling.Converse

variable {X : Type} [Fintype X] [DecidableEq X]

example (p : Fin 0 → CMatrix X) (hc : ∀ i j, Commute (p i) (p j)) :
    projectionIntersection p hc = 1 := by
  simp [projectionIntersection]
  rfl

example (p : Fin 1 → CMatrix X) (hc : ∀ i j, Commute (p i) (p j)) :
    projectionAverage p = projectionIntersection p hc := by
  simp [projectionAverage, projectionIntersection]

/-- The spectral constant is sharp for the family consisting of the identity and zero. -/
example (p : Fin 2 → CMatrix X) (hp : p 0 = 1) (hp' : p 1 = 0)
    (hc : ∀ i j, Commute (p i) (p j)) :
    projectionAverage p - projectionIntersection p hc =
      (1 - (2 : ℝ)⁻¹) • (1 - projectionIntersection p hc) := by
  have he := mul_projectionIntersection p (by
    intro i; fin_cases i <;> simp [hp, hp']) hc 1
  rw [hp', Matrix.zero_mul] at he
  rw [← he, sub_zero, sub_zero, projectionAverage, Fin.sum_univ_two, hp, hp', add_zero]
  norm_num

example {n : ℕ} (hn : 1 ≤ n) (p : Fin n → CMatrix X)
    (hh : ∀ i, (p i).IsHermitian) (hi : ∀ i, p i * p i = p i)
    (hc : ∀ i j, Commute (p i) (p j)) :
    ∃ B : CMatrix X, B.PosSemidef ∧ (1 - B).PosSemidef ∧
      B * projectionIntersection p hc = 0 ∧ projectionIntersection p hc * B = 0 ∧
      projectionAverage p + (n : ℝ)⁻¹ • (1 : CMatrix X) =
        B + (1 + (n : ℝ)⁻¹) • projectionIntersection p hc := by
  obtain ⟨B, h0, h1, hBP, hPB, he⟩ := projection_average_split hn p hh hi hc
  exact ⟨B, Matrix.nonneg_iff_posSemidef.mp h0, Matrix.le_iff.mp h1, hBP, hPB, he⟩

#print axioms projectionIntersection
#print axioms projectionAverage
#print axioms projectionIntersection_union_bound
#print axioms mul_projectionIntersection
#print axioms projectionIntersection_fix_iff
#print axioms projection_average_gap
#print axioms projection_average_split

end Decoupling.Converse
