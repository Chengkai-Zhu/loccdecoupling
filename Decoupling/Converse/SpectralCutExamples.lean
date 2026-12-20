import Decoupling.Converse.SpectralCut

/-! Regression checks for low spectral cuts at the endpoint and for effect separation. -/

open scoped MatrixOrder ComplexOrder
open QIT Matrix

namespace Decoupling.Converse

variable {X : Type} [Fintype X] [DecidableEq X]

example (Q : CMatrix X) (hQ : 0 ≤ Q) :
    ∃ P : CMatrix X, 0 ≤ P ∧ P ≤ 1 ∧ P * P = P ∧ P * Q * P ≤ 0 := by
  obtain ⟨P, hP, hP1, hPP, _, h⟩ := exists_lowSpectralCut Q hQ (c := 0) le_rfl
  exact ⟨P, hP, hP1, hPP, by simpa using h⟩

example (ξ : State X) {P Q : CMatrix X} (hs : P * ξ.matrix * P = ξ.matrix)
    (h : P * Q * P ≤ (1 / 2 : ℝ) • (1 : CMatrix X)) :
    payoff ξ Q ≤ 1 / 2 :=
  payoff_le_of_spectralCut ξ hs h

example (ρ σ : State X) (h : ∀ T : CMatrix X, 0 ≤ T → T ≤ 1 → payoff ρ T ≤ payoff σ T) :
    ρ.matrix ≤ σ.matrix := by
  apply sub_nonpos.mp
  refine nonpos_of_trace_effects (ρ.pos.isHermitian.sub σ.pos.isHermitian) ?_
  intro T hT hT1
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  exact sub_nonpos.mpr (h T hT hT1)

#print axioms exists_lowSpectralCut
#print axioms nonpos_of_trace_effects
#print axioms payoff_le_of_spectralCut

end Decoupling.Converse
