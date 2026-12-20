import Decoupling.Achievability.SupportReduction

open scoped ComplexOrder MatrixOrder
open QIT Matrix Decoupling.Achievability

/-- A non-pure input admits the lower bound on its compressed square root
used in the packet concentration estimate. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (a × b)) (h : ¬∃ ψ : PureVector (a × b), ψ.state = ρ) :
    ∃ (r : ℕ) (_ : 2 ≤ r) (σ : State (Fin r)) (E : Matrix (a × b) (Fin r) ℂ),
      Eᴴ * E = 1 ∧ E * σ.matrix * Eᴴ = ρ.matrix ∧
      ∃ p : ℝ, 0 < p ∧ (Real.sqrt p : ℂ) • (1 : Mat r) ≤ psdSqrt σ.matrix := by
  obtain ⟨r, hr, σ, E, hE, hρ, hp⟩ := (support_reduction ρ).resolve_left h
  exact ⟨r, hr, σ, E, hE, hρ, _, hp, sqrt_smul_one_le_psdSqrt_state_matrix σ (by omega) hp⟩

#print axioms Decoupling.Achievability.support_reduction
