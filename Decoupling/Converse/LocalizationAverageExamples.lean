import Decoupling.Converse.LocalizationAverage

/-! Single-site endpoint and iteration checks for the comparison channel. -/

open scoped ComplexOrder MatrixOrder
open QIT Matrix

namespace Decoupling.Converse.LocalizationPolynomial

variable {X a b : Type} [Fintype X] [DecidableEq X] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b]

-- The norm of the shifted operator doubles at this endpoint.
example (Φ : Channel X (a × b)) :
    ∃ Ω : Channel (a × b) (a × b), (∀ σ, IsSeparable σ → IsSeparable (Ω.applyState σ)) ∧
      StepBound Φ Ω (1 + 1) 4 := by
  have h := exists_average_stepBound Φ (le_refl 1) (fun _ ↦ 1) (le_refl (1 : ℝ))
    (fun _ ↦ Channel.idChannel (a × b))
    (fun _ σ hσ ↦ by rwa [State.idChannel_applyState])
    (fun _ Z _ ↦ by simp [Channel.idChannel, MatrixMap.ofKraus])
  simpa [projectionAverage] using h

example (Φ : Channel X (a × b)) {n : ℕ} (hn : 1 ≤ n) (p : Fin n → CMatrix X)
    {R : ℝ} (hR : 1 ≤ R) (Ψ : Fin n → Channel (a × b) (a × b))
    (hsep : ∀ i σ, IsSeparable σ → IsSeparable ((Ψ i).applyState σ))
    (hdom : ∀ i Z, 0 ≤ Z → Φ.map (p i * Z * (p i)ᴴ) ≤ R • (Ψ i).map (Φ.map Z)) :
    ∃ Ω : Channel (a × b) (a × b), ∀ (σ : State X) (k : ℕ),
      let A := projectionAverage p + (n : ℝ)⁻¹ • (1 : CMatrix X)
      Φ.map (op A k * σ.matrix * (op A k)ᴴ) ≤
        ((40 * R)^k) • ((repeated Ω k).applyState (Φ.applyState σ)).matrix := by
  obtain ⟨Ω, _, hs⟩ := exists_average_stepBound Φ hn p hR Ψ hsep hdom
  refine ⟨Ω, fun σ k ↦ ?_⟩
  rw [show 40 * R = 10 * (4 * R) by ring]
  exact op_domination hs (by linarith) σ k

#print axioms Decoupling.Converse.LocalizationPolynomial.exists_average_stepBound

end Decoupling.Converse.LocalizationPolynomial
