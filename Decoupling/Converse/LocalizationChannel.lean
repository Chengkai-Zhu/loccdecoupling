import Decoupling.Converse.LocalizationAverage
import Decoupling.Converse.LocalizationBridge

/-!
# A blurring channel from one-site comparisons

The channel depends on the projections and the fixed tolerance. Its estimate
holds simultaneously on the entire purified-distance ball.
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.Converse
open LocalizationPolynomial

/-- Sufficient one-site data for blurring a purified product. A fixed sequence
of channels handles all states in the ball, including nonsymmetric states. -/
theorem exists_localized_channel {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {n k : ℕ} (hn : 1 ≤ n)
    (α : State (a × b)) (θ : PureVector ((a × b) × (a × b))) (hθ : θ.Purifies α)
    (p : Fin n → CMatrix ((a × b) × (a × b)))
    (hh : ∀ i, (p i).IsHermitian) (hi : ∀ i, p i * p i = p i)
    (hc : ∀ i j, Commute (p i) (p j)) (hp : projectionIntersection p hc = θ.state.matrix)
    {R η L : ℝ} (hr : 1 ≤ R)
    (hsite : ∀ i, ∃ Ψ : Channel (a × b) (a × b),
      (∀ σ, IsSeparable σ → IsSeparable (Ψ.applyState σ)) ∧
      ∀ Z, 0 ≤ Z → (Channel.traceOutLeft (a × b) (a × b)).map (p i * Z * (p i)ᴴ) ≤
        R • Ψ.map ((Channel.traceOutLeft (a × b) (a × b)).map Z))
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hf : 1 ≤ f k (1 + 1 / (n : ℝ))) (hε : 1 ≤ η * f k (1 + 1 / (n : ℝ)))
    (hL : (2 / η) * (10 * (4 * R))^k ≤ L) :
    ∃ Ω : Channel (a × b) (a × b), (∀ σ, IsSeparable σ → IsSeparable (Ω.applyState σ)) ∧
      ∀ ξ : State (a × b), ξ.purifiedDistance α ≤ Real.sqrt (1 - η) →
        ((α.matrix - L • (Ω.applyState ξ).matrix)⁺).trace.re ≤ 2 * η := by
  choose Ψ hsep hdom using hsite
  obtain ⟨Ω, hs, hb⟩ := exists_average_stepBound _ hn p hr Ψ hsep hdom
  refine ⟨repeated Ω k, repeated_separable Ω hs k, ?_⟩
  intro ξ hd
  exact localized_blurring hn α ξ θ hθ p hh hi hc hp Ω
    (by linarith : 1 ≤ 4 * R) hb hη hη1 hd hf hε hL

end Decoupling.Converse
