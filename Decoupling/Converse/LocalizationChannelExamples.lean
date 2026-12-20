import Decoupling.Converse.LocalizationChannel
import Decoupling.Converse.LocalizationTransport

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QIT Matrix
open Decoupling.Converse Decoupling.Converse.LocalizationPolynomial

variable {X : Type} [Fintype X] [DecidableEq X]

-- The complementary block may have an eigenvalue exactly at the endpoint.
example (B : CMatrix X) (hb : 0 ≤ B) (hu : B ≤ 1) : ‖op B 2‖ ≤ 1 :=
  op_norm_le B hb hu 2

example (n : ℕ) (hn : 1 ≤ n) (p : Fin n → CMatrix X)
    (hh : ∀ i, (p i).IsHermitian) (hi : ∀ i, p i * p i = p i)
    (hc : ∀ i j, Commute (p i) (p j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, (k : ℝ) ≤ (1 / Real.sqrt ε + 1) * Real.sqrt n ∧
      ‖(f k (1 + 1 / (n : ℝ)))⁻¹ •
        op (projectionAverage p + (n : ℝ)⁻¹ • (1 : CMatrix X)) k -
        projectionIntersection p hc‖ ≤ ε := by
  obtain ⟨hsize, hf, hk⟩ := degree_bounds hε hn
  exact ⟨_, hsize, op_close_intersection hn p hh hi hc hf hk⟩

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Ψ : Channel (a × b) (a × b)) (h : ∀ σ, Decoupling.Converse.IsSeparable σ → Decoupling.Converse.IsSeparable (Ψ.applyState σ))
    (σ : State (a × b)) (hσ : Decoupling.Converse.IsSeparable σ) :
    Decoupling.Converse.IsSeparable ((repeated Ψ 0).applyState σ) :=
  repeated_separable Ψ h 0 σ hσ

#print axioms Decoupling.Converse.LocalizationPolynomial.op_eq_cfc
#print axioms Decoupling.Converse.LocalizationPolynomial.op_norm_le
#print axioms Decoupling.Converse.LocalizationPolynomial.normalized_op_close
#print axioms Decoupling.Converse.LocalizationPolynomial.op_close_intersection
#print axioms Decoupling.Converse.LocalizationPolynomial.op_domination
#print axioms Decoupling.Converse.LocalizationPolynomial.repeated_separable
#print axioms Decoupling.Converse.LocalizationPolynomial.localized_blurring
#print axioms Decoupling.Converse.transport_site_bound
#print axioms Decoupling.Converse.exists_localized_channel
