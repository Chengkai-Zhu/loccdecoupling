import Decoupling.LOCC.ReliabilityLift

open QIT Decoupling.Information
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ σ : State (a × b)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : traceNorm (σ.matrix - ρ.matrix) ≤ ε ^ 2) :
    ∃ (m : ℕ) (Φ : PureVector (Fin m × (a × b))) (B : Fin m × (a × b) → ℂ),
      Φ.Purifies ρ ∧ (∀ i, schmidtRank (fun x ↦ B (i,x)) ≤ schmidtNumber σ) ∧
      ampNorm B ≤ 1 ∧ ampNorm (Φ.amp - B) ≤ ε := by
  obtain ⟨m, Φ, B, hΦ, hrank, hb, herr⟩ := reliabilityLift ρ σ _ le_rfl
  exact ⟨m, Φ, B, hΦ, hrank, hb,
    herr.trans ((Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hε))⟩

#print axioms reliabilityLift_reference
#print axioms reliabilityLift_projection
#print axioms reliabilityLift

end Decoupling.LOCC
