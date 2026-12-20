import Decoupling.LOCC.SupportRepairProjection

open QIT Decoupling.LOCC
open scoped ComplexOrder MatrixOrder

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The projected state can be chosen in the same trace-distance ball as the input. -/
example (σ : State (a × b)) (p : unitInterval) (hp : 0 < (p:ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : State (a × b), μ.normalizedTraceDistance σ < δ →
      ∃ ν : State (a × b), ν.normalizedTraceDistance σ < δ ∧
        ((1 - (p:ℝ) : ℝ) : ℂ) • ν.matrix ≤ σ.matrix ∧
        MixedRepair ν σ ((p:ℝ) * repairTeleportationCost a b) := by
  obtain ⟨δ, hd, h⟩ := mixedRepair_support_fraction σ p hp
  refine ⟨δ, hd, fun μ hμ => ?_⟩
  obtain ⟨ν, _, _, hv, hdom, hr⟩ := h μ hμ
  exact ⟨ν, hv.trans_lt hμ, hdom, hr⟩

#print axioms supportMass_bounds
#print axioms normalizedTraceDistance_support_le
#print axioms mixedRepair_support_fraction
#print axioms mixedRepair_support_near
