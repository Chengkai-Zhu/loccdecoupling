import Decoupling.LOCC.RepairOracleGeneral

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

/-- The output and input lengths in this conclusion are those of
SchmittSutterLemma21. No support hypothesis restricts μ or σ. -/
example (σ : State (a × b)) (η : ℝ) (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ μ : State (a × b), 0 < μ.normalizedTraceDistance σ →
      μ.normalizedTraceDistance σ < min γ (1/16) →
      ∃ κ : ℝ, κ < η ∧ SchmittSutterLemma21 μ σ κ :=
  schmittSutterNear_general σ η hη

example (ρ : State (a × b)) (σ : State (c × d)) (h : 0 < distillableEntanglement ρ) :
    conversionRate ρ σ = conversionRateMarginal ρ σ ∧
    conversionRate ρ σ = conversionRateCatalytic ρ σ ∧
    conversionRate ρ σ = conversionRateCatalyticMarginal ρ σ :=
  mixedConversion_general ρ σ h
#print axioms oracleRepair_orthogonal
#print axioms mixedRayRepair_orthogonal
#print axioms schmittSutterNear_general
#print axioms mixedRepairNear_general
#print axioms mixedConversion_general
end
end Decoupling.LOCC
