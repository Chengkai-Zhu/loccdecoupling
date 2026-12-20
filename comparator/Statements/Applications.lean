import Decoupling

open QIT Decoupling.Probability Decoupling.Converse
open scoped ENNReal unitInterval

namespace Decoupling.LOCC

theorem iidOperationalError_eq_flaggedError_contract (p : unitInterval) (n b : ℕ) :
    iidOperationalError n b (flaggedQutritState p) = Decoupling.Flagged.flaggedError n (p : ℝ) b :=
  iidOperationalError_eq_flaggedError p n b

theorem flagged_two_rates_contract {γ : ℝ} (hγ : 0 ≤ γ) :
    reliabilityRate (flaggedQutritState flaggedHalfParameter) (ENNReal.ofReal (γ * Real.log 2)) =
      ENNReal.ofReal (1 - 2 * binaryEntropy2Inv (max 0 (1 - γ / 2))) ∧
    reliabilityCost (flaggedQutritState flaggedHalfParameter) γ =
      1 / 2 - binaryEntropy2Inv (max 0 (1 - γ)) :=
  flagged_two_rates hγ

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem reliabilityRate_ge_operational_contract (ρ : State (a × b)) {γ : ℝ} (hγ : 0 ≤ γ) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) :=
  reliabilityRate_ge_operational ρ hγ

theorem reliabilityCost_saturated_iff_reverse_contract (ρ : State (a × b)) {γ : ℝ} (hγ : 0 ≤ γ) :
    converseCost ρ γ = (entanglementCost ρ).toReal ↔ reverseRelativeEntropy ρ ≤ (γ : EReal) :=
  reliabilityCost_saturated_iff_reverse ρ hγ

variable {a₁ b₁ a₂ b₂ : Type}
  [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁]
  [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]

theorem entanglementCost_productOptimality_general_contract (ω : State ((a₁ × b₁) × (a₂ × b₂))) :
    entanglementCost ((ω.marginalA.prod ω.marginalB).reindex
        (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) ≤
      entanglementCost (ω.reindex (productOptimalityCutEquiv a₁ b₁ a₂ b₂)) :=
  entanglementCost_productOptimality_general ω

end Decoupling.LOCC
