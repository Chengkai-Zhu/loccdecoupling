import Decoupling.LOCC.ConversionLiminf

open QIT
namespace Decoupling.LOCC

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

theorem conversionRates_eq_liminf_contract (ρ : State (a × b)) (σ : State (c × d)) :
    conversionRate ρ σ = conversionLiminf ρ σ (fun τ ξ ↦ jointError τ ξ) ∧
    conversionRateMarginal ρ σ = conversionLiminf ρ σ (fun τ ξ ↦ marginalError τ ξ) ∧
    conversionRateCatalytic ρ σ = catalyticConversionLiminf ρ σ (fun τ ξ ↦ jointError τ ξ) ∧
    conversionRateCatalyticMarginal ρ σ =
      catalyticConversionLiminf ρ σ (fun τ ξ ↦ marginalError τ ξ) :=
  conversionRates_eq_liminf ρ σ

end Decoupling.LOCC
