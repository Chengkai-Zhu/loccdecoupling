import Decoupling.LOCC.ConversionUniform
import Decoupling.LOCC.ConversionLiminf

/-! Rate, symmetrization and correction checks for arbitrary mixed targets. -/

open QIT Filter
open scoped Topology ENNReal
namespace Decoupling.LOCC

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

-- A correlated pair of outputs is shuffled by one free adaptive operation.
example (σ : State (a × b)) (ω : State (TensorPower a 2 × TensorPower b 2)) :
    ∃ (τ : State (TensorPower a 2 × TensorPower b 2)) (μ : State (a × b)),
      ConversionStep 0 0 ω τ ∧ pairMarginal a b 0 τ = μ ∧ pairMarginal a b 1 τ = μ ∧
      μ.matrix = (2 : ℂ)⁻¹ • ((pairMarginal a b 0 ω).matrix + (pairMarginal a b 1 ω).matrix) ∧
      μ.normalizedTraceDistance σ ≤ (1/2 : ℝ) * marginalError σ ω := by
  obtain ⟨τ,μ,hτ,hμ,hs,he⟩ := conversionSymmetrize_mean σ (by decide) ω
  exact ⟨τ,μ,hτ,hμ 0,hμ 1,by simpa only [Nat.cast_ofNat, Fin.sum_univ_two] using hs,he⟩

-- The same slope gives the padded and the equal-length formulations.
example (σ : State (a × b)) :
    ∃ κ : ℝ → ℝ, κ 0 = 0 ∧ Tendsto κ (𝓝 0) (𝓝 0) ∧
      ∀ μ : State (a × b), μ.normalizedTraceDistance σ < 1/16 →
        SchmittSutterLemma21 μ σ (κ (μ.normalizedTraceDistance σ)) ∧
        MixedRepair μ σ (κ (μ.normalizedTraceDistance σ)) := by
  obtain ⟨κ,h0,ht,hκ⟩ := mixedRepair_modulus σ
  exact ⟨κ,h0,ht,fun μ _ ↦ ⟨(hκ μ).schmittSutterLemma21,hκ μ⟩⟩

-- Compare two actual suprema of liminfs, keeping exact catalyst return.
example (ρ : State (a × b)) (σ : State (c × d)) (h : 0 < distillableEntanglement ρ) :
    conversionLiminf ρ σ (fun τ ξ ↦ jointError τ ξ) =
      catalyticConversionLiminf ρ σ (fun τ ξ ↦ marginalError τ ξ) := by
  obtain ⟨hj,_,_,hm⟩ := conversionRates_eq_liminf ρ σ
  exact hj.symm.trans ((mixedConversion_general ρ σ h).2.2.trans hm)

-- At zero preparation cost both catalytic rates are infinite.
example (σ : State (a × b)) (h : entanglementCost σ = 0) :
    conversionRateCatalytic phi2State σ = ⊤ ∧ conversionRateCatalyticMarginal phi2State σ = ⊤ := by
  rw [conversionRateCatalytic_phi2_eq_inv, conversionRateCatalyticMarginal_phi2_eq_inv, h]
  simp

#print axioms conversionRates_eq_liminf
#print axioms conversionSymmetrize_mean
#print axioms MixedRepair.raise
#print axioms mixedRepair_modulus
#print axioms catalyticPreparation_reciprocals
#print axioms mixedConversion_general
#print axioms marginalPreparationCost_eq_entanglementCost

end Decoupling.LOCC
