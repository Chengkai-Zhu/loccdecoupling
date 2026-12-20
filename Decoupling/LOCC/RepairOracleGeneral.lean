import Decoupling.LOCC.RepairOracleLayer
import Decoupling.LOCC.RepairOracleIteration
import Decoupling.LOCC.CostLower
import Decoupling.LOCC.MixedUniversal

/-! # Repair at arbitrarily small rates for every finite-dimensional target

For a fixed target, first choose the Bell price, next the perturbation
radius, and finally a sequence of physical protocols for each input.
The single-search layers act directly on mixtures of product words.
No sparse readout hypothesis is needed. -/

open QIT Matrix
open scoped ComplexOrder
namespace Decoupling.LOCC
noncomputable section

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

/-- A fixed positive density is allowed as length grows. The threshold
is chosen before the density and independently of the block length. -/
theorem oracleRepair_orthogonal (ρ σ : State (a × b)) (ho : ρ.matrix * σ.matrix = 0)
    (g : ℝ) (hg : 0 < g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : unitInterval, (p : ℝ) ≤ δ →
      MixedRepair (convexMix p p.2.1 p.2.2 ρ σ) ρ g :=
  oracleIteration ρ σ
    (oracleLayer ρ σ (repairSupport_pos ρ).isHermitian (repairSupport_idem ρ)
      (repairSupport_fixes ρ).1 (repairSupport_mul_eq_zero ρ σ ho)) g hg

theorem mixedRayRepair_orthogonal (ρ σ : State (a × b)) (ho : ρ.matrix * σ.matrix = 0) :
    MixedRayRepair ρ σ := by
  intro η hη δ hδ
  obtain ⟨t,ht,h⟩ := oracleRepair_orthogonal ρ σ ho _ (half_pos hη)
  obtain ⟨p,hp,hpt⟩ := mixedSmallFraction 1 (lt_min hδ ht)
  rw [Nat.cast_one, mul_one, lt_min_iff] at hpt
  exact ⟨p,hp,hpt.1,η/2,half_lt_self hη,h p hpt.2.le⟩

/-- The fixed-length Schmitt–Sutter guarantee, including singular targets. -/
theorem schmittSutterNear_general (σ : State (a × b)) : SchmittSutterNear σ :=
  schmittSutterNear_of_orthogonal σ (mixedRayRepair_orthogonal σ)

/-- The equal-length formulation gives a bound uniform over input
perturbations of the nominal tensor power. -/
theorem mixedRepairNear_general (σ : State (a × b)) : MixedRepairNear σ :=
  (mixedRepairNear_iff_schmittSutterNear σ).mpr (schmittSutterNear_general σ)

/-- All four conversion rates coincide for any target and distillable
source. No positivity assumption is made on the target's spectrum. -/
theorem mixedConversion_general (ρ : State (a × b)) (σ : State (c × d))
    (hED : 0 < distillableEntanglement ρ) :
    ConversionTheoremConclusion ρ σ :=
  mixedConversion_of_schmittSutter ρ σ hED (schmittSutterNear_general σ)

end
end Decoupling.LOCC
