import Decoupling.LOCC.MixedRepair

open scoped Topology
open Filter QIT
namespace Decoupling.LOCC

variable {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  (μ σ : State (c × d))

example (h : μ.normalizedTraceDistance σ = 0) : MixedRepair μ σ 0 :=
  mixedRepair_of_distance_zero h

example {κ : ℝ} (h : SchmittSutterLemma21 μ σ κ) :
    ∃ (B : ℕ → ℕ) (P : ∀ M : ℕ, MultiRoundLOCC (TensorPower c M × BellHalf (B M))
      (TensorPower d M × BellHalf (B M)) (TensorPower c M) (TensorPower d M)),
      (∀ M, (P M).maxBellCost ≤ B M) ∧
      Tendsto (fun M ↦ ((B M : ℝ) - M * κ) / M) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop, ∀ ν,
        ((effectiveChannel (B M) (P M)).applyState ν).traceNormDistance
          (σ.tensorPowerBipartite M) ≤ ν.traceNormDistance (μ.tensorPowerBipartite M) + ε :=
  (mixedRepair_of_schmittSutter μ σ κ h).protocols

#print axioms exists_appendCopies_realizable
#print axioms exists_repair_padding
#print axioms exists_mixedRepair_finite
#print axioms mixedRepair_of_schmittSutter
#print axioms mixedRepair_self
#print axioms mixedRepair_of_distance_zero
#print axioms MixedRepair.protocols

end Decoupling.LOCC
