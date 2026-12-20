import Decoupling.LOCC.MixedSmallMixture
import Decoupling.LOCC.ReliabilityBlocks

open QIT Matrix Filter
open scoped Topology ComplexOrder MatrixOrder

namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Padding the input and trimming the output recover the precise block sizes. -/
theorem MixedRepair.schmittSutterLemma21 {μ σ : State (a × b)} {κ : ℝ}
    (h : MixedRepair μ σ κ) : SchmittSutterLemma21 μ σ κ := by
  obtain ⟨B,A,ε,hA,hB,hε,herr⟩ := h
  have hs (M : ℕ) : ConversionStep (B M) (ε M)
      (μ.tensorPowerBipartite (M + repairBlockSize M + 1))
      (σ.tensorPowerBipartite (M - repairBlockSize M)) := by
    have hmid : ConversionStep (B M) (ε M) (μ.tensorPowerBipartite M)
        (σ.tensorPowerBipartite M) := ⟨_, hA M, by simpa using herr M (μ.tensorPowerBipartite M)⟩
    simpa only [Nat.zero_add, Nat.add_zero, add_zero, zero_add] using
      ((reliabilityTrim μ (show M ≤ M + repairBlockSize M + 1 by omega)).trans hmid).trans
        (reliabilityTrim σ (Nat.sub_le M (repairBlockSize M)))
  choose F hf he using hs
  choose P _ hP using hf
  refine ⟨B, P, hB, squeeze_zero (fun _ ↦ traceNorm_nonneg _) (fun M ↦ ?_) hε⟩
  have hF : protocolEffectiveChannel (B M) (P M) = F M := by
    rw [Channel.mk.injEq]
    exact LinearMap.ext (hP M)
  rw [hF]
  exact he M

theorem schmittSutter_binary (μ τ : State (a × b)) (p : unitInterval) :
    SchmittSutterLemma21 μ (convexMix p p.2.1 p.2.2 μ τ) ((p : ℝ) * repairTeleportationCost a b) :=
  (mixedRepair_binary μ τ p).schmittSutterLemma21

end
end Decoupling.LOCC
