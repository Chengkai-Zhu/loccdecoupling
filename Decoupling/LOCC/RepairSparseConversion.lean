import Decoupling.LOCC.RepairSparse
import Decoupling.LOCC.CostLower
import Decoupling.LOCC.MixedUniversal

/-!
# Conditional mixed conversion via sparse nondestructive readout

The readout rate is chosen before the mixing weight. After the weight
has been fixed, the readout error and the overflow probability both
vanish in the block length. The readout premise remains explicit in each
conclusion below.
-/

open QIT Matrix Filter
open scoped Topology ComplexOrder MatrixOrder

namespace Decoupling.LOCC
noncomputable section

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

/-- Readout at rate g and replacement at rate p times the copy preparation
cost suffice. The same physical protocol gives the input-uniform bound. -/
theorem GroverSparseReadout.repair_rate (h : GroverSparseReadout a b)
    (σ χ : State (a × b)) (P : CMatrix (a × b)) (hp : P.IsHermitian) (hi : P * P = P)
    (hσ : P * σ.matrix = σ.matrix) (hχ : P * χ.matrix = 0) (g : ℝ) (hg : 0 < g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < δ →
      MixedRepair (convexMix p p.2.1 p.2.2 σ χ) σ
        (g + (p : ℝ) * repairTeleportationCost a b) := by
  obtain ⟨δ,hδ,hr⟩ := h P hp hi g hg
  refine ⟨δ,hδ,fun p hpos hsmall ↦ ?_⟩
  obtain ⟨B,ε,hB,hε,h0,hs⟩ := hr p hpos hsmall
  choose F hF he using fun n ↦ (hs n).repair (h0 n) σ χ hσ hχ p
  refine ⟨fun n ↦ B n + flaggedPreparationBudget p n * repairTeleportationCost a b, F,
    fun n ↦ ε n + 2 * flaggedTailWeight p n (flaggedPreparationBudget p n),
    hF, ?_, ?_, ?_⟩
  · have ht := hB.add (mixedBudget_limit p (repairTeleportationCost a b))
    rw [add_zero] at ht
    refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
    push_cast
    ring
  · simpa using hε.add ((tendsto_flaggedTailWeight p).const_mul 2)
  intro n ν
  let μ := convexMix p p.2.1 p.2.2 σ χ
  exact (conversion_triangle _ ((F n).applyState (μ.tensorPowerBipartite n)) _).trans
    (add_le_add (conversion_contract _ _ _) (he n))

/-- The density and readout rate can be made small simultaneously for
each orthogonal pair. -/
theorem mixedRayRepair_of_sparse (h : GroverSparseReadout a b) (σ χ : State (a × b))
    (ho : σ.matrix * χ.matrix = 0) : MixedRayRepair σ χ := by
  intro η hη δ hδ
  obtain ⟨r,hr,hrepair⟩ := h.repair_rate σ χ (repairSupport σ)
    (repairSupport_pos σ).isHermitian (repairSupport_idem σ)
    (repairSupport_fixes σ).1 (repairSupport_mul_eq_zero σ χ ho) _ (half_pos hη)
  obtain ⟨q,hq,hcost⟩ := mixedSmallFraction (repairTeleportationCost a b) (half_pos hη)
  obtain ⟨p,hp,hs⟩ := mixedSmallFraction 1
    (show 0 < min δ (min r (q:ℝ)) by positivity)
  rw [Nat.cast_one, mul_one, lt_min_iff, lt_min_iff] at hs
  refine ⟨p,hp,hs.1,_,?_,hrepair p hp hs.2.1⟩
  have hc := (mul_le_mul_of_nonneg_right hs.2.2.le
    (Nat.cast_nonneg (α := ℝ) (repairTeleportationCost a b))).trans_lt hcost
  linarith

/-- Conditional small-distance repair for all targets, including singular states. -/
theorem schmittSutterNear_of_sparse (h : GroverSparseReadout a b) (σ : State (a × b)) :
    SchmittSutterNear σ :=
  schmittSutterNear_of_orthogonal σ (mixedRayRepair_of_sparse h σ)

/-- The source must have positive distillable entanglement. Sparse readout
is assumed only on the target pair of laboratories. -/
theorem mixedConversion_of_sparse (h : GroverSparseReadout c d) (ρ : State (a × b))
    (σ : State (c × d)) (hED : 0 < distillableEntanglement ρ) :
    ConversionTheoremConclusion ρ σ :=
  mixedConversion_of_schmittSutter ρ σ hED (schmittSutterNear_of_sparse h σ)

end
end Decoupling.LOCC
