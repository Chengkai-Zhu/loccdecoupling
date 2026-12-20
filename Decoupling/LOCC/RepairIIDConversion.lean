import Decoupling.LOCC.RepairIID
import Decoupling.LOCC.CostLower
import Decoupling.LOCC.MixedUniversal

/-!
# Conditional mixed conversion from average IID readout

It suffices to analyze the chosen physical channel on one source state.
Contractivity then supplies the uniform input bound needed for repair.
-/

open QIT Matrix Filter
open scoped Topology ComplexOrder MatrixOrder

namespace Decoupling.LOCC
noncomputable section

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

/-- Fix the readout rate first, then the mixing density, then take the
block length to infinity. The padding cost contributes p times the
per-copy teleportation cost. -/
theorem GroverIIDReadout.repair_rate (h : GroverIIDReadout a b)
    (σ χ : State (a × b)) (P : CMatrix (a × b)) (hp : P.IsHermitian) (hi : P * P = P)
    (hσ : P * σ.matrix = σ.matrix) (hχ : P * χ.matrix = 0) (g : ℝ) (hg : 0 < g) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/16 ∧ ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < δ →
      MixedRepair (convexMix p p.2.1 p.2.2 σ χ) σ
        (g + (p : ℝ) * repairTeleportationCost a b) := by
  obtain ⟨δ,hδ,h16,hr⟩ := h P hp hi g hg
  refine ⟨δ,hδ,h16,fun p hpos hsmall ↦ ?_⟩
  let μ := convexMix p p.2.1 p.2.2 σ χ
  obtain ⟨B,ε,hB,hε,hs⟩ := hr p hpos hsmall μ (iid_bad_probability P σ χ hσ hχ p).le
  choose G hG he using fun n ↦ IIDReadoutAt.repair P hp σ χ hσ hχ p (hs n)
    (flaggedPreparationBudget p n)
  refine ⟨fun n ↦ B n + flaggedPreparationBudget p n * repairTeleportationCost a b, G,
    fun n ↦ ε n + 2 * flaggedTailWeight p n (flaggedPreparationBudget p n),
    hG, ?_, ?_, ?_⟩
  · have ht := hB.add (mixedBudget_limit p (repairTeleportationCost a b))
    rw [add_zero] at ht
    refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
    push_cast
    ring
  · simpa using hε.add ((tendsto_flaggedTailWeight p).const_mul 2)
  intro n ν
  exact (conversion_triangle _ ((G n).applyState (μ.tensorPowerBipartite n)) _).trans
    (add_le_add (conversion_contract _ _ _) (he n))

/-- An arbitrary small cost and an arbitrary small positive density can
be achieved together along each fixed orthogonal ray. -/
theorem mixedRayRepair_of_iidReadout (h : GroverIIDReadout a b) (σ χ : State (a × b))
    (ho : σ.matrix * χ.matrix = 0) : MixedRayRepair σ χ := by
  intro η hη δ hδ
  obtain ⟨r,hr,_,hrepair⟩ := h.repair_rate σ χ (repairSupport σ)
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

/-- The IID readout premise suffices for singular targets as well. -/
theorem schmittSutterNear_of_iidReadout (h : GroverIIDReadout a b) (σ : State (a × b)) :
    SchmittSutterNear σ :=
  schmittSutterNear_of_orthogonal σ (mixedRayRepair_of_iidReadout h σ)

/-- Mixed conversion with a positive-distillability source. Only the
target laboratories require the average IID readout premise. -/
theorem mixedConversion_of_iidReadout (h : GroverIIDReadout c d) (ρ : State (a × b))
    (σ : State (c × d)) (hED : 0 < distillableEntanglement ρ) :
    ConversionTheoremConclusion ρ σ :=
  mixedConversion_of_schmittSutter ρ σ hED (schmittSutterNear_of_iidReadout h σ)

end
end Decoupling.LOCC
