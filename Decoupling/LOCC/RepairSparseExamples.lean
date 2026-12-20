import Decoupling.LOCC.RepairSparseConversion

/-! Regression checks for the sparse readout assumption and its consequences. -/

open QIT Matrix

namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

-- With no marked positions allowed, the only admissible continuation is
-- known in advance. No query or additional Bell pair is needed.
example (P : CMatrix (a × b)) (n : ℕ) : SparseReadoutAt P n 0 0 0 := by
  intro k F hf
  refine ⟨F 0, by simpa using hf 0, ?_⟩
  intro x hx μ _
  have hz : x = 0 := by
    funext i
    change x i = 0
    have hi : x i ≠ 1 := by
      intro h
      have hp : 0 < bellFlagCount x :=
        Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
      omega
    omega
  rw [hz]
  simp

-- Exact readout for all positions has no overflow at finite length.
example (P : CMatrix (a × b)) (n B : ℕ) (h : SparseReadoutAt P n n B 0)
    (σ χ : State (a × b)) (hσ : P * σ.matrix = σ.matrix) (hχ : P * χ.matrix = 0)
    (p : unitInterval) :
    ConversionStep (B + n * repairTeleportationCost a b) 0
      ((convexMix p p.2.1 p.2.2 σ χ).tensorPowerBipartite n) (σ.tensorPowerBipartite n) := by
  have ht : flaggedTailWeight p n n = 0 := by
    exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right (not_lt.mpr (bellFlagCount_le n x))
  simpa only [ht, mul_zero, add_zero] using h.repair le_rfl σ χ hσ hχ p

-- The target may be singular. The readout premise is retained.
example (h : GroverSparseReadout a b) (σ : State (a × b)) :
    ConversionTheoremConclusion phi2State σ :=
  mixedConversion_of_sparse h _ _ distillableEntanglement_phi2_pos

#print axioms SparseReadoutAt
#print axioms GroverSparseReadout
#print axioms sparse_repair_post
#print axioms sparse_average
#print axioms SparseReadoutAt.repair
#print axioms GroverSparseReadout.repair_rate
#print axioms mixedRayRepair_of_sparse
#print axioms schmittSutterNear_of_sparse
#print axioms mixedConversion_of_sparse

end Decoupling.LOCC
