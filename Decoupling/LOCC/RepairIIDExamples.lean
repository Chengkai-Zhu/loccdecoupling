import Decoupling.LOCC.RepairIIDConversion

/-! Regression checks for the averaged input criterion. -/

open QIT Matrix
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

-- With no sites the empty pattern is certain and incurs no readout cost.
example (P : CMatrix (a × b)) (ω : State (a × b)) : IIDReadoutAt P ω 0 0 0 := by
  intro k F hf
  refine ⟨F 0, by simpa using hf 0, ?_⟩
  have hp (x : Fin 0 → Fin 2) : repairPattern P x = 1 := by
    trans RepairRankCut.tensor (fun _ : Fin 0 ↦ (1 : CMatrix (a × b)))
    · unfold repairPattern
      congr 1
      exact funext fun i ↦ Fin.elim0 i
    exact pattern_tensor_one a b 0
  have hs : (Finset.univ : Finset (Fin 0 → Fin 2)) = {0} := by
    ext x
    exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim _ _), fun _ ↦ Finset.mem_univ _⟩
  rw [iidContinuation, hs, Finset.sum_singleton, hp, Matrix.one_mul, Matrix.mul_one, sub_self]
  simp

-- When every pattern can be repaired, no overflow term is necessary.
example (P : CMatrix (a × b)) (hp : P.IsHermitian) (σ χ : State (a × b))
    (hσ : P * σ.matrix = σ.matrix) (hχ : P * χ.matrix = 0)
    (p : unitInterval) (n B : ℕ) (ε : ℝ)
    (h : IIDReadoutAt P (convexMix p p.2.1 p.2.2 σ χ) n B ε) :
    ConversionStep (B + n * repairTeleportationCost a b) ε
      ((convexMix p p.2.1 p.2.2 σ χ).tensorPowerBipartite n) (σ.tensorPowerBipartite n) := by
  have ht : flaggedTailWeight p n n = 0 :=
    Finset.sum_eq_zero fun x _ ↦ ite_eq_right (not_lt.mpr (bellFlagCount_le n x))
  simpa only [ht, mul_zero, add_zero] using IIDReadoutAt.repair P hp σ χ hσ hχ p h n

-- This application has only the average IID premise on the target side.
example (h : GroverIIDReadout a b) (σ : State (a × b)) :
    ConversionTheoremConclusion phi2State σ :=
  mixedConversion_of_iidReadout h _ _ distillableEntanglement_phi2_pos

#print axioms iidContinuation
#print axioms IIDReadoutAt
#print axioms GroverIIDReadout
#print axioms iid_bad_probability
#print axioms iidContinuation_mix
#print axioms iidContinuation_tail
#print axioms IIDReadoutAt.repair
#print axioms GroverIIDReadout.repair_rate
#print axioms mixedRayRepair_of_iidReadout
#print axioms schmittSutterNear_of_iidReadout
#print axioms mixedConversion_of_iidReadout

end Decoupling.LOCC
