import Decoupling.LOCC.RepairPattern
import Decoupling.LOCC.RepairString
import Decoupling.LOCC.MixedSmallMixture

/-!
# Sparse nondestructive pattern readout

The readout assumption is stated directly for finite adaptive LOCC trees.
It allows an arbitrary classical continuation after the pattern is known.
One physical channel must work simultaneously for every promised label
and every input supported in the associated joint eigenspace. Nothing
is required on overflowing labels beyond the channel and budget laws.

This file does not assume that a phase query by itself supplies the
readout. In particular, implementing all labels, preserving the input,
and enforcing the worst-case Bell budget are part of the hypothesis.
-/

open QIT Matrix Filter
open scoped Topology ComplexOrder MatrixOrder

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Finite-block test of a projector. A one in the label means the orthogonal
complement. The comparison is with the requested continuation applied to
the original input, using full trace norm. -/
def SparseReadoutAt (P : CMatrix (a × b)) (n capacity B : ℕ) (ε : ℝ) : Prop :=
  ∀ (k : ℕ) (F : (Fin n → Fin 2) → Channel
      (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n)),
    (∀ x, BellRealizable k (F x)) →
    ∃ G : Channel (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n),
      BellRealizable (B+k) G ∧
      ∀ x : Fin n → Fin 2, bellFlagCount x ≤ capacity →
        ∀ μ : State (TensorPower a n × TensorPower b n),
          repairPattern P x * μ.matrix = μ.matrix →
          (G.applyState μ).traceNormDistance ((F x).applyState μ) ≤ ε

/-- Explicit readout hypothesis. For each projector and positive rate, all
sufficiently sparse promises have a uniform vanishing error. Unused Bell
pairs may be padded to the stated asymptotic rate. -/
def GroverSparseReadout (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] : Prop :=
  ∀ P : CMatrix (a × b), P.IsHermitian → P * P = P →
    ∀ g : ℝ, 0 < g → ∃ δ : ℝ, 0 < δ ∧
      ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < δ →
        ∃ (B : ℕ → ℕ) (ε : ℕ → ℝ),
          Tendsto (fun n ↦ ((B n : ℝ) - n * g) / n) atTop (𝓝 0) ∧
          Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
          ∀ n, SparseReadoutAt P n (flaggedPreparationBudget p n) (B n) (ε n)

private theorem pad_endo {k l : ℕ} {F : Channel (a × b) (a × b)}
    (hf : BellRealizable k F) (hkl : k ≤ l) : BellRealizable l F := by
  obtain ⟨T,hT,he⟩ := hf.protocol hkl
  rw [← he]
  exact BellRealizable.effective _ hT

/-- When the label is known, discard the marked copies, restore only these
copies and pad the physical supply to the common branch budget. -/
theorem sparse_repair_post (σ χ : State (a × b)) (n capacity : ℕ) (x : Fin n → Fin 2) :
    ∃ F : Channel (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n),
      BellRealizable (capacity * repairTeleportationCost a b) F ∧
      (bellFlagCount x ≤ capacity →
        (F.applyState (reliabilityString σ χ n x)).traceNormDistance
          (σ.tensorPowerBipartite n) ≤ 0) := by
  by_cases hx : bellFlagCount x ≤ capacity
  · obtain ⟨G,hG,hg⟩ := exists_repair_padding σ (Nat.sub_add_cancel (bellFlagCount_le n x))
    have h : ConversionStep (bellFlagCount x * repairTeleportationCost a b) 0
        (σ.tensorPowerBipartite (n - bellFlagCount x)) (σ.tensorPowerBipartite n) :=
      ⟨G,hG,by rw [hg]; simp⟩
    have hs := (repairString_discard σ χ n x).trans h
    rw [Nat.zero_add, zero_add] at hs
    obtain ⟨F,hF,he⟩ := hs
    exact ⟨F,pad_endo hF (Nat.mul_le_mul_right _ hx),fun _ ↦ he⟩
  exact ⟨_,pad_endo (BellRealizable.localChannels (Channel.idChannel _) (Channel.idChannel _))
    (Nat.zero_le _),fun h ↦ (hx h).elim⟩

/-- A common channel on all labels has full trace-norm error bounded by the
promised error plus twice the probability of an overflow. -/
theorem sparse_average (σ χ : State (a × b)) (p : unitInterval) (n capacity : ℕ)
    (G : Channel (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n))
    {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ x : Fin n → Fin 2, bellFlagCount x ≤ capacity →
      (G.applyState (reliabilityString σ χ n x)).traceNormDistance (σ.tensorPowerBipartite n) ≤ ε) :
    (G.applyState ((convexMix p p.2.1 p.2.2 σ χ).tensorPowerBipartite n)).traceNormDistance
      (σ.tensorPowerBipartite n) ≤ ε + 2 * flaggedTailWeight p n capacity := by
  let τ := σ.tensorPowerBipartite n
  let w := fun x : Fin n → Fin 2 ↦ flaggedWeight p x
  have hτ : τ.matrix = ∑ x, (w x : ℂ) • τ.matrix := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, show ∑ x, w x = 1 from sum_flaggedWeight p n,
      Complex.ofReal_one, one_smul]
  have havg : ε = ∑ x, w x * ε := by rw [← Finset.sum_mul, sum_flaggedWeight, one_mul]
  change traceNorm (G.map _ - τ.matrix) ≤ _
  rw [reliabilityString_average, map_sum, hτ, ← Finset.sum_sub_distrib]
  refine (traceNorm_sum_le_sum_traceNorm _ _).trans ?_
  rw [havg, flaggedTailWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hw := flaggedWeight_nonneg p x
  rw [map_smul, ← smul_sub, traceNorm_real_smul_eq hw]
  change w x * (G.applyState (reliabilityString σ χ n x)).traceNormDistance τ ≤ _
  by_cases hx : capacity < bellFlagCount x
  · rw [ite_eq_left hx, mul_comm (2 : ℝ)]
    exact (mul_le_mul_of_nonneg_left (State.traceNormDistance_le_two _ _) hw).trans
      (le_add_of_nonneg_left (mul_nonneg hw hε))
  rw [ite_eq_right hx, mul_zero, add_zero]
  exact mul_le_mul_of_nonneg_left (he x (le_of_not_gt hx)) hw

/-- The matrix support promise is verified branch by branch. -/
theorem SparseReadoutAt.repair {P : CMatrix (a × b)} {n capacity B : ℕ} {ε : ℝ}
    (h : SparseReadoutAt P n capacity B ε) (hε : 0 ≤ ε) (σ χ : State (a × b))
    (hσ : P * σ.matrix = σ.matrix) (hχ : P * χ.matrix = 0) (p : unitInterval) :
    ConversionStep (B + capacity * repairTeleportationCost a b)
      (ε + 2 * flaggedTailWeight p n capacity)
      ((convexMix p p.2.1 p.2.2 σ χ).tensorPowerBipartite n) (σ.tensorPowerBipartite n) := by
  choose F hF he using sparse_repair_post σ χ n capacity
  obtain ⟨G,hG,hg⟩ := h _ F hF
  refine ⟨G,hG,sparse_average σ χ p n capacity G hε ?_⟩
  intro x hx
  have hs : repairPattern P x * (reliabilityString σ χ n x).matrix =
      (reliabilityString σ χ n x).matrix := by
    rw [repairPattern_string σ χ P hσ hχ, ite_eq_left rfl]
  exact (conversion_triangle _ ((F x).applyState (reliabilityString σ χ n x)) _).trans
    ((add_le_add (hg x hx _ hs) (he x hx)).trans_eq (add_zero _))

end
end Decoupling.LOCC
