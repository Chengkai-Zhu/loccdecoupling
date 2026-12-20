import Decoupling.LOCC.RepairSparse

/-!
# Average readout on one prescribed IID input

A finite readout test compares two averaged outputs after a classical
continuation. Its channel may depend on the one-copy input. The hypothesis
does not require the protocol to approximate any particular branch.
-/

open QIT Matrix Filter
open scoped Topology ComplexOrder MatrixOrder

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Ideal joint measurement, followed by the chosen channel for each
classical outcome. Each branch matrix includes its own probability. -/
def iidContinuation (P : CMatrix (a × b)) (ω : State (a × b)) (n : ℕ)
    (F : (Fin n → Fin 2) → Channel
      (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n)) :
    CMatrix (TensorPower a n × TensorPower b n) :=
  ∑ x, (F x).map (repairPattern P x * (ω.tensorPowerBipartite n).matrix * repairPattern P x)

/-- The input is fixed before the finite-block channels are chosen. -/
def IIDReadoutAt (P : CMatrix (a × b)) (ω : State (a × b)) (n B : ℕ) (ε : ℝ) : Prop :=
  ∀ (k : ℕ) (F : (Fin n → Fin 2) → Channel
      (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n)),
    (∀ x, BellRealizable k (F x)) →
    ∃ G : Channel (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n),
      BellRealizable (B+k) G ∧
      traceNorm (G.map (ω.tensorPowerBipartite n).matrix - iidContinuation P ω n F) ≤ ε

/-- Physical IID readout hypothesis with a separate Bell budget for the
continuation. The density threshold is chosen after the readout rate.
Both the budget and error sequences may depend on the one-copy input. -/
def GroverIIDReadout (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] : Prop :=
  ∀ P : CMatrix (a × b), P.IsHermitian → P * P = P →
    ∀ g : ℝ, 0 < g → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/16 ∧
      ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < δ →
        ∀ ω : State (a × b), ((1-P) * ω.matrix).trace.re ≤ (p:ℝ) →
          ∃ (B : ℕ → ℕ) (ε : ℕ → ℝ),
            Tendsto (fun n ↦ ((B n : ℝ) - n * g) / n) atTop (𝓝 0) ∧
            Tendsto ε atTop (𝓝 0) ∧ ∀ n, IIDReadoutAt P ω n (B n) (ε n)

/-- For orthogonal components the single-copy failure probability is
exactly the mixing weight, including at the endpoints. -/
theorem iid_bad_probability (P : CMatrix (a × b)) (σ χ : State (a × b))
    (hσ : P * σ.matrix = σ.matrix) (hχ : P * χ.matrix = 0) (p : unitInterval) :
    ((1-P) * (convexMix p p.2.1 p.2.2 σ χ).matrix).trace.re = (p:ℝ) := by
  simp only [convexMix, Matrix.mul_add, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
    hσ, hχ, sub_self, sub_zero, smul_zero, zero_add, Matrix.trace_smul, smul_eq_mul,
    χ.trace_eq_one, mul_one, Complex.ofReal_re]

/-- Evaluation of the ideal continuation on a binary mixture. -/
theorem iidContinuation_mix (P : CMatrix (a × b)) (hp : P.IsHermitian)
    (σ χ : State (a × b)) (hσ : P * σ.matrix = σ.matrix) (hχ : P * χ.matrix = 0)
    (p : unitInterval) (n : ℕ) (F : (Fin n → Fin 2) → Channel
      (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n)) :
    iidContinuation P (convexMix p p.2.1 p.2.2 σ χ) n F =
      ∑ x, (flaggedWeight p x : ℂ) • (F x).map (reliabilityString σ χ n x).matrix := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h := repairPattern_branch σ χ P hp hσ hχ p x
  rw [repairPattern_star P hp] at h
  rw [h, map_smul]

/-- The ideal average incurs an error only on the overflow event. -/
theorem iidContinuation_tail (P : CMatrix (a × b)) (hp : P.IsHermitian)
    (σ χ : State (a × b)) (hσ : P * σ.matrix = σ.matrix) (hχ : P * χ.matrix = 0)
    (p : unitInterval) (n capacity : ℕ) (F : (Fin n → Fin 2) → Channel
      (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n))
    (he : ∀ x : Fin n → Fin 2, bellFlagCount x ≤ capacity →
      ((F x).applyState (reliabilityString σ χ n x)).traceNormDistance
        (σ.tensorPowerBipartite n) ≤ 0) :
    traceNorm (iidContinuation P (convexMix p p.2.1 p.2.2 σ χ) n F -
      (σ.tensorPowerBipartite n).matrix) ≤ 2 * flaggedTailWeight p n capacity := by
  let τ := σ.tensorPowerBipartite n
  have hτ : τ.matrix = ∑ x : Fin n → Fin 2, (flaggedWeight p x : ℂ) • τ.matrix := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, sum_flaggedWeight, Complex.ofReal_one, one_smul]
  rw [iidContinuation_mix P hp σ χ hσ hχ, hτ, ← Finset.sum_sub_distrib,
    flaggedTailWeight, Finset.mul_sum]
  refine (traceNorm_sum_le_sum_traceNorm _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  have hw := flaggedWeight_nonneg p x
  rw [← smul_sub, traceNorm_real_smul_eq hw]
  change flaggedWeight p x * ((F x).applyState (reliabilityString σ χ n x)).traceNormDistance τ ≤ _
  by_cases hx : capacity < bellFlagCount x
  · rw [ite_eq_left hx, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (State.traceNormDistance_le_two _ _) hw
  rw [ite_eq_right hx, mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos hw (he x (le_of_not_gt hx))

/-- One use of average readout suffices. There is no division by a small
pattern probability and no uniform branch estimate is invoked. -/
theorem IIDReadoutAt.repair (P : CMatrix (a × b)) (hp : P.IsHermitian)
    (σ χ : State (a × b)) (hσ : P * σ.matrix = σ.matrix) (hχ : P * χ.matrix = 0)
    (p : unitInterval) {n B : ℕ} {ε : ℝ}
    (h : IIDReadoutAt P (convexMix p p.2.1 p.2.2 σ χ) n B ε) (capacity : ℕ) :
    ConversionStep (B + capacity * repairTeleportationCost a b)
      (ε + 2 * flaggedTailWeight p n capacity)
      ((convexMix p p.2.1 p.2.2 σ χ).tensorPowerBipartite n) (σ.tensorPowerBipartite n) := by
  choose F hF he using sparse_repair_post σ χ n capacity
  obtain ⟨G,hG,hg⟩ := h _ F hF
  refine ⟨G,hG,?_⟩
  have hi := iidContinuation_tail P hp σ χ hσ hχ p n capacity F he
  exact (by simpa only [sub_add_sub_cancel] using
    (traceNorm_add_le _ _).trans (add_le_add hg hi) :
      traceNorm (G.map ((convexMix p p.2.1 p.2.2 σ χ).tensorPowerBipartite n).matrix -
        (σ.tensorPowerBipartite n).matrix) ≤ _)

end
end Decoupling.LOCC
