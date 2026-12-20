import Decoupling.LOCC.ConversionDistillation
import Decoupling.LOCC.ResourceComposition

/-!
# Discarding excess distilled Bell pairs

For the fixed-block conversion schedule of `sm:eq:convert-rate`, the distillation
yield need only dominate the resource demand eventually. We implement local
disposal of surplus pairs, and obtain trees of the exact target *output type*
at every length with vanishing global trace norm error. No finite-length
zero-error distillation is assumed.
-/

open scoped ENNReal Topology
open Filter QIT

namespace Decoupling.LOCC
noncomputable section

/-- Split the first `q` pairs from the remaining `t`, then trace out the latter
in each laboratory. No measurements or communication are required. -/
def discardSurplus (q t : ℕ) :
    MultiRoundLOCC (BellHalf (q + t)) (BellHalf (q + t)) (BellHalf q) (BellHalf q) :=
  let e := TensorPower.takeDropEquiv (Fin 2) q t
  (identityProtocol (a := BellHalf q) (b := BellHalf q) t).reindex e e
    (Equiv.refl _) (Equiv.refl _)

theorem discardSurplus_cost (q t : ℕ) : (discardSurplus q t).maxBellCost = 0 := by
  rw [discardSurplus, MultiRoundLOCC.reindex_maxBellCost]
  rfl

/-- The local disposal channel sends the exact tensor product to the required prefix. -/
theorem discardSurplus_bellResource (q t : ℕ) :
    (discardSurplus q t).realization.applyState (bellResource (q + t)) = bellResource q := by
  have he : localPair (bellResource q).matrix (bellResource t).matrix =
      (appendBellResource t).map (bellResource q).matrix := by
    ext i j
    rw [appendBellResource_apply]
    rfl
  apply State.ext
  change (discardSurplus q t).realization.map (bellResource (q + t)).matrix = _
  rw [discardSurplus, MultiRoundLOCC.reindex_realization_map, LinearMap.comp_apply,
    LinearMap.comp_apply, splitBellResource, he]
  ext i j
  rw [reindex_map_apply]
  exact congrFun (congrFun (congrArg State.matrix
    (identityProtocol_effectiveChannel_applyState t (bellResource q))) i) j

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A fixed selection of output pairs works for every source input. Neither the
external budget nor the pathwise cost increases. -/
theorem exists_trimmed_distillation {budget q y : ℕ} (h : q ≤ y)
    (P : MultiRoundLOCC (a × BellHalf budget) (b × BellHalf budget) (BellHalf y) (BellHalf y)) :
    ∃ Q : MultiRoundLOCC (a × BellHalf budget) (b × BellHalf budget) (BellHalf q) (BellHalf q),
      Q.maxBellCost ≤ P.maxBellCost ∧
      ∀ ρ : State (a × b), distillError budget q Q ρ ≤ distillError budget y P ρ := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨P.seq' (discardSurplus q t), ?_, fun ρ ↦ ?_⟩
  · simpa only [discardSurplus_cost, Nat.add_zero] using P.seq'_maxBellCost_le (discardSurplus q t)
  let σ := (distillChannel budget (q + t) P).applyState ρ
  have he : (distillChannel budget q (P.seq' (discardSurplus q t))).applyState ρ =
      (discardSurplus q t).realization.applyState σ := by
    rw [distillChannel_applyState]
    apply State.ext
    change (P.seq' (discardSurplus q t)).realization.map _ = _
    rw [MultiRoundLOCC.seq'_realization_map]
    rfl
  have hc := Channel.normalizedTraceDistance_applyState_le
    (discardSurplus q t).realization σ (bellResource (q + t))
  rw [discardSurplus_bellResource] at hc
  unfold State.normalizedTraceDistance QIT.normalizedTraceDistance QIT.traceNormDistance at hc
  unfold distillError
  rw [he]
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 2)).mp hc

/-- Provide an output register of the requested length even on a finite initial
segment where the available yield may be insufficient. On that segment the
parties prepare a product state. -/
private theorem exists_output {budget y : ℕ} (q : ℕ)
    (P : MultiRoundLOCC (a × BellHalf budget) (b × BellHalf budget) (BellHalf y) (BellHalf y)) :
    ∃ Q : MultiRoundLOCC (a × BellHalf budget) (b × BellHalf budget) (BellHalf q) (BellHalf q),
      Q.maxBellCost ≤ P.maxBellCost ∧
      (q ≤ y → ∀ ρ : State (a × b), distillError budget q Q ρ ≤ distillError budget y P ρ) := by
  by_cases h : q ≤ y
  · obtain ⟨Q, hc, he⟩ := exists_trimmed_distillation h P
    exact ⟨Q, hc, fun _ ↦ he⟩
  · exact ⟨.terminal (Channel.replacer (State.maximallyMixed (BellHalf q)))
      (Channel.replacer (State.maximallyMixed (BellHalf q))), Nat.zero_le _, fun he ↦ (h he).elim⟩

/-- For every sufficiently large length the schedule fits, and the output has
exactly the requested number of Bell registers at *all* lengths. The error on
these registers tends to zero jointly, with no initial Bell supply. -/
theorem exists_conversion_schedule_exact (ρ : State (a × b)) {m q : ℕ} (hm : 0 < m)
    {d κ r : ℝ} (hd : 0 < d) (hED : ENNReal.ofReal d < distillableEntanglement ρ)
    (hκ : 0 ≤ κ) (hr : 0 < r) (hrate : r < q / ((m : ℝ) + q * κ / d))
    (B : ℕ → ℕ) (hB : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, (B N : ℝ) ≤ (q * κ + ε) * N) :
    ∃ (N : ℕ → ℕ) (P : ∀ l : ℕ, MultiRoundLOCC
        (TensorPower a (distillLength B d (N l)) × BellHalf 0)
        (TensorPower b (distillLength B d (N l)) × BellHalf 0)
        (BellHalf (B (N l))) (BellHalf (B (N l)))),
      Tendsto N atTop atTop ∧
      Tendsto (fun l ↦ distillError 0 (B (N l)) (P l)
        (ρ.tensorPowerBipartite (distillLength B d (N l)))) atTop (𝓝 0) ∧
      ∀ᶠ l in atTop, conversionInputs m B d (N l) ≤ l ∧ r * l ≤ ((q * N l : ℕ) : ℝ) := by
  obtain ⟨N, y, P, hN, herr, hfit⟩ :=
    exists_conversion_schedule ρ hm hd hED hκ hr hrate B hB
  choose Q _ hQ using fun l ↦ exists_output (B (N l)) (P l)
  refine ⟨N, Q, hN, squeeze_zero' ?_ ?_ herr, ?_⟩
  · exact Eventually.of_forall fun _ ↦ distillError_nonneg _ _ _ _
  · filter_upwards [hfit] with l hl
    exact hQ l hl.2.1 _
  · filter_upwards [hfit] with l hl
    exact ⟨hl.1, hl.2.2⟩

end
end Decoupling.LOCC
