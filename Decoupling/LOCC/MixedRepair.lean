import Decoupling.LOCC.MixedRepairPreparation
import Decoupling.LOCC.ConversionPhysical

/-!
# Physical LOCC correction to a fixed mixed target

The only conversion input is the fixed-length Schmitt–Sutter hypothesis.
For any input the finite error remainder is the error on the prescribed
Schmitt–Sutter input, independently of the state being repaired.
-/

open scoped Topology
open Filter QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

/-- Append fresh copies by compressed teleportation on a separate register.
The original pairs need not be independent or identically distributed. -/
theorem exists_appendCopies_realizable (σ : State (c × d)) (M s : ℕ) :
    ∃ A : Channel (TensorPower c M × TensorPower d M)
        (TensorPower c (M+s) × TensorPower d (M+s)),
      BellRealizable (s * repairTeleportationCost c d) A ∧
      ∀ τ, A.applyState τ =
        (τ.prod (σ.tensorPowerBipartite s)).reindex (pairAppendEquiv c d M s) := by
  let k := s * repairTeleportationCost c d
  obtain ⟨T, _, hT⟩ := exists_bellPreparation_of_schmidtNumber _
    (schmidtNumber_le_repair_budget σ s)
  let f (x : Type) [Fintype x] [DecidableEq x] :=
    (Equiv.prodComm (TensorPower x s) (TensorPower x M)).trans
      (TensorPower.takeDropEquiv x M s).symm
  let P := (T.withIdle (TensorPower c M) (TensorPower d M)).reindex
    (Equiv.prodComm (TensorPower c M) (BellHalf k))
    (Equiv.prodComm (TensorPower d M) (BellHalf k)) (f c) (f d)
  refine ⟨_, protocolEffectiveChannel_realizable P, fun τ ↦ ?_⟩
  have hi :
      (Channel.reindex (Equiv.prodCongr (Equiv.prodComm (TensorPower c M) (BellHalf k))
        (Equiv.prodComm (TensorPower d M) (BellHalf k)))).map
        ((appendBellResource k).map τ.matrix) = localPair (bellResource k).matrix τ.matrix := by
    ext i j
    rw [reindex_map_apply, appendBellResource_apply]
    exact mul_comm _ _
  have ht : T.realization.map (bellResource k).matrix = (σ.tensorPowerBipartite s).matrix :=
    congrArg State.matrix hT
  apply State.ext
  change P.realization.map ((appendBellResource k).map τ.matrix) = _
  unfold P
  rw [MultiRoundLOCC.reindex_realization_map, LinearMap.comp_apply, LinearMap.comp_apply,
    hi, MultiRoundLOCC.withIdle_localPair, ht]
  ext i j
  rw [reindex_map_apply, State.reindex_matrix, Matrix.submatrix_apply,
    pairAppendEquiv_symm_apply, pairAppendEquiv_symm_apply]
  exact mul_comm _ _

/-- The copy count can be given by any proof of an equality. This avoids
charging a separate operation when reassembling the final target. -/
theorem exists_repair_padding (σ : State (c × d)) {M s n : ℕ} (h : M + s = n) :
    ∃ A : Channel (TensorPower c M × TensorPower d M)
        (TensorPower c n × TensorPower d n),
      BellRealizable (s * repairTeleportationCost c d) A ∧
      A.applyState (σ.tensorPowerBipartite M) = σ.tensorPowerBipartite n := by
  subst n
  obtain ⟨A, hA, he⟩ := exists_appendCopies_realizable σ M s
  exact ⟨A, hA, (he _).trans (tensorPowerBipartite_prod_reindex_pairAppend σ M s)⟩

/-- The channel, physical supply, and uniform error sequence are coupled. -/
def MixedRepair (μ σ : State (c × d)) (κ : ℝ) : Prop :=
  ∃ (B : ℕ → ℕ)
    (A : ∀ M : ℕ, Channel (TensorPower c M × TensorPower d M)
      (TensorPower c M × TensorPower d M)) (ε : ℕ → ℝ),
    (∀ M, BellRealizable (B M) (A M)) ∧
    Tendsto (fun M ↦ ((B M : ℝ) - M * κ) / M) atTop (𝓝 0) ∧
    Tendsto ε atTop (𝓝 0) ∧
    ∀ M ν, ((A M).applyState ν).traceNormDistance (σ.tensorPowerBipartite M) ≤
      ν.traceNormDistance (μ.tensorPowerBipartite M) + ε M

/-- No correction is needed at zero mismatch. -/
theorem mixedRepair_self (σ : State (c × d)) : MixedRepair σ σ 0 := by
  refine ⟨fun _ ↦ 0, fun _ ↦ effectiveChannel 0 (identityProtocol 0), fun _ ↦ 0,
    fun _ ↦ BellRealizable.effective _ le_rfl, ?_, tendsto_const_nhds, ?_⟩
  · simp only [Nat.cast_zero, mul_zero, sub_zero, zero_div]
    exact tendsto_const_nhds
  · intro M ν
    rw [identityProtocol_effectiveChannel_applyState, add_zero]

/-- The exact repair overhead at length `M`, even when the residual output
of the supplied conversion tree has length zero. -/
theorem exists_mixedRepair_finite (μ σ : State (c × d)) (M k : ℕ)
    (P : MultiRoundLOCC (TensorPower c (M + repairBlockSize M + 1) × BellHalf k)
      (TensorPower d (M + repairBlockSize M + 1) × BellHalf k)
      (TensorPower c (M - repairBlockSize M)) (TensorPower d (M - repairBlockSize M))) :
    ∃ A : Channel (TensorPower c M × TensorPower d M) (TensorPower c M × TensorPower d M),
      BellRealizable (k + (2 * repairBlockSize M + 1) * repairTeleportationCost c d) A ∧
      ∀ ν, (A.applyState ν).traceNormDistance (σ.tensorPowerBipartite M) ≤
        ν.traceNormDistance (μ.tensorPowerBipartite M) +
          ((protocolEffectiveChannel k P).applyState
            (μ.tensorPowerBipartite (M + repairBlockSize M + 1))).traceNormDistance
              (σ.tensorPowerBipartite (M - repairBlockSize M)) := by
  let a := repairBlockSize M
  let L := repairTeleportationCost c d
  obtain ⟨F, hF, hμ⟩ := exists_repair_padding μ (M := M) (s := a+1) rfl
  obtain ⟨G, hG, hσ⟩ := exists_repair_padding σ (Nat.sub_add_cancel (repairBlockSize_le_self M))
  let S := protocolEffectiveChannel k P
  let A := G.comp (S.comp F)
  refine ⟨A, ?_, fun ν ↦ ?_⟩
  · rw [show k + (2 * a + 1) * L = (a+1) * L + k + a * L by ring]
    exact (hF.thenChannel (protocolEffectiveChannel_realizable P)).thenChannel hG
  refine (repair_error_bound_of_channels (fun _ ↦ A) (fun _ ↦ μ.tensorPowerBipartite M)
    (fun _ ↦ ν) (fun _ ↦ σ.tensorPowerBipartite M) M).trans (add_le_add le_rfl ?_)
  unfold A
  rw [Channel.applyState_comp, Channel.applyState_comp, hμ]
  have h := Channel.normalizedTraceDistance_applyState_le G
    (S.applyState (μ.tensorPowerBipartite (M + a + 1))) (σ.tensorPowerBipartite (M - a))
  rw [hσ] at h
  exact le_of_mul_le_mul_left h (by norm_num : (0 : ℝ) < 1 / 2)

/-- The fixed-length conversion hypothesis suffices for a genuine protocol
with output length exactly `M` and a remainder uniform in the input state. -/
theorem mixedRepair_of_schmittSutter (μ σ : State (c × d)) (κ : ℝ)
    (h : SchmittSutterLemma21 μ σ κ) : MixedRepair μ σ κ := by
  obtain ⟨k, P, hk, herr⟩ := h
  choose A hA he using fun M ↦ exists_mixedRepair_finite μ σ M (k M) (P M)
  refine ⟨fun M ↦ k M + (2 * repairBlockSize M + 1) * repairTeleportationCost c d,
    A, _, hA, ?_, ?_, he⟩
  · refine (repair_cost_rem_ceiling (c := (repairTeleportationCost c d : ℝ)) hk).congr' ?_
    filter_upwards with M
    push_cast
    ring
  · exact herr

/-- Extract a single sequence of adaptive trees, independent of the input
states and of the tolerance in the eventual estimate. -/
theorem MixedRepair.protocols {μ σ : State (c × d)} {κ : ℝ} (h : MixedRepair μ σ κ) :
    ∃ (B : ℕ → ℕ) (P : ∀ M : ℕ, MultiRoundLOCC (TensorPower c M × BellHalf (B M))
      (TensorPower d M × BellHalf (B M)) (TensorPower c M) (TensorPower d M)),
      (∀ M, (P M).maxBellCost ≤ B M) ∧
      Tendsto (fun M ↦ ((B M : ℝ) - M * κ) / M) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop, ∀ ν,
        ((effectiveChannel (B M) (P M)).applyState ν).traceNormDistance
          (σ.tensorPowerBipartite M) ≤ ν.traceNormDistance (μ.tensorPowerBipartite M) + ε := by
  obtain ⟨B, A, δ, hA, hB, hδ, he⟩ := h
  choose P hp hP using fun M ↦ (hA M).protocol le_rfl
  refine ⟨B, P, hp, hB, fun ε hε ↦ ?_⟩
  filter_upwards [hδ.eventually (Iio_mem_nhds hε)] with M hM
  intro ν
  rw [hP]
  exact (he M ν).trans (add_le_add le_rfl (le_of_lt hM))

/-- Zero normalized distance is handled without invoking conversion. -/
theorem mixedRepair_of_distance_zero {μ σ : State (c × d)}
    (h : μ.normalizedTraceDistance σ = 0) : MixedRepair μ σ 0 := by
  change (1 / 2 : ℝ) * traceNorm (μ.matrix - σ.matrix) = 0 at h
  have he := (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hμ : μ = σ := State.ext (sub_eq_zero.mp ((traceNorm_eq_zero_iff _).mp he))
  rw [hμ]
  exact mixedRepair_self σ

end
end Decoupling.LOCC
