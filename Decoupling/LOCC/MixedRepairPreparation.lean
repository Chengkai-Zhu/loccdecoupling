import Decoupling.LOCC.BellComposition

/-!
# Preparing the missing copies in the repair protocol

The input of the preparation tree consists of Bell pairs only. Its local
dummy registers are freshly prepared, so it can be run beside arbitrary data.
-/

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] {k : ℕ}

/-- Compressed teleportation with no data input. All Bell pairs are supplied
at the root and no branch has any additional cost. -/
theorem exists_bellPreparation_of_schmidtNumber (σ : State (c × d))
    (h : schmidtNumber σ ≤ 2 ^ k) :
    ∃ P : MultiRoundLOCC (BellHalf k) (BellHalf k) c d, P.maxBellCost = 0 ∧
      P.realization.applyState (bellResource k) = σ := by
  obtain ⟨P, hp, he⟩ := exists_compressedTeleportationProtocol_zeroCost k σ h
  let D : MultiRoundLOCC (BellHalf 0) (BellHalf 0) c d :=
    .terminal (Channel.replacer σ.marginalA) (Channel.replacer σ.marginalB)
  let τ := D.realization.applyState (bellResource 0)
  let e : BellHalf k ≃ BellHalf 0 × BellHalf k :=
    (Equiv.prodPUnit (BellHalf k)).symm.trans (Equiv.prodComm _ _)
  let T : MultiRoundLOCC (BellHalf k) (BellHalf k) (BellHalf 0 × BellHalf k)
      (BellHalf 0 × BellHalf k) := .terminal (Channel.reindex e) (Channel.reindex e)
  let W := D.withIdle (BellHalf k) (BellHalf k)
  refine ⟨(T.seq' W).seq' P, ?_, ?_⟩
  · have ht : T.maxBellCost = 0 := rfl
    have hw : W.maxBellCost = 0 := D.withIdle_maxBellCost _ _
    have h₁ := T.seq'_maxBellCost_le W
    have h₂ := (T.seq' W).seq'_maxBellCost_le P
    omega
  have ht : T.realization.map (bellResource k).matrix =
      localPair (bellResource 0).matrix (bellResource k).matrix := by
    change ((Channel.reindex e).prod (Channel.reindex e)).map _ = _
    rw [reindex_prod_eq_prodCongr]
    ext i j
    rw [reindex_map_apply]
    change _ = 1 * (bellResource k).matrix (i.1.2, i.2.2) (j.1.2, j.2.2)
    rw [one_mul]
    rfl
  have hw : localPair τ.matrix (bellResource k).matrix = (appendBellResource k).map τ.matrix := by
    ext i j
    rw [appendBellResource_apply]
    rfl
  apply State.ext
  change ((T.seq' W).seq' P).realization.map (bellResource k).matrix = _
  rw [MultiRoundLOCC.seq'_realization_map, LinearMap.comp_apply,
    MultiRoundLOCC.seq'_realization_map, LinearMap.comp_apply, ht]
  unfold W
  rw [MultiRoundLOCC.withIdle_localPair]
  change P.realization.map (localPair τ.matrix (bellResource k).matrix) = _
  rw [hw]
  change ((effectiveChannel k P).applyState τ).matrix = _
  rw [he, Channel.replacer_applyState]

/-- The paper's smaller-dimension ceiling suffices for either orientation. -/
theorem schmidtNumber_le_repair_budget (σ : State (c × d)) (s : ℕ) :
    schmidtNumber (σ.tensorPowerBipartite s) ≤ 2 ^ (s * repairTeleportationCost c d) := by
  let n := Nat.min (Fintype.card c) (Fintype.card d)
  have hn : n ≤ 2 ^ repairTeleportationCost c d := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]
      exact Nat.zero_le _
    have hl : Real.logb 2 n ≤ (repairTeleportationCost c d : ℝ) := Nat.le_ceil _
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < n),
      Real.rpow_natCast] at hl
    exact_mod_cast hl
  rw [Nat.mul_comm, pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left hn s)
  apply schmidtNumber_le_of_schmidtClass
  obtain ⟨m, p, v, hp, _, hv⟩ := schmidtNumber_spec (σ.tensorPowerBipartite s)
  refine ⟨m, p, v, hp, fun i ↦ ?_, hv⟩
  have h₁ := schmidtRank_le_card_left (v i)
  have h₂ := schmidtRank_le_card_right (v i)
  rw [tensorPower_card] at h₁ h₂
  unfold n
  rcases le_total (Fintype.card c) (Fintype.card d) with h | h
  · simpa [Nat.min_eq_left h] using h₁
  · simpa [Nat.min_eq_right h] using h₂

end
end Decoupling.LOCC
