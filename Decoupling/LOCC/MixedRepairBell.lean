import Decoupling.LOCC.MixedRepairLimit

/-!
# Bell inputs and worst-case preparation

A Bell-source conversion can discard arbitrary data, and a worst-case
preparation may be run on a fixed pair of locally prepared registers.
-/

open scoped Topology ENNReal
open Filter QIT

namespace Decoupling.LOCC
noncomputable section

variable {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  {k : ℕ} {σ : State (c × d)}

/-- Discard unknown data and run a Bell-source tree. This gives a uniform
preparation bound with the same number of physical Bell pairs. -/
theorem ConversionStep.bellPreparation {ε : ℝ}
    (h : ConversionStep 0 ε (bellResource k) σ) :
    ∃ Q : MultiRoundLOCC (c × BellHalf k) (d × BellHalf k) c d,
      Q.maxBellCost = 0 ∧ preparationError k Q σ ≤ ε := by
  obtain ⟨F, ⟨P, hp, he⟩, hf⟩ := h
  let D : MultiRoundLOCC c d (BellHalf 0) (BellHalf 0) :=
    .terminal (Channel.traceToUnit c) (Channel.traceToUnit d)
  let W := D.withIdle (BellHalf k) (BellHalf k)
  let e := Equiv.prodComm (BellHalf 0) (BellHalf k)
  let T : MultiRoundLOCC (BellHalf 0 × BellHalf k) (BellHalf 0 × BellHalf k)
      (BellHalf k × BellHalf 0) (BellHalf k × BellHalf 0) :=
    .terminal (Channel.reindex e) (Channel.reindex e)
  let Q := (W.seq' T).seq' P
  refine ⟨Q, ?_, preparationError_le_of_forall _ _ _
    ((State.traceNormDistance_nonneg _ _).trans hf) (fun τ ↦ ?_)⟩
  · have hw : W.maxBellCost = 0 := D.withIdle_maxBellCost _ _
    have ht : T.maxBellCost = 0 := rfl
    have h₁ := W.seq'_maxBellCost_le T
    have h₂ := (W.seq' T).seq'_maxBellCost_le P
    unfold Q
    omega
  have hd : D.realization.map τ.matrix = (bellResource 0).matrix := by
    let ξ : State (PUnit.{1} × PUnit.{1}) := D.realization.applyState τ
    change ξ.matrix = _
    ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    change ξ.matrix default default = 1
    simpa [Matrix.trace, Fintype.sum_prod_type] using ξ.trace_eq_one
  have hw : (appendBellResource k).map τ.matrix = localPair τ.matrix (bellResource k).matrix := by
    ext i j
    rw [appendBellResource_apply]
    rfl
  have ht : T.realization.map (localPair (bellResource 0).matrix (bellResource k).matrix) =
      (appendBellResource 0).map (bellResource k).matrix := by
    change ((Channel.reindex e).prod (Channel.reindex e)).map _ = _
    rw [reindex_prod_eq_prodCongr]
    ext i j
    rw [reindex_map_apply, appendBellResource_apply]
    exact mul_comm _ _
  have hQ : (effectiveChannel k Q).applyState τ = F.applyState (bellResource k) := by
    apply State.ext
    change Q.realization.map ((appendBellResource k).map τ.matrix) = _
    unfold Q W
    rw [MultiRoundLOCC.seq'_realization_map, LinearMap.comp_apply,
      MultiRoundLOCC.seq'_realization_map, LinearMap.comp_apply, hw,
      MultiRoundLOCC.withIdle_localPair, hd, ht, he]
    rfl
  unfold preparationErrorAt
  rw [hQ]
  exact hf

/-- A worst-case preparation tree supplies a conversion from Bell pairs
alone. Its dummy data are prepared using two local channels. -/
theorem exists_mixedBell_conversion (σ : State (c × d))
    (P : MultiRoundLOCC (c × BellHalf k) (d × BellHalf k) c d) :
    ∃ τ : State (c × d), ConversionStep 0 0 (bellResource k) ((effectiveChannel k P).applyState τ) := by
  let A := Channel.replacer (a := BellHalf 0) σ.marginalA
  let B := Channel.replacer (a := BellHalf 0) σ.marginalB
  let τ := (A.prod B).applyState (bellResource 0)
  have hd : ConversionStep 0 0 (bellResource 0) τ :=
    ⟨_, BellRealizable.localChannels A B, by change τ.traceNormDistance τ ≤ 0; simp⟩
  have hp : ConversionStep k 0 τ ((effectiveChannel k P).applyState τ) :=
    ⟨_, protocolEffectiveChannel_realizable P, by
      change ((effectiveChannel k P).applyState τ).traceNormDistance
        ((effectiveChannel k P).applyState τ) ≤ 0
      simp⟩
  have hi : ConversionStep 0 0 (bellResource k) (bipartiteProd τ (bellResource k)) :=
    ConversionStep.before _ _ (mixedRepair_split phi2State k 0)
      ((hd.idleLeft (bellResource k)).after _ _ (bipartiteProd_exch _ _))
  exact ⟨τ, by simpa using hi.trans hp.consumeBell⟩

/-- For an achievable marginal preparation rate strictly below `1/r`, use
`⌊n/r⌋` Bell inputs for `n` outputs. The source length then diverges even
when the sequence of preparation budgets stays bounded. -/
theorem achievable_marginal_of_cost_lt_inv {r : ℝ} (hr : 0 < r)
    (hc : marginalPreparationCost σ < (ENNReal.ofReal r)⁻¹) :
    achievableMarginalConversionRate phi2State σ (ENNReal.ofReal r) := by
  obtain ⟨u, hu, hur⟩ := sInf_lt_iff.mp hc
  obtain ⟨B, P, he, hb⟩ := (show achievableMarginalPrepRate σ u from hu)
  let m (n : ℕ) := ⌊r⁻¹ * (n : ℝ)⌋₊
  choose τ hτ using fun n ↦ exists_mixedBell_conversion (σ.tensorPowerBipartite n) (P n)
  choose T _ hT using fun n ↦ (hτ n).fitSource (ρ := phi2State) (m := B n) (n := m n)
  refine ⟨m, id, T, tendsto_nat_floor_mul_atTop _ (inv_pos.mpr hr), ?_, ?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ marginalError_nonneg _ _) ?_ he
    filter_upwards [hb] with n hn
    have hfit : B n ≤ m n := by
      apply Nat.le_floor
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ENNReal.ofReal_mul (inv_pos.mpr hr).le, ENNReal.ofReal_inv_of_pos hr,
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      exact hn.trans (mul_le_mul_of_nonneg_right hur.le zero_le)
    have hzero := hT n hfit
    unfold State.traceNormDistance QIT.traceNormDistance at hzero
    have heq := State.ext (sub_eq_zero.mp ((traceNorm_eq_zero_iff _).mp
      (le_antisymm hzero (traceNorm_nonneg _))))
    unfold conversionMarginalError
    rw [heq]
    exact le_csSup ⟨2, by rintro e ⟨ξ, rfl⟩; exact marginalError_le_two σ _⟩ ⟨τ n, rfl⟩
  · filter_upwards with n
    have hm : (m n : ℝ) ≤ r⁻¹ * (n : ℝ) := Nat.floor_le (by positivity)
    have h := ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hm hr.le).trans_eq (mul_inv_cancel_left₀ hr.ne' _))
    rw [ENNReal.ofReal_mul hr.le, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at h
    exact h

/-- Unconditional direction of the marginal reciprocal identification. -/
theorem inv_marginalPreparationCost_le_rate (σ : State (c × d)) :
    (marginalPreparationCost σ)⁻¹ ≤ conversionRateMarginal phi2State σ := by
  by_contra! hlt
  obtain ⟨r, _, hr, hs⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have h := achievable_marginal_of_cost_lt_inv (ENNReal.ofReal_pos.mp (zero_le.trans_lt hr))
    (ENNReal.lt_inv_iff_lt_inv.mp hs)
  exact hr.not_ge (le_sSup h)

end
end Decoupling.LOCC
