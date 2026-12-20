import Decoupling.LOCC.MixedRepairBell
import Decoupling.LOCC.ConversionAppend

/-!
# Tiling finite marginal preparation blocks

Repeat a marginal block without adding its marginal error, and teleport
the short final block exactly. The output length is prescribed in advance.
-/

open scoped Topology ENNReal
open Filter QIT

namespace Decoupling.LOCC
noncomputable section

variable {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

/-- A joint output prepared exactly from Bell pairs with a bound on each
marginal. It need not be a product state. -/
def MixedMarginalBlock (σ : State (c × d)) (m q : ℕ) (ε : ℝ) : Prop :=
  ∃ ξ : State (TensorPower c q × TensorPower d q),
    ConversionStep 0 0 (bellResource m) ξ ∧ marginalError σ ξ ≤ ε

variable {σ : State (c × d)} {m m' q q' : ℕ} {ε : ℝ}

theorem MixedMarginalBlock.of_protocol
    (P : MultiRoundLOCC (BellHalf m × BellHalf 0) (BellHalf m × BellHalf 0)
      (TensorPower c q) (TensorPower d q))
    (he : conversionMarginalError phi2State σ P ≤ ε) :
    MixedMarginalBlock σ m q ε := by
  let ξ := (protocolEffectiveChannel 0 P).applyState (bellResource m)
  exact ⟨ξ, ⟨_, protocolEffectiveChannel_realizable P, by
    change ξ.traceNormDistance ξ ≤ 0
    simp⟩, he⟩

/-- Concatenation keeps the common error threshold. -/
theorem MixedMarginalBlock.append (h : MixedMarginalBlock σ m q ε)
    (h' : MixedMarginalBlock σ m' q' ε) : MixedMarginalBlock σ (m+m') (q+q') ε := by
  obtain ⟨ξ, hξ, hx⟩ := h
  obtain ⟨ω, hω, hw⟩ := h'
  let A := (TensorPower.takeDropEquiv c q q').symm
  let B := (TensorPower.takeDropEquiv d q q').symm
  refine ⟨(bipartiteProd ξ ω).reindex (A.prodCongr B), ?_, ?_⟩
  · have ht := hξ.tensor hω
    simp only [add_zero] at ht
    exact ConversionStep.before _ _ (mixedRepair_split phi2State m m') (ht.after A B rfl)
  have he : (bipartiteProd ξ ω).reindex (swapFactorsEquiv _ _ _ _).symm = ξ.prod ω := by
    apply State.ext
    rfl
  apply marginalError_append_le σ _ ((marginalError_nonneg _ _).trans hx)
  · rw [he, show (ξ.prod ω).marginalA = ξ from State.ext (State.partialTraceB_prod ξ ω)]
    exact hx
  · rw [he, show (ξ.prod ω).marginalB = ω from State.ext (State.partialTraceA_prod ξ ω)]
    exact hw

theorem MixedMarginalBlock.teleport (σ : State (c × d)) (q : ℕ) (he : 0 ≤ ε) :
    MixedMarginalBlock σ (q * repairTeleportationCost c d) q ε := by
  obtain ⟨P, hp, hP⟩ := exists_bellPreparation_of_schmidtNumber _
    (schmidtNumber_le_repair_budget σ q)
  refine ⟨_, ⟨_, BellRealizable.of_tree P hp, ?_⟩,
    (marginalError_le_jointError σ (σ.tensorPowerBipartite q)).trans ?_⟩
  · rw [hP]
    simp
  · simpa [jointError] using he

theorem MixedMarginalBlock.repeatBlock (h : MixedMarginalBlock σ m q ε) (k : ℕ) :
    MixedMarginalBlock σ (m*k) (q*k) ε := by
  induction k with
  | zero =>
    obtain ⟨ξ, _, hx⟩ := h
    simpa using teleport σ 0 ((marginalError_nonneg _ ξ).trans hx)
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact ih.append h

/-- Charge the actual Bell supply in the worst-case preparation convention. -/
theorem MixedMarginalBlock.preparation (h : MixedMarginalBlock σ m q ε) (hm : m ≤ m') :
    ∃ P : MultiRoundLOCC (TensorPower c q × BellHalf m') (TensorPower d q × BellHalf m')
      (TensorPower c q) (TensorPower d q), marginalPreparationError q m' σ P ≤ ε := by
  obtain ⟨ξ, hξ, hx⟩ := h
  have ht := (ConversionStep.trimSource phi2State hm).trans hξ
  simp only [add_zero] at ht
  obtain ⟨P, _, hP⟩ := ht.bellPreparation
  refine ⟨P, csSup_le ⟨_, ξ, rfl⟩ ?_⟩
  rintro _ ⟨τ, rfl⟩
  have hz := (preparationErrorAt_le_preparationError m' P ξ τ).trans hP
  have heq : (effectiveChannel m' P).applyState τ = ξ :=
    State.ext (sub_eq_zero.mp ((traceNorm_eq_zero_iff _).mp
      (le_antisymm hz (preparationErrorAt_nonneg _ _ _ _))))
  rw [heq]
  exact hx

/-- An arbitrary target length is a number of whole blocks plus a short
suffix. For a fixed block the exact suffix cost is bounded independently of
the target length. -/
theorem MixedMarginalBlock.tile (h : MixedMarginalBlock σ m q ε)
    (hq : 0 < q) {r t : ℝ} (hr : 0 < r) (hrt : r < t) (hmq : t * m ≤ (q : ℝ)) :
    ∀ᶠ n : ℕ in atTop, MixedMarginalBlock σ ⌊r⁻¹ * (n : ℝ)⌋₊ n ε := by
  let L := repairTeleportationCost c d
  have ht := hr.trans hrt
  have hgap : 0 < r⁻¹ - t⁻¹ := by
    simpa only [one_div] using sub_pos.mpr (one_div_lt_one_div_of_lt hr hrt)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((q : ℝ) * L / (r⁻¹ - t⁻¹)))] with n hn
  have hε : 0 ≤ ε := by
    obtain ⟨ξ, _, hx⟩ := h
    exact (marginalError_nonneg _ ξ).trans hx
  have htile := (h.repeatBlock (n / q)).append (teleport σ (n % q) hε)
  rw [Nat.div_add_mod] at htile
  obtain ⟨ξ, hξ, hx⟩ := htile
  have hbudget : m * (n / q) + n % q * L ≤ ⌊r⁻¹ * (n : ℝ)⌋₊ := by
    apply Nat.le_floor
    push_cast
    have hfull : (m : ℝ) * ((n / q : ℕ) : ℝ) ≤ t⁻¹ * n := by
      rw [le_inv_mul_iff₀ ht, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right hmq (Nat.cast_nonneg _)).trans ?_
      exact_mod_cast Nat.mul_div_le n q
    have htail : ((n % q : ℕ) : ℝ) * L ≤ (n : ℝ) * (r⁻¹ - t⁻¹) :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt n hq).le)
        (Nat.cast_nonneg _)).trans ((div_le_iff₀ hgap).mp hn)
    linarith
  exact ⟨ξ, by simpa [phi2State, bellResource] using (ConversionStep.trimSource phi2State hbudget).trans hξ, hx⟩

end
end Decoupling.LOCC
