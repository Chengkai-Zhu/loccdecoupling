import Decoupling.LOCC.MixedRepair
import Decoupling.LOCC.ConversionTensor
import Decoupling.LOCC.ConversionSurplus

/-!
# Composing column separation and repair at a fixed block size

Only the positive repetition counts need separation protocols. The empty block
uses the empty identity. All limits are taken with the block held fixed.
-/

open scoped Topology ENNReal
open Filter QIT

namespace Decoupling.LOCC
noncomputable section

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] {μ σ : State (c × d)}
  {m q : ℕ} {κ : ℝ}

theorem MixedRepair.nonneg (h : MixedRepair μ σ κ) : 0 ≤ κ := by
  obtain ⟨B, _, _, _, hb, _, _⟩ := h
  have ht : Tendsto (fun n ↦ (B n : ℝ) / n) atTop (𝓝 κ) := by
    have hs := hb.add_const κ
    rw [zero_add] at hs
    refine hs.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
    ring
  exact ge_of_tendsto ht (Eventually.of_forall fun n ↦ by positivity)

/-- The physical Bell demand after correction has eventual upper slope
`q * κ`. The joint error still vanishes. -/
theorem MixedRepair.compose (h : MixedRepair μ σ κ) (ρ : State (a × b)) (hq : 0 < q)
    {B : ℕ → ℕ} {δ : ℕ → ℝ} (hB : Tendsto (fun N ↦ (B N : ℝ) / N) atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ N, 1 ≤ N → ConversionStep (B N) (δ N) (ρ.tensorPowerBipartite (m*N))
      (μ.tensorPowerBipartite (q*N))) :
    ∃ (K : ℕ → ℕ) (ε : ℕ → ℝ),
      (∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, (K N : ℝ) ≤ (q * κ + η) * N) ∧
      Tendsto ε atTop (𝓝 0) ∧
      ∀ N, ConversionStep (K N) (ε N) (ρ.tensorPowerBipartite (m*N))
        (σ.tensorPowerBipartite (q*N)) := by
  obtain ⟨k, A, e, hA, hk, he, heA⟩ := h
  have ht : Tendsto (fun N ↦ q * N) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N hq) tendsto_id
  refine ⟨fun N ↦ if N = 0 then 0 else B N + k (q*N),
    fun N ↦ if N = 0 then 0 else δ N + e (q*N), ?_, ?_, ?_⟩
  · intro η hη
    have hlim := hB.add ((hk.comp ht).const_mul (q : ℝ))
    rw [mul_zero, add_zero] at hlim
    filter_upwards [hlim.eventually (Iio_mem_nhds hη), eventually_gt_atTop 0] with N hN hpos
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hpos' : (0 : ℝ) < N := by exact_mod_cast hpos
    simp only [Function.comp_apply, Nat.cast_mul] at hN
    rw [ite_eq_right hpos.ne', Nat.cast_add]
    field_simp at hN
    linarith
  · have hlim := hδ.add (he.comp ht)
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hpos
    rw [ite_eq_right hpos.ne']
    rfl
  · intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [ite_true, Nat.mul_zero]
      exact ConversionStep.layout (Equiv.refl _) (Equiv.refl _) (by
        apply State.ext
        ext i j
        rfl)
    simp only [ite_eq_right hN.ne']
    obtain ⟨F, hF, hf⟩ := hs N hN
    refine ⟨_, hF.thenChannel (hA (q*N)), ?_⟩
    rw [Channel.applyState_comp]
    exact (heA _ _).trans (add_le_add hf le_rfl)

/-- A supplied resource register can be charged to an earlier preparation
step. It is part of the input state, and no further Bell pairs are appended. -/
theorem ConversionStep.consumeBell {k : ℕ} {ε : ℝ} {ρ : State (a × b)}
    (h : ConversionStep k ε ρ σ) :
    ConversionStep 0 ε (bipartiteProd ρ (bellResource k)) σ := by
  obtain ⟨F, ⟨P, _, he⟩, hF⟩ := h
  obtain ⟨Q, hq, heq⟩ := P.exists_zeroLabel_realization
  refine ⟨_, BellRealizable.of_tree Q hq, ?_⟩
  rw [heq, ← appendBellResource_applyState_eq_bipartiteProd]
  have he' : P.realization.applyState ((appendBellResource k).applyState ρ) = F.applyState ρ :=
    State.ext (he _)
  rw [he']
  exact hF

/-- The inverse of joining two independent source blocks. -/
theorem mixedRepair_split (ρ : State (a × b)) (m n : ℕ) :
    (ρ.tensorPowerBipartite (m+n)).reindex
      ((TensorPower.takeDropEquiv a m n).prodCongr (TensorPower.takeDropEquiv b m n)) =
      bipartiteProd (ρ.tensorPowerBipartite m) (ρ.tensorPowerBipartite n) := by
  rw [← bipartiteProd_join ρ m n]
  apply State.ext
  ext i j
  simp only [State.reindex_matrix, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.symm_symm, Equiv.prodCongr_apply, Prod.map,
    Equiv.apply_symm_apply, Prod.mk.eta]

/-- Pay for a conversion using only extra copies of the same source.
The full trace error of the distillation output is counted once. -/
theorem ConversionStep.distillThen {n k : ℕ} {ε : ℝ} {ρ : State (a × b)}
    (h : ConversionStep k ε (ρ.tensorPowerBipartite m) σ)
    (P : MultiRoundLOCC (TensorPower a n × BellHalf 0) (TensorPower b n × BellHalf 0)
      (BellHalf k) (BellHalf k)) :
    ConversionStep 0 (distillError 0 k P (ρ.tensorPowerBipartite n) + ε)
      (ρ.tensorPowerBipartite (m+n)) σ := by
  have hd : ConversionStep 0 (distillError 0 k P (ρ.tensorPowerBipartite n))
      (ρ.tensorPowerBipartite n) (bellResource k) :=
    ⟨_, protocolEffectiveChannel_realizable P, le_rfl⟩
  exact before _ _ (mixedRepair_split ρ m n)
    ((hd.idleLeft (ρ.tensorPowerBipartite m)).trans h.consumeBell)

/-- Extract an actual adaptive conversion tree with no initial Bell pairs. -/
theorem ConversionStep.jointProtocol {ε : ℝ} {ρ : State (a × b)}
    (h : ConversionStep 0 ε (ρ.tensorPowerBipartite m) (σ.tensorPowerBipartite q)) :
    ∃ P : MultiRoundLOCC (TensorPower a m × BellHalf 0) (TensorPower b m × BellHalf 0)
        (TensorPower c q) (TensorPower d q),
      P.maxBellCost ≤ 0 ∧ conversionJointError ρ σ P ≤ ε := by
  obtain ⟨F, ⟨P, hp, he⟩, hf⟩ := h
  have he' : protocolEffectiveChannel 0 P = F := by
    rw [Channel.mk.injEq]
    exact LinearMap.ext he
  exact ⟨P, hp, by unfold conversionJointError; rw [he']; exact hf⟩

/-- Both laboratories may discard the entire unused suffix. -/
theorem ConversionStep.trimSource {n : ℕ} (ρ : State (a × b)) (hmn : m ≤ n) :
    ConversionStep 0 0 (ρ.tensorPowerBipartite n) (ρ.tensorPowerBipartite m) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have h : ConversionStep 0 0 (ρ.tensorPowerBipartite s) (ρ.tensorPowerBipartite 0) := by
    let A := Channel.traceToUnit (TensorPower a s)
    let B := Channel.traceToUnit (TensorPower b s)
    let ξ := (A.prod B).applyState (ρ.tensorPowerBipartite s)
    have he : ξ = ρ.tensorPowerBipartite 0 := by
      apply State.ext
      ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
      change ξ.matrix default default = 1
      simpa [Matrix.trace, Fintype.sum_prod_type] using ξ.trace_eq_one
    refine ⟨_, BellRealizable.localChannels A B, ?_⟩
    change ξ.traceNormDistance _ ≤ 0
    rw [← he]
    simp
  exact before _ _ (mixedRepair_split ρ m s)
    ((h.idleLeft (ρ.tensorPowerBipartite m)).after _ _ (bipartiteProd_join ρ m 0))

/-- At short input lengths for which the schedule does not fit, a local
fallback produces the correct output type. Only the eventual bound matters. -/
theorem ConversionStep.fitSource {n : ℕ} {ε : ℝ} {ρ : State (a × b)}
    (h : ConversionStep 0 ε (ρ.tensorPowerBipartite m) σ) :
    ∃ P : MultiRoundLOCC (TensorPower a n × BellHalf 0) (TensorPower b n × BellHalf 0) c d,
      P.maxBellCost = 0 ∧ (m ≤ n →
        ((protocolEffectiveChannel 0 P).applyState (ρ.tensorPowerBipartite n)).traceNormDistance
          σ ≤ ε) := by
  by_cases hmn : m ≤ n
  · have h' := (trimSource ρ hmn).trans h
    simp only [zero_add] at h'
    obtain ⟨F, ⟨P, hp, he⟩, hf⟩ := h'
    have he' : protocolEffectiveChannel 0 P = F := by
      rw [Channel.mk.injEq]
      exact LinearMap.ext he
    exact ⟨P, Nat.eq_zero_of_le_zero hp, fun _ ↦ by rw [he']; exact hf⟩
  · exact ⟨.terminal (Channel.replacer σ.marginalA) (Channel.replacer σ.marginalB),
      rfl, fun hmn' ↦ (hmn hmn').elim⟩

/-- The fixed-block rate bound with actual adaptive protocols at every
input length and no external Bell supply. -/
theorem MixedRepair.achievable (h : MixedRepair μ σ κ) (ρ : State (a × b))
    (hm : 0 < m) (hq : 0 < q) {d₀ r : ℝ}
    (hd : 0 < d₀) (hED : ENNReal.ofReal d₀ < distillableEntanglement ρ)
    (hr : 0 < r) (hrate : r < q / ((m : ℝ) + q * κ / d₀))
    {B : ℕ → ℕ} {δ : ℕ → ℝ} (hB : Tendsto (fun N ↦ (B N : ℝ) / N) atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ N, 1 ≤ N → ConversionStep (B N) (δ N) (ρ.tensorPowerBipartite (m*N))
      (μ.tensorPowerBipartite (q*N))) :
    achievableConversionRate ρ σ (ENNReal.ofReal r) := by
  obtain ⟨K, ε, hK, hε, hS⟩ := h.compose ρ hq hB hδ hs
  obtain ⟨N, P, hN, hP, hfit⟩ :=
    exists_conversion_schedule_exact ρ hm hd hED h.nonneg hr hrate K hK
  choose Q _ hQ using fun l ↦
    ((hS (N l)).distillThen (P l)).fitSource (n := l)
  refine ⟨id, fun l ↦ q * N l, Q, tendsto_id, ?_, ?_⟩
  · have hlim := hP.add (hε.comp hN)
    rw [add_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun l ↦ jointError_nonneg _ _) ?_ hlim
    filter_upwards [hfit] with l hl
    exact hQ l hl.1
  · filter_upwards [hfit] with l hl
    have hbound := ENNReal.ofReal_le_ofReal hl.2
    rw [ENNReal.ofReal_mul hr.le, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at hbound
    exact hbound

end
end Decoupling.LOCC
