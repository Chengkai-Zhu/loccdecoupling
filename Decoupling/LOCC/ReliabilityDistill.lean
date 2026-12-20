import Decoupling.LOCC.SchmidtNumber
import Decoupling.LOCC.Teleportation
import Decoupling.LOCC.FlaggedConverse
import Decoupling.LOCC.FlaggedDistillation
import Decoupling.LOCC.SchmidtRankOverlap

/-! # Distillable entanglement is bounded by entanglement cost

The finite bound tests preparation on one product input, followed by
distillation with no external Bell pairs. Gaining even one Bell pair forces
the sum of the full trace-norm errors to be at least one.
-/

open QIT Filter
open scoped ComplexOrder MatrixOrder ENNReal Topology

namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Mixed-state version of the rank/dimension overlap bound. -/
theorem rayWeightRe_maximallyEntangled_le [Nonempty a] (ρ : State (a × a))
    {D : ℕ} (hD : schmidtNumber ρ ≤ D) :
    rayWeightRe (PureVector.maximallyEntangled (Equiv.refl a)) ρ.matrix ≤
      (D : ℝ) / (Fintype.card a : ℝ) := by
  obtain ⟨m, w, ψ, hw, hψ, hm⟩ :=
    (schmidtClass_iff_pureDecomposition ρ).mp (schmidtNumber_le_iff.mp hD)
  have hs := ρ.trace_eq_one
  rw [hm, Matrix.trace_sum] at hs
  simp only [Matrix.trace_smul, State.trace_eq_one, Complex.real_smul, mul_one,
    ← Complex.ofReal_sum, Complex.ofReal_eq_one] at hs
  let Φ := PureVector.maximallyEntangled (Equiv.refl a)
  unfold rayWeightRe
  rw [hm]
  simp_rw [real_smul_cMatrix]
  rw [rayWeight_sum_smul, Complex.re_sum]
  calc
    _ ≤ ∑ i, w i * ((D : ℝ) / (Fintype.card a : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      have h : (schmidtRank (ψ i).amp : ℝ) ≤ (D : ℝ) := by exact_mod_cast hψ i
      have hov : Φ.overlapSq (ψ i) ≤ (D : ℝ) / (Fintype.card a : ℝ) :=
        maximallyEntangled_overlapSq_le_of_rankBound (ψ i) h
      rw [rayWeight_state, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left hov (hw i)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

/-- Reflection test against the physical tensor power of Bell pairs. -/
theorem traceNorm_sub_bellResource_ge {q D : ℕ}
    (ρ : State (BellHalf q × BellHalf q)) (hD : schmidtNumber ρ ≤ D) :
    2 * (1 - (D : ℝ) / 2 ^ q) ≤ traceNorm (ρ.matrix - (bellResource q).matrix) := by
  let Φ := PureVector.maximallyEntangled (Equiv.refl (BellHalf q))
  have hΦ : Φ.overlap Φ = 1 := by
    simpa [PureVector.overlap, rankOneMatrix_trace, dotProduct, mul_comm] using
      Φ.trace_rankOne_eq_one
  have he : bellResource q = Φ.state := by
    rw [bellResource_eq_teleportationEntanglementResource,
      teleportationEntanglementResource_state_eq_maximallyEntangled]
    rfl
  have ht := two_mul_abs_sum_rayWeightRe_sub_le_traceNorm (fun _ : Unit ↦ Φ)
    (by intros; simp [hΦ]) Finset.univ ρ Φ.state
    (fun _ ↦ (rayWeight_schmidtClass_nonneg_real Φ (schmidtNumber_spec ρ)).2)
    (fun _ ↦ (rayWeight_schmidtClass_nonneg_real Φ (schmidtNumber_spec Φ.state)).2)
  have hone : rayWeightRe Φ Φ.state.matrix = 1 := by
    rw [rayWeightRe, rayWeight_state, hΦ]
    simp
  have hov : rayWeightRe Φ ρ.matrix ≤ (D : ℝ) / 2 ^ q := by
    simpa [BellHalf, tensorPower_card, Φ] using rayWeightRe_maximallyEntangled_le ρ hD
  simp only [Fintype.sum_unique, hone] at ht
  rw [he]
  linarith [neg_le_abs (rayWeightRe Φ ρ.matrix - 1)]

private theorem exists_seed (ρ : State (a × b)) :
    ∃ σ : State (a × b), schmidtNumber σ ≤ 1 := by
  obtain ⟨i, j⟩ := ρ.nonempty.some
  let u : a → ℂ := fun x ↦ if x = i then 1 else 0
  let v : b → ℂ := fun x ↦ if x = j then 1 else 0
  let p : a × b → ℂ := fun x ↦ u x.1 * v x.2
  have hp : p ≠ 0 := Function.ne_iff.mpr ⟨(i, j), by simp [p, u, v]⟩
  have ht := rankOneMatrix_trace_re_pos_of_ne_zero hp
  refine ⟨(PureVector.normalize p ht).state, schmidtNumber_le_iff.mpr ?_⟩
  rw [PureVector.normalize_state_matrix, ← real_smul_cMatrix]
  exact SchmidtClass.smul_rankOne 1 _ _ (inv_nonneg.mpr ht.le) (schmidtRank_product_le_one u v)

/-- Nonasymptotic preparation and distillation bound for any adaptive trees. -/
theorem preparation_distill_error_lower (ρ : State (a × b)) (budget q : ℕ)
    (P : MultiRoundLOCC (a × BellHalf budget) (b × BellHalf budget) a b)
    (Q : MultiRoundLOCC (a × BellHalf 0) (b × BellHalf 0) (BellHalf q) (BellHalf q)) :
    2 * (1 - (2 : ℝ) ^ budget / 2 ^ q) ≤
      preparationError budget P ρ + distillError 0 q Q ρ := by
  obtain ⟨σ, hs⟩ := exists_seed ρ
  let τ := (effectiveChannel budget P).applyState σ
  let R := distillChannel 0 q Q
  have hτ : schmidtNumber τ ≤ 2 ^ budget :=
    (schmidtNumber_effectiveChannel_applyState_le budget P σ).trans
      ((Nat.mul_le_mul_left _ hs).trans_eq (mul_one _))
  have hR : schmidtNumber (R.applyState τ) ≤ 2 ^ budget := by
    rw [show R = distillChannel 0 q Q from rfl, distillChannel_applyState,
      appendBellResource_applyState_eq_bipartiteProd]
    apply (schmidtNumber_realization_applyState_le Q _).trans
    apply (schmidtNumber_bipartiteProd_bellResource_le τ 0).trans
    simpa using hτ
  have hbound := traceNorm_sub_bellResource_ge _ hR
  push_cast at hbound
  have hc := R.normalizedTraceDistance_applyState_le τ ρ
  unfold State.normalizedTraceDistance QIT.normalizedTraceDistance QIT.traceNormDistance at hc
  have hc' : traceNorm ((R.applyState τ).matrix - (R.applyState ρ).matrix) ≤
      preparationErrorAt budget P ρ σ := by
    change _ ≤ traceNorm (τ.matrix - ρ.matrix)
    linarith
  have htri := traceNorm_add_le ((R.applyState τ).matrix - (R.applyState ρ).matrix)
    ((R.applyState ρ).matrix - (bellResource q).matrix)
  rw [sub_add_sub_cancel] at htri
  exact hbound.trans (htri.trans
    (add_le_add (hc'.trans (preparationErrorAt_le_preparationError budget P ρ σ)) le_rfl))

/-- If the errors add to less than one, the number of output pairs cannot increase. -/
theorem distill_le_budget_of_error_lt_one (ρ : State (a × b)) (budget q : ℕ)
    (P : MultiRoundLOCC (a × BellHalf budget) (b × BellHalf budget) a b)
    (Q : MultiRoundLOCC (a × BellHalf 0) (b × BellHalf 0) (BellHalf q) (BellHalf q))
    (he : preparationError budget P ρ + distillError 0 q Q ρ < 1) : q ≤ budget := by
  by_contra! h
  have hp : (2 : ℝ) ^ (budget + 1) ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) h
  rw [pow_succ] at hp
  have hd : (2 : ℝ) ^ budget / 2 ^ q ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith [preparation_distill_error_lower ρ budget q P Q]

/-- Any achievable distillation rate is bounded by every achievable preparation rate. -/
theorem achievableDistillRate_le_achievablePrepRate {ρ : State (a × b)}
    {r s : ℝ≥0∞} (hr : achievableDistillRate ρ r) (hs : achievablePrepRate ρ s) :
    r ≤ s := by
  obtain ⟨q, Q, hQ, hq⟩ := hr
  obtain ⟨budget, P, hP, hb⟩ := hs
  have he := (hP.add hQ).eventually (gt_mem_nhds (show (0 : ℝ) + 0 < 1 by norm_num))
  obtain ⟨n, hn, hqn, hbn, hen⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (hq.and (hb.and he))).exists
  apply (ENNReal.mul_le_mul_iff_left (show (n : ℝ≥0∞) ≠ 0 by exact_mod_cast hn.ne')
    (ENNReal.natCast_ne_top n)).mp
  exact hqn.trans ((Nat.cast_le.mpr
    (distill_le_budget_of_error_lt_one _ _ _ (P n) (Q n) hen)).trans hbn)

/-- The operational inequality, with deterministic physical Bell budgets. -/
theorem distillableEntanglement_le_entanglementCost (ρ : State (a × b)) :
    distillableEntanglement ρ ≤ entanglementCost ρ :=
  distillableEntanglement_le_of_forall fun _ hr ↦ le_entanglementCost fun _ hs ↦
    achievableDistillRate_le_achievablePrepRate hr hs

/-- Discharge the named hypothesis in the flagged-state theorems. -/
theorem distillableLeEntanglementCost : DistillableLeEntanglementCost := by
  intro a b _ _ _ _ ρ
  exact distillableEntanglement_le_entanglementCost ρ

/-- The two operational rates coincide for the entire flagged qutrit family. -/
theorem distillation_flaggedQutritState_eq (p : unitInterval) :
    distillableEntanglement (flaggedQutritState p) = ENNReal.ofReal (p : ℝ) ∧
      entanglementCost (flaggedQutritState p) = ENNReal.ofReal (p : ℝ) :=
  distillation_flaggedQutritState_eq_of_le_cost p (distillableEntanglement_le_entanglementCost _)

end
end Decoupling.LOCC
