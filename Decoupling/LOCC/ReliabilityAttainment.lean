import Decoupling.LOCC.ReliabilityReduction
import Decoupling.Converse.SubSeparable

/-! # Compactness and minima for the reliability converse

For a fixed reference state the finite divergence is continuous on its closed
support face. We minimize on that face, so full rank is unnecessary.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology
open Filter QIT Matrix Decoupling.Converse

namespace Decoupling.LOCC

variable {X a b : Type} [Fintype X] [DecidableEq X]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private noncomputable def finiteBranch (ρ ξ : State X) : ℝ :=
  -ξ.vonNeumann - (ξ.matrix *
    cfc (fun x : ℝ ↦ if x = 0 then 0 else Real.log x) ρ.matrix).trace.re / Real.log 2

private theorem finiteBranch_eq (ρ ξ : State X) (hs : Supports ξ.matrix ρ.matrix) :
    ξ.relativeEntropy ρ = (finiteBranch ρ ξ : EReal) := by
  rw [State.relativeEntropy_eq_coe_of_supports ξ ρ hs,
    reliabilityRelativeEntropy_supported_formula]
  rfl

private theorem finiteBranch_continuous (ρ : State X) : Continuous (finiteBranch ρ) :=
  State.vonNeumann_continuous.neg.sub
    ((Complex.continuous_re.comp (State.continuous_matrix.matrix_mul
      continuous_const).matrix_trace).div_const _)

private theorem support_closed (ρ : State X) :
    IsClosed {ξ : State X | Supports ξ.matrix ρ.matrix} := by
  simp only [Supports, Set.ofPred_forall]
  refine isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq (State.continuous_matrix.matrix_mulVec continuous_const) continuous_const

theorem reliabilityFeasible_compact (ρ : State X) (γ : ℝ) :
    IsCompact {ξ : State X | ξ.relativeEntropy ρ ≤ (γ : EReal)} := by
  have he : {ξ : State X | ξ.relativeEntropy ρ ≤ (γ : EReal)} =
      {ξ : State X | Supports ξ.matrix ρ.matrix} ∩ {ξ | finiteBranch ρ ξ ≤ γ} := by
    ext ξ
    by_cases hs : Supports ξ.matrix ρ.matrix
    · simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, finiteBranch_eq ρ ξ hs, hs,
        true_and, EReal.coe_le_coe_iff]
    · simp [hs]
  rw [he]
  exact ((support_closed ρ).inter (isClosed_le (finiteBranch_continuous ρ)
    continuous_const)).isCompact

private theorem separable_closed :
    IsClosed {ξ : State (a × b) | QIT.IsSeparable.{0, 0, 0} ξ} := by
  let e : a ≃ TensorPower a 1 :=
    ((tensorPowerEquiv 1).trans (Equiv.funUnique (Fin 1) a)).symm
  let f : b ≃ TensorPower b 1 :=
    ((tensorPowerEquiv 1).trans (Equiv.funUnique (Fin 1) b)).symm
  let g := fun ξ : State (a × b) ↦ ξ.reindex (e.prodCongr f)
  have hg : Continuous g := by
    rw [continuous_induced_rng]
    refine continuous_matrix fun i j ↦ ?_
    exact State.continuous_matrix.matrix_elem ((e.prodCongr f).symm i) ((e.prodCongr f).symm j)
  have he : {ξ : State (a × b) | QIT.IsSeparable.{0, 0, 0} ξ} =
      g ⁻¹' separableSet a b 1 := by
    ext ξ
    exact (isSeparable_reindex_iff_prodCongr (ρ := ξ) e f).symm
  rw [he]
  exact (isClosed_separableSet a b 1).preimage hg

/-- Finite reverse divergence guarantees a supported separable minimizer. -/
theorem reliabilityReverseAttainment (ρ : State (a × b)) (hf : reverseRelativeEntropy ρ ≠ ⊤) :
    ReverseEntropyAttainmentHypothesis ρ := by
  let S := {ξ : State (a × b) | QIT.IsSeparable.{0, 0, 0} ξ} ∩
    {ξ : State (a × b) | Supports ξ.matrix ρ.matrix}
  have hne : S.Nonempty := by
    by_contra hn
    apply hf
    apply top_unique
    refine le_iInf fun ξ ↦ ?_
    have hn' : ¬ Supports ξ.val.matrix ρ.matrix := fun h ↦ hn ⟨ξ.val, ξ.property, h⟩
    exact (State.relativeEntropy_eq_top_of_not_supports ξ.val ρ hn').ge
  have hc : IsCompact S := (separable_closed.inter (support_closed ρ)).isCompact
  obtain ⟨χ, hχ, hm⟩ := hc.exists_isMinOn hne (finiteBranch_continuous ρ).continuousOn
  refine ⟨χ, hχ.1, le_antisymm ?_ (reverseRelativeEntropy_le_of_isSeparable hχ.1), hf⟩
  refine le_iInf fun ξ ↦ ?_
  by_cases hs : Supports ξ.val.matrix ρ.matrix
  · rw [finiteBranch_eq ρ χ hχ.2, finiteBranch_eq ρ ξ.val hs]
    exact EReal.coe_le_coe_iff.mpr (hm (show ξ.val ∈ S from ⟨ξ.property, hs⟩))
  · rw [State.relativeEntropy_eq_top_of_not_supports ξ.val ρ hs]
    exact le_top

theorem reliabilityCost_continuous (h : ReliabilityCostProperties a b) :
    Continuous (fun ξ : State (a × b) ↦ (entanglementCost ξ).toReal) := by
  have hc : Continuous (fun ξ : State (a × b) ↦ (ξ.tensorPowerBipartite 1).matrix) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [Decoupling.Converse.tensorPowerBipartite_matrix_apply, Fin.prod_univ_one]
    exact State.continuous_matrix.matrix_elem _ _
  let d := min (Fintype.card a) (Fintype.card b)
  refine continuous_iff_continuousAt.mpr fun ρ ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  have hw : Continuous (fun ξ : State (a × b) ↦ winterBound d 1
      (winterX (ξ.tensorPowerBipartite 1) (ρ.tensorPowerBipartite 1))) :=
    (reliabilityWinter_continuous d).comp
      ((traceNorm_continuous.comp (hc.sub continuous_const)).div_const _)
  have hz : winterBound d 1 (winterX (ρ.tensorPowerBipartite 1)
      (ρ.tensorPowerBipartite 1)) < ε := by
    simpa [winterX, traceNorm_zero, winterBound, winterY, binaryEntropyBits_zero] using hε
  filter_upwards [hw.continuousAt.eventually (gt_mem_nhds hz)] with ξ hξ
  have hle := h.winter 1 (ξ.tensorPowerBipartite 1) (ρ.tensorPowerBipartite 1)
  rw [h.copies _ _ le_rfl, h.copies _ _ le_rfl, Nat.cast_one, one_mul, one_mul] at hle
  rw [Real.dist_eq]
  exact hle.trans_lt hξ

theorem reliabilityFeasibleAttainment (ρ : State (a × b)) (h : ReliabilityCostProperties a b) :
    FeasibleCostAttainmentHypothesis ρ := by
  intro γ hγ
  have hne : {ξ : State (a × b) | ξ.relativeEntropy ρ ≤ (γ : EReal)}.Nonempty :=
    ⟨ρ, by simp [Decoupling.Information.relativeEntropy_self, hγ]⟩
  obtain ⟨ξ, hξ, hm⟩ := (reliabilityFeasible_compact ρ γ).exists_isMinOn hne
    (reliabilityCost_continuous h).continuousOn
  refine ⟨ξ, hξ, le_antisymm ?_ (converseCostMin_le_of_feasible hξ)⟩
  apply le_csInf
  · exact ⟨_, ξ, hξ, rfl⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact hm hτ

/-- Even for a singular reference, the reverse divergence detects separability. -/
theorem reliabilityReverse_zero_iff (ρ : State (a × b)) :
    reverseRelativeEntropy ρ = 0 ↔ QIT.IsSeparable.{0, 0, 0} ρ := by
  constructor
  · intro he
    obtain ⟨χ, hs, hm, _⟩ := reliabilityReverseAttainment ρ (he ▸ EReal.zero_ne_top)
    exact reliabilityRelativeEntropy_faithful χ ρ (hm.trans he) ▸ hs
  · intro hs
    refine le_antisymm ((reverseRelativeEntropy_le_of_isSeparable hs).trans
      (Decoupling.Information.relativeEntropy_self ρ).le) ?_
    exact le_iInf fun ξ ↦ reliabilityRelativeEntropy_nonneg ξ.val ρ

/-- The converse with a literal minimum, with no separate attainment hypothesis. -/
theorem reliabilityMinimum (ρ : State (a × b)) (h : ReliabilityCostProperties a b)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ ξ : State (a × b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
      (∀ τ : State (a × b), τ.relativeEntropy ρ ≤ (γ : EReal) →
        entanglementCost ξ ≤ entanglementCost τ) ∧
      ENNReal.ofReal ((entanglementCost ρ).toReal - (entanglementCost ξ).toReal) ≤
        reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) := by
  obtain ⟨ξ, hξ, hm⟩ := reliabilityFeasibleAttainment ρ h γ hγ
  refine ⟨ξ, hξ, ?_, ?_⟩
  · intro τ hτ
    rw [← ENNReal.toReal_le_toReal (reliabilityECFinite ξ) (reliabilityECFinite τ), hm]
    exact converseCostMin_le_of_feasible hτ
  · rw [hm]
    exact converseCostHypothesis_of_costProperties ρ h γ hγ

end Decoupling.LOCC
