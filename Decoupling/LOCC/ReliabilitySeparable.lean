import Decoupling.LOCC.ReliabilityAttainment

/-! # Separable states and the reliability threshold -/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal
open QIT Matrix

namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The Schmidt class of rank one contains all finite mixtures of products. -/
theorem reliabilitySeparable_schmidtNumber {χ : State (a × b)}
    (hs : QIT.IsSeparable.{0, 0, 0} χ) : schmidtNumber χ = 1 := by
  refine le_antisymm (schmidtNumber_le_iff.mpr ?_) (one_le_schmidtNumber χ)
  induction hs with
  | product ξ τ =>
    let σ := (ξ.prod τ).tensorPowerBipartite 0
    let P : MultiRoundLOCC (TensorPower a 0) (TensorPower b 0) a b :=
      .terminal (Channel.replacer ξ) (Channel.replacer τ)
    have he : P.realization.applyState σ = ξ.prod τ := replacer_prod_applyState ξ τ σ
    rw [← he]
    apply schmidtNumber_le_iff.mp
    exact (schmidtNumber_realization_applyState_le P σ).trans
      (schmidtNumber_tensorPowerBipartite_zero (ξ.prod τ)).le
  | averageState E _ ih =>
    rw [Ensemble.averageState_matrix]
    apply SchmidtClass.sum
    intro i
    rw [NNReal.smul_def]
    exact SchmidtClass.smul (E.probs i).coe_nonneg (ih i)

/-- Separable states have zero operational entanglement cost, unconditionally. -/
theorem reliabilitySeparable_zero {χ : State (a × b)} (hs : QIT.IsSeparable.{0, 0, 0} χ) :
    entanglementCost χ = 0 := by
  let e : a ≃ TensorPower a 1 :=
    ((tensorPowerEquiv 1).trans (Equiv.funUnique (Fin 1) a)).symm
  let f : b ≃ TensorPower b 1 :=
    ((tensorPowerEquiv 1).trans (Equiv.funUnique (Fin 1) b)).symm
  have he : χ.tensorPowerBipartite 1 = χ.reindex (e.prodCongr f) := by
    apply State.ext
    ext i j
    rw [Decoupling.Converse.tensorPowerBipartite_matrix_apply, Fin.prod_univ_one]
    rfl
  have hs' := (Decoupling.Converse.isSeparable_reindex_iff_prodCongr e f).mpr hs
  have h := entanglementCost_le_ceilLog2_schmidtNumber_div χ 1 le_rfl
  rw [he, reliabilitySeparable_schmidtNumber hs', ceilLog2_one] at h
  exact le_antisymm (by simpa using h) bot_le

/-- At and above the reverse-entropy threshold the converse cost equals the full
entanglement cost. This direction does not require any operational hypothesis. -/
theorem reliabilityCost_saturated (ρ : State (a × b)) {γ : ℝ}
    (hle : reverseRelativeEntropy ρ ≤ (γ : EReal)) :
    converseCost ρ γ = (entanglementCost ρ).toReal := by
  obtain ⟨χ, hs, hm, _⟩ := reliabilityReverseAttainment ρ
    (ne_of_lt (hle.trans_lt (EReal.coe_lt_top γ)))
  have hz := converseCostMin_le_of_feasible (hm.le.trans hle)
  rw [reliabilitySeparable_zero hs, ENNReal.toReal_zero] at hz
  rw [converseCost, le_antisymm hz (converseCostMin_nonneg ρ γ), sub_zero]

/-- Covers infinite reverse entropy as well. Only the nontrivial direction of
entanglement-cost faithfulness is used. -/
theorem reliabilityCost_saturated_iff (ρ : State (a × b)) (h : ReliabilityCostProperties a b)
    (hfaith : ∀ ξ : State (a × b), entanglementCost ξ = 0 → QIT.IsSeparable.{0, 0, 0} ξ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    converseCost ρ γ = (entanglementCost ρ).toReal ↔ reverseRelativeEntropy ρ ≤ (γ : EReal) := by
  refine ⟨fun he ↦ ?_, reliabilityCost_saturated ρ⟩
  obtain ⟨ξ, hξ, hm⟩ := reliabilityFeasibleAttainment ρ h γ hγ
  have hz : (entanglementCost ξ).toReal = 0 := by
    rw [hm]
    unfold converseCost at he
    linarith
  have h0 := ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (reliabilityECFinite ξ)
  exact (reverseRelativeEntropy_le_of_isSeparable (hfaith ξ h0)).trans hξ

end Decoupling.LOCC
