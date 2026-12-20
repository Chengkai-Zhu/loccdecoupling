import Decoupling.LOCC.MixedSmallNear
import Decoupling.LOCC.MixedConversion

open Filter
open scoped ComplexOrder Topology ENNReal
open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

theorem mixedConversion_posDef (ρ : State (a × b)) (σ : State (c × d))
    (hED : 0 < distillableEntanglement ρ)
    (hf : ∀ μ : State (c × d), eqFree μ) (hσ : σ.matrix.PosDef) :
    ConversionTheoremConclusion ρ σ :=
  mixedConversion_of_eqFree ρ σ hED hf (schmittSutterNear_posDef σ hσ)

theorem marginalPreparationCost_eq_posDef (σ : State (c × d))
    (hf : ∀ μ : State (c × d), eqFree μ) (hσ : σ.matrix.PosDef) :
    marginalPreparationCost σ = entanglementCost σ :=
  marginalPreparationCost_eq_of_eqFree σ hf (schmittSutterNear_posDef σ hσ)

theorem conversionRate_top_separable (ρ : State (a × b)) (σ : State (c × d))
    (hσ : QIT.IsSeparable.{0,0,0} σ) : conversionRate ρ σ = ⊤ := by
  have hr (m q : ℕ) : ∃ P : MultiRoundLOCC (TensorPower a m × BellHalf 0)
      (TensorPower b m × BellHalf 0) (TensorPower c q) (TensorPower d q),
      conversionJointError ρ σ P = 0 := by
    let τ := σ.tensorPowerBipartite q
    have hsn : schmidtNumber τ ≤ 2^0 := by
      simpa [reliabilitySeparable_schmidtNumber hσ] using schmidtNumber_tensorPowerBipartite_le_pow σ q
    obtain ⟨T,hT,he⟩ := exists_compressedTeleportationProtocol_zeroCost 0 τ hsn
    have h : BellRealizable 0 (Channel.replacer (a := TensorPower c q × TensorPower d q) τ) :=
      ⟨T,hT.le,fun X ↦ congrArg (fun F ↦ Channel.map F X) he⟩
    let A := Channel.replacer (a := TensorPower a m) τ.marginalA
    let B := Channel.replacer (a := TensorPower b m) τ.marginalB
    obtain ⟨P,_,hp⟩ := (BellRealizable.localChannels A B).thenChannel h
    have heq : protocolEffectiveChannel 0 P = (Channel.replacer τ).comp (A.prod B) := by
      rw [Channel.mk.injEq]
      exact LinearMap.ext hp
    refine ⟨P, ?_⟩
    rw [conversionJointError, heq]
    change jointError σ ((Channel.replacer τ).applyState
      ((A.prod B).applyState (ρ.tensorPowerBipartite m))) = 0
    rw [Channel.replacer_applyState]
    simp [jointError, τ]
  by_contra h
  obtain ⟨k,hk⟩ := exists_nat_gt (conversionRate ρ σ).toReal
  have ha : achievableConversionRate ρ σ k := by
    choose P hP using fun n ↦ hr n (k*n)
    exact ⟨id,fun n ↦ k*n,P,tendsto_id,by simp [hP],Eventually.of_forall fun n ↦ by simp⟩
  have hb : (k : ℝ≥0∞) ≤ conversionRate ρ σ := le_sSup ha
  exact hk.not_ge (by simpa using ENNReal.toReal_mono h hb)

theorem mixedConversion_separable (ρ : State (a × b)) (σ : State (c × d))
    (hσ : QIT.IsSeparable.{0,0,0} σ) : ConversionTheoremConclusion ρ σ := by
  have ht := conversionRate_top_separable ρ σ hσ
  have he {v : ℝ≥0∞} (h : conversionRate ρ σ ≤ v) : conversionRate ρ σ = v :=
    le_antisymm h (ht.symm ▸ le_top : v ≤ conversionRate ρ σ)
  exact ⟨he (conversionRate_le_conversionRateMarginal _ _),
    he (conversionRate_le_conversionRateCatalytic _ _),
    he ((conversionRate_le_conversionRateCatalytic _ _).trans
      (conversionRateCatalytic_le_conversionRateCatalyticMarginal _ _))⟩

theorem marginalPreparationCost_eq_separable (σ : State (c × d)) (hσ : QIT.IsSeparable.{0,0,0} σ) :
    marginalPreparationCost σ = entanglementCost σ :=
  le_antisymm (marginalPreparationCost_le_entanglementCost σ)
    ((reliabilitySeparable_zero hσ).trans_le zero_le)

end
end Decoupling.LOCC
