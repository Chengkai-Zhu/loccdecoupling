import Decoupling.LOCC.MixedSmallOrder
import Decoupling.LOCC.MixedSmallStep
import Decoupling.LOCC.ExactInfimumComponent
import Decoupling.LOCC.ReliabilitySeparable

open QIT Matrix Filter
open scoped Topology ComplexOrder MatrixOrder

namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem mixedSmallFraction (L : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ)*L < η := by
  let p := min (1/2 : ℝ) (η / (L + 1))
  have hp : 0 < p := by unfold p; positivity
  have h : p * (L + 1) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨⟨p,hp.le,(min_le_left _ _).trans (by norm_num)⟩, hp, show p * L < η by linarith⟩

theorem schmittSutterNear_posDef (σ : State (a × b)) (hσ : σ.matrix.PosDef) :
    SchmittSutterNear σ := by
  intro η hη
  obtain ⟨r,hr,hfloor⟩ := mixedEigenvalueFloor σ hσ
  obtain ⟨p,hp,h⟩ := mixedSmallFraction (repairTeleportationCost a b) hη
  refine ⟨(p : ℝ)*r, mul_pos hp hr, fun μ _ hd ↦ ?_⟩
  obtain ⟨τ,he⟩ := mixedResidual μ σ p hp
    (mixedDomination μ σ hfloor p (lt_min_iff.mp hd).1.le)
  exact ⟨_, h, he.symm ▸ schmittSutter_binary μ τ p⟩

theorem mixedRepair_separable (μ σ : State (a × b)) (hσ : QIT.IsSeparable.{0,0,0} σ) :
    MixedRepair μ σ 0 := by
  refine ⟨fun _ ↦ 0, fun M ↦ Channel.replacer (σ.tensorPowerBipartite M), fun _ ↦ 0,
    fun M ↦ ?_, by simp,
    tendsto_const_nhds, fun M ν ↦ ?_⟩
  · have hs : schmidtNumber (σ.tensorPowerBipartite M) ≤ 2^0 := by
      simpa [reliabilitySeparable_schmidtNumber hσ] using schmidtNumber_tensorPowerBipartite_le_pow σ M
    obtain ⟨P,hP,he⟩ := exists_compressedTeleportationProtocol_zeroCost 0 _ hs
    exact ⟨P,hP.le,fun X ↦ congrArg (fun F ↦ Channel.map F X) he⟩
  · rw [Channel.replacer_applyState, add_zero]
    simpa using (traceNorm_nonneg (ν.matrix - (μ.tensorPowerBipartite M).matrix))

theorem schmittSutterNear_separable (σ : State (a × b)) (hσ : QIT.IsSeparable.{0,0,0} σ) :
    SchmittSutterNear σ :=
  fun _ hη ↦ ⟨1,one_pos,fun μ _ _ ↦ ⟨0,hη,(mixedRepair_separable μ σ hσ).schmittSutterLemma21⟩⟩

end
end Decoupling.LOCC
