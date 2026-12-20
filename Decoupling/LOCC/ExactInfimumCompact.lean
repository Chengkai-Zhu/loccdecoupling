import Decoupling.LOCC.ExactReplacement
import QIT.States.Topology
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Compactness of states of bounded Schmidt number

For the fixed-block remark following Proposition `sm:prop:exact`. Compactness
is needed only for the OUTPUT STATES, without a closedness assumption on LOCC.
-/

open QIT
namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The rank upper bound is closed by lower semicontinuity of linear-map rank. -/
theorem isClosed_schmidtRank_le (D : ℕ) :
    IsClosed {v : a × b → ℂ | schmidtRank v ≤ D} := by
  let C : (a × b → ℂ) →ₗ[ℂ] Matrix b a ℂ :=
    { toFun := schmidtCoeff, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  let L : (a × b → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ a →L[ℂ] EuclideanSpace ℂ b) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.toEuclideanLin.toLinearMap.comp C)
  rw [← isOpen_compl_iff]
  convert (isOpen_setOfPred_nat_le_rank (𝕜 := ℂ) (E := EuclideanSpace ℂ a)
    (F := EuclideanSpace ℂ b) (D + 1)).preimage L.continuous_of_finiteDimensional using 1
  ext v
  change ¬schmidtRank v ≤ D ↔
    ↑(D + 1) ≤ Module.rank ℂ (LinearMap.range (schmidtCoeff v).toEuclideanLin)
  rw [← Module.finrank_eq_rank, Nat.cast_le]
  exact not_le

private theorem compact_hull {X : Type} [Fintype X] [DecidableEq X]
    {s : Set (CMatrix X)} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  let k := Module.finrank ℝ (CMatrix X) + 2
  let mix (m : ℕ) (p : (Fin m → ℝ) × (Fin m → CMatrix X)) := ∑ i, p.1 i • p.2 i
  let weights (m : ℕ) := {w : Fin m → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hwc (m : ℕ) : IsCompact (weights m) := by
    have hc : IsClosed {w : Fin m → ℝ | ∀ i, 0 ≤ w i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    apply isCompact_Icc.of_isClosed_subset
      (s := Set.Icc (0 : Fin m → ℝ) 1) (hc.inter
        (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const))
    intro w hw
    exact ⟨hw.1, fun i ↦ (Finset.single_le_sum (f := w) (fun j _ ↦ hw.1 j)
      (Finset.mem_univ i)).trans_eq hw.2⟩
  let dom (m : ℕ) := weights m ×ˢ Set.univ.pi (fun _ : Fin m ↦ s)
  have heq : convexHull ℝ s = ⋃ m ∈ Finset.range k, mix m '' dom m := by
    apply Set.Subset.antisymm
    · intro M hM
      obtain ⟨ι, _, z, w, hz, haff, hw, hsum, hMeq⟩ :=
        eq_pos_convex_span_of_mem_convexHull hM
      have hcard : Fintype.card ι < k := Nat.lt_succ_of_le <|
        haff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := (Fintype.equivFin ι).symm
      refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_range.mpr hcard,
        (w ∘ e, z ∘ e), ⟨⟨fun i ↦ (hw _).le, ?_⟩, fun i _ ↦ hz ⟨e i, rfl⟩⟩, ?_⟩
      · exact (Equiv.sum_comp e w).trans hsum
      · exact (Equiv.sum_comp e (fun i ↦ w i • z i)).trans hMeq
    · intro M hM
      obtain ⟨m, _, ⟨w, z⟩, ⟨⟨hw, hsum⟩, hz⟩, rfl⟩ := Set.mem_iUnion₂.mp hM
      exact Convex.sum_mem (convex_convexHull ℝ s) (fun i _ ↦ hw i) hsum
        (fun i _ ↦ subset_convexHull ℝ s (hz i (Set.mem_univ _)))
  rw [heq]
  refine Set.Finite.isCompact_biUnion (Finset.finite_toSet _) fun m _ ↦ ?_
  have hd : IsCompact (dom m) :=
    (hwc m).prod (isCompact_univ_pi fun _ ↦ hs)
  exact hd.image (continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd))

/-- Compactness in the topology inherited from matrices, including the empty class at zero. -/
theorem isCompact_schmidtNumber_le (D : ℕ) :
    IsCompact {ξ : State (a × b) | schmidtNumber ξ ≤ D} := by
  let s := (fun ψ : PureVector (a × b) ↦ ψ.state.matrix) ''
    {ψ | schmidtRank ψ.amp ≤ D}
  have hs : IsCompact s := ((isClosed_schmidtRank_le D).preimage
    PureVector.continuous_amp).isCompact.image (State.continuous_matrix.comp
      PureVector.state_continuous)
  have heq : {ξ : State (a × b) | schmidtNumber ξ ≤ D} =
      State.matrix ⁻¹' convexHull ℝ s := by
    ext ξ
    change schmidtNumber ξ ≤ D ↔ ξ.matrix ∈ convexHull ℝ s
    rw [schmidtNumber_le_iff]
    constructor
    · intro hx
      obtain ⟨m, w, ψ, hw, hψ, hm⟩ := (schmidtClass_iff_pureDecomposition ξ).mp hx
      have hsum := ξ.trace_eq_one
      rw [hm, Matrix.trace_sum] at hsum
      simp only [Matrix.trace_smul, State.trace_eq_one, Complex.real_smul, mul_one,
        ← Complex.ofReal_sum, Complex.ofReal_eq_one] at hsum
      rw [hm]
      exact Convex.sum_mem (convex_convexHull ℝ s) (fun i _ ↦ hw i) hsum
        (fun i _ ↦ subset_convexHull ℝ s ⟨ψ i, hψ i, rfl⟩)
    · intro hx
      obtain ⟨ι, _, z, w, hz, _, hw, _, hMeq⟩ := eq_pos_convex_span_of_mem_convexHull hx
      rw [← hMeq]
      refine SchmidtClass.sum _ fun i ↦ ?_
      obtain ⟨ψ, hψ, h⟩ := hz ⟨i, rfl⟩
      rw [← h]
      exact SchmidtClass.smul_rankOne D _ _ (hw i).le hψ
  rw [heq]
  exact ((compact_hull hs).isClosed.preimage State.continuous_matrix).isCompact

/-- The trace norm distance to the bounded class attains a strictly positive minimum
whenever the class is nonempty and the target lies outside it. -/
theorem exists_positive_schmidtNumber_min {D : ℕ} (ρ : State (a × b))
    (hne : ∃ ξ : State (a × b), schmidtNumber ξ ≤ D) (hD : D < schmidtNumber ρ) :
    ∃ ξ : State (a × b), schmidtNumber ξ ≤ D ∧ 0 < traceNorm (ξ.matrix - ρ.matrix) ∧
      ∀ τ : State (a × b), schmidtNumber τ ≤ D →
        traceNorm (ξ.matrix - ρ.matrix) ≤ traceNorm (τ.matrix - ρ.matrix) := by
  have hc : Continuous (fun τ : State (a × b) ↦ traceNorm (τ.matrix - ρ.matrix)) :=
    traceNorm_continuous.comp (State.continuous_matrix.sub continuous_const)
  obtain ⟨ξ, hξ, hmin⟩ := (isCompact_schmidtNumber_le D).exists_isMinOn hne hc.continuousOn
  refine ⟨ξ, hξ, lt_of_le_of_ne (traceNorm_nonneg _) ?_, fun _ h ↦ hmin h⟩
  intro he
  have heq : ξ = ρ := State.ext (sub_eq_zero.mp ((traceNorm_eq_zero_iff _).mp he.symm))
  subst ξ
  exact hD.not_ge hξ

end
end Decoupling.LOCC
