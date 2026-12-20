import Decoupling.LOCC.MixedSmallRay

/-! # A single direction for small-distance repair

The repair cost and the mixing weight can be chosen simultaneously small
along one fixed full-rank direction. No uniformity in the direction is needed.
-/
open QIT Matrix Filter
open scoped Topology ComplexOrder MatrixOrder

namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The two Bell budgets and the uniform error terms add under composition. -/
theorem MixedRepair.then {μ τ σ : State (a × b)} {κ κ' : ℝ}
    (h₁ : MixedRepair μ τ κ) (h₂ : MixedRepair τ σ κ') : MixedRepair μ σ (κ + κ') := by
  obtain ⟨B, A, ε, hA, hB, hε, eA⟩ := h₁
  obtain ⟨D, C, δ, hC, hD, hδ, eC⟩ := h₂
  refine ⟨fun n ↦ B n + D n, fun n ↦ (C n).comp (A n), fun n ↦ ε n + δ n,
    fun n ↦ (hA n).thenChannel (hC n), ?_, ?_, ?_⟩
  · have ht := hB.add hD
    rw [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards with n
    push_cast
    ring
  · simpa using hε.add hδ
  · intro n ν
    rw [Channel.applyState_comp, ← add_assoc]
    exact (eC n _).trans (add_le_add (eA n ν) le_rfl)

theorem mixedRay_distance (σ ξ : State a) (p : unitInterval) :
    (convexMix p p.2.1 p.2.2 σ ξ).normalizedTraceDistance σ ≤ (p : ℝ) := by
  have he : (convexMix p p.2.1 p.2.2 σ ξ).matrix - σ.matrix =
      (p : ℂ) • (ξ.matrix - σ.matrix) := by
    ext i j
    simp only [convexMix, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  change (1/2 : ℝ) * traceNorm ((convexMix p p.2.1 p.2.2 σ ξ).matrix - σ.matrix) ≤ _
  rw [he, traceNorm_real_smul_eq p.2.1]
  have h : traceNorm (ξ.matrix - σ.matrix) ≤ 2 := State.traceNormDistance_le_two _ _
  linarith [mul_le_mul_of_nonneg_left h p.2.1]

/-- Repair costs can be arbitrarily low at arbitrarily small positive mixing weights. -/
def MixedRayRepair (σ ξ : State (a × b)) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ δ : ℝ, 0 < δ →
    ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < δ ∧
      ∃ κ : ℝ, κ < η ∧ MixedRepair (convexMix p p.2.1 p.2.2 σ ξ) σ κ

/-- The forward direction also covers directions that are singular or equal to σ. -/
theorem SchmittSutterNear.ray {σ : State (a × b)} (h : SchmittSutterNear σ)
    (ξ : State (a × b)) : MixedRayRepair σ ξ := by
  intro η hη δ hδ
  obtain ⟨γ, hγ, hs⟩ := h η hη
  obtain ⟨p, hp, hsmall⟩ := mixedSmallFraction 1
    (show 0 < min δ (min γ (1/16)) by positivity)
  rw [Nat.cast_one, mul_one, lt_min_iff] at hsmall
  refine ⟨p, hp, hsmall.1, ?_⟩
  let μ := convexMix p p.2.1 p.2.2 σ ξ
  rcases (State.normalizedTraceDistance_nonneg μ σ).eq_or_lt with hz | hd
  · exact ⟨0, hη, mixedRepair_of_distance_zero hz.symm⟩
  obtain ⟨κ, hκ, hr⟩ := hs μ hd ((mixedRay_distance σ ξ p).trans_lt hsmall.2)
  exact ⟨κ, hκ, mixedRepair_of_schmittSutter _ _ _ hr⟩

/-- One prescribed full-rank direction suffices to handle the whole neighborhood. -/
theorem MixedRayRepair.near {σ ξ : State (a × b)} (h : MixedRayRepair σ ξ)
    (hξ : ξ.matrix.PosDef) : SchmittSutterNear σ := by
  intro η hη
  obtain ⟨r, hr, hfloor⟩ := mixedEigenvalueFloor ξ hξ
  obtain ⟨q, hq, hcost⟩ := mixedSmallFraction (repairTeleportationCost a b) (half_pos hη)
  obtain ⟨p, hp, hpq, κ, hκ, hs⟩ := h _ (half_pos hη) _ hq
  have hpc := (mul_le_mul_of_nonneg_right hpq.le
    (Nat.cast_nonneg (α := ℝ) (repairTeleportationCost a b))).trans_lt hcost
  refine ⟨(p : ℝ) * r, mul_pos hp hr, fun μ _ hd ↦ ?_⟩
  have h₁ := mixedRepair_to_ray μ σ ξ hfloor p hp (lt_min_iff.mp hd).1.le
  exact ⟨_, by linarith, (h₁.then hs).schmittSutterLemma21⟩

theorem schmittSutterNear_iff_ray (σ ξ : State (a × b)) (hξ : ξ.matrix.PosDef) :
    SchmittSutterNear σ ↔ MixedRayRepair σ ξ :=
  ⟨fun h ↦ h.ray ξ, fun h ↦ h.near hξ⟩

end
end Decoupling.LOCC
