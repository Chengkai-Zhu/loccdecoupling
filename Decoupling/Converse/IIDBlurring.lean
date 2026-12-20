import Decoupling.Converse.LocalizationComparison
import Decoupling.Converse.LocalizationChannel

/-!
# A fixed-tolerance blurring bound for separable alternatives

For each positive block length we choose one channel before the nearby state.
On the purification space a shifted average of local tests has its top
eigenvalue separated by the reciprocal block length. Chebyshev filtering
therefore takes order square-root many steps at fixed accuracy. Each step
is dominated after tracing out the reference by a separability-preserving
channel at a dimension-dependent cost.
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.Converse
open LocalizationPolynomial
noncomputable section

/-- One separability-preserving channel works on the full ball, at every
positive block length. The bound is uniform at fixed local product dimension. -/
theorem exists_iid_blurring (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (ρ : State (a × b)), dimAB a b = d → ∀ j : ℕ, 1 ≤ j →
      ∃ Ω : Channel (LocalizationPair a b j) (LocalizationPair a b j),
        (∀ σ, IsSeparable σ → IsSeparable (Ω.applyState σ)) ∧
        ∀ ξ : State (LocalizationPair a b j),
          ξ.purifiedDistance (ρ.tensorPowerBipartite j) ≤ Real.sqrt (1 - etaOf d) →
          (((ρ.tensorPowerBipartite j).matrix -
            (2 ^ (K * Real.sqrt ((j : ℝ) * Real.logb 2 (1 / etaOf d))) : ℝ) •
              (Ω.applyState ξ).matrix)⁺).trace.re ≤ 2 * etaOf d := by
  obtain ⟨C, hc, hdeg⟩ := exists_degree (etaOf_pos d)
  let R := max 1 ((d : ℝ)^2)
  have hr : 1 ≤ R := le_max_left _ _
  obtain ⟨K, hk, hcost⟩ := localization_cost d (4*R) C (by linarith) hc
  refine ⟨K, hk, ?_⟩
  intro a b _ _ _ _ ρ hd j hj
  obtain ⟨k, hsize, hf, hε⟩ := hdeg j hj
  have hL := hcost j hj k hsize
  have hη1 : etaOf d ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  cases j with
  | zero => omega
  | succ m =>
    refine exists_localized_channel hj _ _ (localizationPurification_purifies ρ (m+1))
      (localizationProj ρ) (localizationProj_isHermitian ρ)
      (localizationProj_idempotent ρ) (localizationProj_commute ρ)
      (projectionIntersection_localizationProj ρ m) hr ?_ (etaOf_pos d) hη1 hf hε hL
    intro i
    obtain ⟨Ψ, hs, hΨ⟩ := exists_iid_site ρ i
    refine ⟨Ψ, hs, fun Z hz ↦ (hΨ Z hz).trans ?_⟩
    have hpos := (Channel.traceOutLeft _ _).mapsPositive Z (Matrix.nonneg_iff_posSemidef.mp hz)
    exact smul_le_smul_of_nonneg_right (by rw [hd]; exact le_max_right _ _)
      (Ψ.mapsPositive _ hpos).nonneg

/-- The channel bound at the finite threshold required for smoothing. -/
theorem exists_blurringBound (d : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ BlurringBound d K := by
  obtain ⟨K, hk, hb⟩ := exists_iid_blurring d
  refine ⟨K, hk, ?_⟩
  intro a b _ _ _ _ ρ hd j hj ξ hξ
  have ht : 0 < smoothingThreshold d := by unfold smoothingThreshold; positivity
  have hj1 : 1 ≤ j := ht.trans_le hj
  obtain ⟨Ω, hs, hΩ⟩ := hb a b ρ hd j hj1
  exact ⟨Ω, hs, hΩ ξ hξ⟩

/-- Both of the smoothing estimates used by the converse, with no postulates. -/
def iidSmoothingEstimate (d : ℕ) : GLSmoothingEstimate d :=
  let h := exists_blurringBound d
  glSmoothingEstimate_of_blurring h.choose h.choose_spec.1 h.choose_spec.2

end
end Decoupling.Converse
