import Decoupling.Converse.SpectralCut
import QIT.States.Geometry.FidelityConcavity
import QIT.States.Geometry.PurifiedDistance

/-!
# Simultaneous domination inside a purified-distance ball

If every effect admits a nearby state whose expectation is below the prescribed
bound, a single nearby state satisfies all these inequalities simultaneously.
Sion's theorem swaps the order of choices.
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.Converse

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Matrix representatives of a normalized purified-distance ball form a convex set. -/
theorem convex_purifiedBall_matrices (α : State X) (q : ℝ) :
    Convex ℝ ((fun ξ : State X ↦ ξ.matrix) '' {ξ | α.purifiedBall q ξ}) := by
  rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨ζ, hζ, rfl⟩ x y hx hy hxy
  have hx1 : x ≤ 1 := by linarith
  let ω := State.convexCombination x ξ ζ hx hx1
  refine ⟨ω, ?_, ?_⟩
  · have hmin := State.fidelity_convexCombination_right_ge_min α ξ ζ x hx hx1
    have hmono : ∀ σ : State X, α.fidelity σ ≤ α.fidelity ω → α.purifiedBall q σ →
        α.purifiedBall q ω := by
      intro σ hf hσ
      rw [State.purifiedBall_eq, State.purifiedDistance_eq,
        State.squaredFidelity_eq_fidelity_sq] at hσ ⊢
      exact (Real.sqrt_le_sqrt (sub_le_sub_left
        (pow_le_pow_left₀ (State.fidelity_nonneg α σ) hf 2) 1)).trans hσ
    rcases min_le_iff.mp hmin with h|h
    · exact hmono ξ h hξ
    · exact hmono ζ h hζ
  · have hy' : 1 - x = y := by linarith
    ext i j
    simp only [ω, State.convexCombination_matrix, hy', Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul]

/-- Turn pointwise effect estimates into one operator bound on a normalized state. -/
theorem exists_dominated_in_purifiedBall (α : State X) {q : ℝ} (hq : 0 ≤ q) (B : CMatrix X)
    (hB : B.IsHermitian)
    (h : ∀ Q : CMatrix X, 0 ≤ Q → Q ≤ 1 → ∃ ξ : State X,
      ξ.purifiedDistance α ≤ q ∧ payoff ξ Q ≤ (B * Q).trace.re) :
    ∃ ξ : State X, ξ.purifiedDistance α ≤ q ∧ ξ.matrix ≤ B := by
  let S : Set (CMatrix X) := (fun ξ : State X ↦ ξ.matrix) '' {ξ | α.purifiedBall q ξ}
  let E := feasibleEffects α 1
  let f := fun M Q : CMatrix X ↦ ((M - B) * Q).trace.re
  have hS : Convex ℝ S := convex_purifiedBall_matrices α q
  have hSne : S.Nonempty := ⟨α.matrix, α, α.purifiedBall_self_of_nonneg hq, rfl⟩
  have hSk : IsCompact S := (α.purifiedBall_isCompact q).image State.continuous_matrix
  have hE : Convex ℝ E := convex_feasibleEffects α 1
  have hconv : ∀ Q, ConvexOn ℝ S (fun M ↦ f M Q) := by
    intro Q
    refine ⟨hS, ?_⟩
    intro M _ N _ x y _ _ hxy
    have heq : x • M + y • N - B = x • (M - B) + y • (N - B) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hxy, one_smul]
    simp only [f, heq, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Complex.add_re, Complex.smul_re, le_refl]
  have hconc : ∀ M, ConcaveOn ℝ E (f M) := by
    intro M
    refine ⟨hE, ?_⟩
    intro Q _ R _ x y _ _ _
    simp only [f, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Complex.add_re, Complex.smul_re, le_refl]
  have hleft : ∀ Q, Continuous (fun M ↦ f M Q) := fun Q ↦
    Complex.continuous_re.comp (Continuous.matrix_trace
      ((continuous_id.sub continuous_const).matrix_mul continuous_const))
  have hright : ∀ M, Continuous (f M) := fun M ↦
    Complex.continuous_re.comp (Continuous.matrix_trace (continuous_const.matrix_mul continuous_id))
  obtain ⟨M, ⟨ξ, hξ, rfl⟩, Q, hQ, hs⟩ := Sion.exists_isSaddlePointOn (f := f)
    hSne hS hSk (fun Q _ ↦ (hleft Q).continuousOn.lowerSemicontinuousOn)
    (fun Q _ ↦ (hconv Q).quasiconvexOn) hE (feasibleEffects_nonempty α zero_le_one)
    (isCompact_feasibleEffects α 1) (fun M _ ↦ (hright M).continuousOn.upperSemicontinuousOn)
    (fun M _ ↦ (hconc M).quasiconcaveOn)
  obtain ⟨ζ, hζ, hζQ⟩ := h Q hQ.1 hQ.2.1
  have hζS : ζ.matrix ∈ S :=
    ⟨ζ, (State.purifiedBall_eq α ζ q).mpr ((State.purifiedDistance_comm α ζ) ▸ hζ), rfl⟩
  refine ⟨ξ, ?_, sub_nonpos.mp (nonpos_of_trace_effects (ξ.pos.isHermitian.sub hB) ?_)⟩
  · rw [State.purifiedDistance_comm]
    exact (State.purifiedBall_eq α ξ q).mp hξ
  intro T hT hT1
  have hTE : T ∈ E := ⟨hT, hT1, by rw [sub_self]; exact payoff_nonneg α hT⟩
  refine (hs _ hζS _ hTE).trans ?_
  dsimp only [f]
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  exact sub_nonpos.mpr hζQ

end

end Decoupling.Converse
