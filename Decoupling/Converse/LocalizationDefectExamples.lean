import Decoupling.Converse.LocalizationDefect

/-! Exact-projection and fixed-tolerance smoothing checks for localization. -/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QIT Matrix Decoupling.Converse

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

example (Φ : Channel X Y) (θ ψ : PureVector X) {η : ℝ} (hη : 0 < η)
    (hov : η ≤ θ.overlapSq ψ) :
    (((Φ.applyState θ.state).matrix -
      (2 / η) • Φ.map (θ.state.matrix * ψ.state.matrix * θ.state.matrixᴴ))⁺).trace.re ≤ 0 := by
  simpa using channel_localization_defect Φ θ ψ θ.state.matrix hη hov
    (by simp : ‖θ.state.matrix - θ.state.matrix‖ ≤ 0)

example (Φ : Channel X Y) (θ ψ : PureVector X) (K : CMatrix X) {d : ℕ} (hd : 2 ≤ d)
    (hov : etaOf d ≤ θ.overlapSq ψ) (hK : ‖K - θ.state.matrix‖ ≤ etaOf d) :
    ∃ ξ : State Y, ξ.purifiedDistance (Φ.applyState θ.state) ≤ Real.sqrt (2 * etaOf d) ∧
      ξ.matrix ≤ (1 / (1 - 2 * etaOf d)) •
        ((2 / etaOf d) • Φ.map (K * ψ.state.matrix * Kᴴ)) := by
  have hη := etaOf_pos d
  have hp := Φ.mapsPositive _ (ψ.state.pos.mul_mul_conjTranspose_same K)
  refine exists_substate_of_positive_defect _ _ (smul_nonneg (by positivity) hp.nonneg)
    (by linarith [etaOf_le_inv32 hd]) ?_
  exact (channel_localization_defect Φ θ ψ K hη hov hK).trans_eq (by field_simp)

#print axioms Decoupling.Converse.exists_localization_defect
#print axioms Decoupling.Converse.channel_localization_defect
