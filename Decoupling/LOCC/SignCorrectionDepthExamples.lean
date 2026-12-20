import Decoupling.LOCC.SignCorrectionDepth
import Decoupling.LOCC.SignCorrectionTranscript

/-! Saturation at the cutoff, including the probability of reaching the exact branch. -/

open QIT Matrix Decoupling.LOCC Decoupling.LOCC.SingleRotation

example :
    groupOf (1 / 2) + 1 = ⌈Real.logb 2 (1 / (2 * |(1 / 2 : ℝ)|))⌉₊ + 2 := by
  have h := rotation_stage_count_eq (x := 1 / 2) (by norm_num)
  norm_num [correctionAngle] at h ⊢
  exact h

/-- The first sign is wrong with probability 1/2. The requested correction then has
magnitude 1 and is implemented by the exact branch, taking a second rotation stage. -/
example {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype r] [DecidableEq r] (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1)
    (τ : State (r × (a × b))) :
    |correctionAngle 0 (1 / 2)| = 1 / 2 ∧
    (SignTranscript.run τ.matrix [((1 / 2, A, B), 1)]).trace.re = 1 / 2 ∧
    1 / 2 < |correctionAngle 1 (1 / 2)| := by
  have h := SignTranscript.trace_wrong_prefix (1 / 2) A B hA hA2 hB hB2 1 τ
  norm_num [List.range_succ, correctionAngle] at h ⊢
  exact h

#print axioms Decoupling.LOCC.SingleRotation.weak_stage_iff
#print axioms Decoupling.LOCC.SingleRotation.rotation_stage_count_eq
#print axioms Decoupling.LOCC.SingleRotation.rotation_stage_bound
