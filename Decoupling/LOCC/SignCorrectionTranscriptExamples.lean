import Decoupling.LOCC.SignCorrectionTranscript
import Decoupling.LOCC.SignCorrectionSlot

/-! Request bounds from ideal reference-preserving parity transcripts. -/

open QIT Matrix Decoupling.LOCC Decoupling.LOCC.SignTranscript

variable {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype r] [DecidableEq r]

/-- A weak pair with initial angle 1/4 needs two wrong signs to reach teleportation. -/
example (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1)
    (τ : State (r × (a × b))) :
    (SignTranscript.run τ.matrix [((1 / 4, A, B), 1), ((1 / 2, A, B), 1)]).trace.re = 1 / 4 := by
  have h := trace_wrong_prefix (1 / 4) A B hA hA2 hB hB2 2 τ
  norm_num [List.range_succ, correctionAngle] at h
  exact h

example {x : ℝ} (hx : 0 < |x|) (hsmall : |x| ≤ 1 / 2) {h : ℕ}
    (hh : 1 ≤ h) (hh' : h ≤ groupOf x) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1)
    (τ : State (r × (a × b))) :
    (SignTranscript.run τ.matrix ((List.range (groupOf x - h)).map
      fun i ↦ ((correctionAngle i x, A, B), 1))).trace.re ≤ (2 : ℝ) ^ (h + 1) * |x| := by
  rw [trace_wrong_prefix x A B hA hA2 hB hB2]
  exact request_prob_le hx hsmall hh hh'

example {x : ℝ} (hx : 0 < |x|) (hsmall : |x| ≤ 1 / 2) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1)
    (τ : State (r × (a × b))) :
    (SignTranscript.run τ.matrix ((List.range (groupOf x)).map
      fun i ↦ ((correctionAngle i x, A, B), 1))).trace.re ≤ 2 * |x| := by
  rw [trace_wrong_prefix x A B hA hA2 hB hB2, ← inv_pow]
  exact tele_request_prob_le hx hsmall

#print axioms Decoupling.LOCC.SignTranscript.branch_smul_state
#print axioms Decoupling.LOCC.SignTranscript.trace_run
#print axioms Decoupling.LOCC.SignTranscript.trace_wrong_prefix
