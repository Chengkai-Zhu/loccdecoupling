import Decoupling.LOCC.SignCorrectionExact

/-! Exact single-gate tests at the weak cutoff and its negative. -/

open QIT Matrix Decoupling.LOCC

example {x : ℝ} (hx : x ≠ 0) {j : ℕ} (hj : |correctionAngle j x| ≤ 1 / 2) :
    j < ⌈Real.logb 2 (1 / (2 * |x|))⌉₊ + 1 :=
  (weak_stage_lt_groupOf hx hj).trans_le (groupOf_le_ceil_log hx)

example : groupOf (1 / 2) = 1 := by
  norm_num [groupOf, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

/-- At negative half angle the tree can use one weak pair and the two-pair fallback. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    ∃ P : MultiRoundLOCC (a × BellHalf 3) (b × BellHalf 3) a b,
      P.maxBellCost = 0 ∧
      ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (r × (a × b))),
        ((Channel.idChannel r).prod (effectiveChannel 3 P)).map τ.matrix =
          Matrix.kronecker (1 : CMatrix r) (rotationGate (-1 / 2) A B) * τ.matrix *
            (Matrix.kronecker (1 : CMatrix r) (rotationGate (-1 / 2) A B))ᴴ := by
  have h : groupOf (-1 / 2) = 1 := by
    norm_num [groupOf, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  have hP := exists_exact_sign_correction (-1 / 2) A B hA hA2 hB hB2
  rw [h] at hP
  exact hP

#print axioms Decoupling.LOCC.weak_stage_lt_groupOf
#print axioms Decoupling.LOCC.groupOf_le_ceil_log
#print axioms Decoupling.LOCC.SingleRotation.om_eq_zero
#print axioms Decoupling.LOCC.SingleRotation.exists_stock_protocol
#print axioms Decoupling.LOCC.exists_exact_sign_correction
