import Decoupling.LOCC.RepairRankCut

/-! Regression tests for the tensor error expansion. -/
open QIT Decoupling.LOCC.RepairRankCut
open scoped Matrix.Norms.L2Operator

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {m : ℕ}

example (A : Fin m → CMatrix (a × b)) (k : ℕ) (h : ∀ i, ‖A i‖ ≤ 1) :
    tensor A = cut A A k := by
  have he := cut_error A A k (δ := 0) le_rfl zero_le_one h (by simp)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using he))

example (A B : Fin m → CMatrix (a × b)) (h : ∀ i, ‖B i‖ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (he : ∀ i, ‖A i - B i‖ ≤ δ) :
    ‖tensor A - cut A B 0‖ ≤ 2 ^ m * δ := by
  simpa using cut_error A B 0 hδ hδ' h he

#print axioms tensor_succ
#print axioms norm_tensor
#print axioms tensor_expand
#print axioms norm_word_le
#print axioms cut_error
