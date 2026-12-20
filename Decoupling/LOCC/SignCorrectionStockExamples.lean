import Decoupling.LOCC.SignCorrectionStock

/-! Regression tests for the weak stock, in the types used by the adaptive protocol. -/

open QIT Decoupling.LOCC Decoupling.LOCC.WeakStock

example {a b : Type} (gates : List (Gate a b)) (M : ℝ) :
    groups M (hmax gates) = stockList M gates := rfl

example (x y : Slot 0) : (ideal []).amp (x, y) = 1 := by
  rw [ideal_amp]
  simp

example (s : Slot 1) :
    coeff [1] s = weakPairAmp (1 / 2) (s 0, s 0) := by
  simp [coeff]

example (s : Slot 1) : Complex.normSq (coeff [1] s) = pairProb 1 (s 0) := by
  rw [normSq_coeff]
  simp [prob]

example {a b : Type} (gates : List (Gate a b)) (M δ : ℝ)
    (hM : m0 ≤ M) (hδ : 0 < δ) (he : M = gateAngleSum gates + Real.logb 2 (1 / δ))
    (hT : 0 ≤ gateAngleSum gates) :
    ∃ ψ : PureVector (Slot (stockList M gates).length × Slot (stockList M gates).length),
      ψ.amplitudeMatrix.rank ≤ 2 ^ ⌈10000 * M⌉₊ ∧
      traceNorm ((ideal (stockList M gates)).state.matrix - ψ.state.matrix) ≤ δ / 2 ∧
      ⌈10000 * M⌉₊ + 2 * teleReserve M ≤ ⌈11000 * M⌉₊ :=
  exists_truncated_stock gates hM hδ (by linarith)

#print axioms Decoupling.LOCC.WeakStock.normSq_coeff
#print axioms Decoupling.LOCC.WeakStock.ideal_amp
#print axioms Decoupling.LOCC.WeakStock.normSq_cutCoeff
#print axioms Decoupling.LOCC.WeakStock.truncated_rank_le
#print axioms Decoupling.LOCC.WeakStock.overlapSq_truncated
#print axioms Decoupling.LOCC.WeakStock.exists_truncated_stock
