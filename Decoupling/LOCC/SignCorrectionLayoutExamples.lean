import Decoupling.LOCC.SignCorrectionLayout

/-! Regression tests for the local layout of the adaptive register. -/

open QIT Decoupling.LOCC Decoupling.LOCC.WeakStock

example : padSize 0 ([] : List (Gate Unit Unit)) = 0 := by
  norm_num [padSize, rootSize, teleReserve, stockList, hmax]

example : padSize 1 ([] : List (Gate Unit Unit)) = 1700 := by
  norm_num [padSize, rootSize, teleReserve, stockList, hmax, C1', C3]

example (x y : BellHalf 0) : (bellPureVector 0).amp (x, y) = 1 := by
  rw [← bell_prod]
  simp

example {a b : Type} (M : ℝ) (gates : List (Gate a b)) :
    ((layoutChannel M gates).prod (layoutChannel M gates)).applyState
      ((appendBellResource (2 * teleReserve M)).applyState (ideal (stockList M gates)).state) =
      (rootState M gates).cfg.pure.state :=
  rootCfg_layout M gates

example {a b : Type} (M : ℝ) (gates : List (Gate a b))
    (ψ : State (Slot (stockList M gates).length × Slot (stockList M gates).length))
    (δ : ℝ) (h : traceNorm (ψ.matrix - (ideal (stockList M gates)).state.matrix) ≤ δ / 2) :
    traceNorm ((((layoutChannel M gates).prod (layoutChannel M gates)).applyState
      ((appendBellResource (2 * teleReserve M)).applyState ψ)).matrix -
      (rootState M gates).cfg.pure.state.matrix) ≤ δ / 2 :=
  (layout_error_le M gates ψ).trans h

#print axioms Decoupling.LOCC.WeakStock.bell_prod
#print axioms Decoupling.LOCC.WeakStock.rootCfg_amp
#print axioms Decoupling.LOCC.WeakStock.both_pack_map
#print axioms Decoupling.LOCC.WeakStock.rootCfg_layout
#print axioms Decoupling.LOCC.WeakStock.layout_error_le
