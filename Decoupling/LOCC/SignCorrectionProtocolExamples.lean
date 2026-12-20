import Decoupling.LOCC.SignCorrectionProtocol

open QIT Decoupling.LOCC Decoupling.LOCC.WeakStock

example {a b : Type} (gates : List (Gate a b)) {M δ : ℝ}
    (hM : m0 ≤ M) (hδ : 0 < δ) (hlog : Real.logb 2 (1 / δ) ≤ M) :
    ∃ (k : ℕ) (Q : MultiRoundLOCC (BellHalf k) (BellHalf k)
      (Slot (rootSize M gates)) (Slot (rootSize M gates))),
      k ≤ ⌈11000 * M⌉₊ ∧ Q.maxBellCost = 0 ∧
      traceNorm ((Q.realization.applyState (bellResource k)).matrix -
        (rootCfg M gates).pure.state.matrix) ≤ δ / 2 :=
  exists_root_protocol gates hM hδ hlog

#print axioms Decoupling.LOCC.WeakStock.exists_from_bell
#print axioms Decoupling.LOCC.WeakStock.exists_root_protocol
#print axioms Decoupling.LOCC.WeakStock.exists_loop_protocol
