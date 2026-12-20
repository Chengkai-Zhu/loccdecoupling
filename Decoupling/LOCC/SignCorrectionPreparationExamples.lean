import Decoupling.LOCC.SignCorrectionPreparation

/-! Interface checks for the joint preparation of the weak slots. -/

open QIT Decoupling.LOCC Decoupling.LOCC.WeakStock

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : PureVector (a × b)) (k : ℕ) (h : ψ.amplitudeMatrix.rank ≤ 2 ^ k) :
    ∃ P : MultiRoundLOCC (a × BellHalf k) (b × BellHalf k) a b,
      P.maxBellCost = 0 ∧ effectiveChannel k P = Channel.replacer ψ.state :=
  exists_compressedTeleportationProtocol_zeroCost k _ ((schmidtNumber_le_amplitudeRank ψ).trans h)

example {a b : Type} (gates : List (Gate a b)) {M δ : ℝ}
    (hM : m0 ≤ M) (hδ : 0 < δ) (hlog : Real.logb 2 (1 / δ) ≤ M) :
    let X := Slot (stockList M gates).length
    ∃ (k : ℕ) (P : MultiRoundLOCC (X × BellHalf k) (X × BellHalf k) X X),
      P.maxBellCost = 0 ∧ preparationError k P (ideal (stockList M gates)).state ≤ δ / 2 ∧
      k + 2 * teleReserve M ≤ ⌈11000 * M⌉₊ := by
  obtain ⟨_, P, hP, _, herr, hcost⟩ := exists_preparation gates hM hδ hlog
  exact ⟨_, P, hP, herr, hcost⟩

#print axioms Decoupling.LOCC.exists_compressedTeleportationProtocol_zeroCost
#print axioms Decoupling.LOCC.WeakStock.schmidtNumber_le_amplitudeRank
#print axioms Decoupling.LOCC.WeakStock.exists_preparation
#print axioms Decoupling.LOCC.WeakStock.postprocess_error_le
