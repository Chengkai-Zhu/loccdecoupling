import Decoupling.LOCC.SignCorrectionErrors

open QIT Decoupling.LOCC Decoupling.LOCC.WeakStock

-- A single Bell pair suffices for every pure two-qubit target.
example (ψ : PureVector (Fin 2 × Fin 2)) :
    SchmidtMajorizedBy (bellPureVector 1) ψ :=
  bell_schmidtMajorizedBy_of_rank 1 ψ
    ((Matrix.rank_le_card_width _).trans (by simp))

-- Rank-one targets work with no Bell pairs.
example (ψ : PureVector (Fin 2 × Fin 3)) (hr : ψ.amplitudeMatrix.rank = 1) :
    ∃ P : MultiRoundLOCC (BellHalf 0) (BellHalf 0) (Fin 2) (Fin 3),
      P.maxBellCost = 0 ∧ P.realization.applyState (bellResource 0) = ψ.state := by
  rw [bellResource_eq_bellPureVector]
  exact (nielsen_pureStateMajorization_iff _ _).mpr
    (bell_schmidtMajorizedBy_of_rank _ ψ (by simp [hr]))

-- The overflow bound also covers the empty gate list.
example (ε : ℝ) (he : 0 < ε) (h : ε < 1 / 2) :
    let gates : List (Gate (Fin 2) (Fin 2)) := []
    om (rootState (gateAngleSum gates + Real.logb 2 (1 / (ε / 3))) gates) ≤ ε / 12 :=
  (signCorrection_error_components ([] : List (Gate (Fin 2) (Fin 2))) he h (by simp)).1

#print axioms schmidtPrefix_one_of_rank_le
#print axioms bell_schmidtMajorizedBy_of_rank
#print axioms WeakStock.exists_nielsen_stock
#print axioms signCorrection_error_components
