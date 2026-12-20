import Decoupling.LOCC.FlaggedDephase

open QIT Decoupling.LOCC

/-- The dephased input has the binary relative entropy formula. -/
example (ξ : State (Fin 3 × Fin 3))
    (hξ : Matrix.Supports ξ.matrix (flaggedQutritState flaggedHalfParameter).matrix) :
    ∃ q : unitInterval,
      ((flaggedDephase.prod (Channel.idChannel (Fin 3))).applyState ξ).relativeEntropy
          (flaggedQutritState flaggedHalfParameter) =
        ((1 - Decoupling.Probability.binaryEntropy2 (q:ℝ) : ℝ) : EReal) := by
  obtain ⟨q, hq⟩ := flaggedDephase_image ξ hξ
  exact ⟨q, hq.symm ▸ relativeEntropy_flaggedQutritState_flaggedHalfParameter q⟩

#print axioms Decoupling.LOCC.FlaggedDephase.supported_matrix
#print axioms Decoupling.LOCC.flaggedDephase_image
