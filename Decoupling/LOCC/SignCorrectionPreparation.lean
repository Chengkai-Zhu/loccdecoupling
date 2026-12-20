import Decoupling.LOCC.SignCorrectionStock
import Decoupling.LOCC.ExactReplacement
import Decoupling.LOCC.EntanglementCost

/-!
# Physical preparation of the truncated weak stock

Weak pairs are prepared together by compressed teleportation. The high-angle
reserve is counted separately and is still available for the adaptive tree.
The substitution estimate applies to any subsequent channel on the stock,
including one that appends a fixed input and its reference.
-/

open QIT

namespace Decoupling.LOCC.WeakStock
noncomputable section

/-- Rank of the amplitude matrix bounds the Schmidt number of the associated state. -/
theorem schmidtNumber_le_amplitudeRank {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : PureVector (a × b)) :
    schmidtNumber ψ.state ≤ ψ.amplitudeMatrix.rank := by
  apply schmidtNumber_le_of_schmidtClass
  apply (schmidtClass_iff_pureDecomposition ψ.state).mpr
  refine ⟨1, fun _ ↦ 1, fun _ ↦ ψ, fun _ ↦ zero_le_one, fun _ ↦ ?_, by simp⟩
  rw [schmidtRank_eq_rank]
  exact le_rfl

/-- At most `⌈10000 M⌉` physical pairs are consumed by weak-stock preparation.
The budget bound also counts the two physical pairs for each high-angle request. -/
theorem exists_preparation {a b : Type} (gates : List (Gate a b)) {M δ : ℝ}
    (hM : m0 ≤ M) (hδ : 0 < δ) (hlog : Real.logb 2 (1 / δ) ≤ M) :
    let X := Slot (stockList M gates).length
    let k := ⌈10000 * M⌉₊
    ∃ (ψ : PureVector (X × X)) (P : MultiRoundLOCC (X × BellHalf k) (X × BellHalf k) X X),
      P.maxBellCost = 0 ∧ effectiveChannel k P = Channel.replacer ψ.state ∧
      preparationError k P (ideal (stockList M gates)).state ≤ δ / 2 ∧
      k + 2 * teleReserve M ≤ ⌈11000 * M⌉₊ := by
  obtain ⟨ψ, hr, herr, hcost⟩ := exists_truncated_stock gates hM hδ hlog
  obtain ⟨P, hP, heq⟩ := exists_compressedTeleportationProtocol_zeroCost _ ψ.state
    ((schmidtNumber_le_amplitudeRank ψ).trans hr)
  refine ⟨ψ, P, hP, heq, ?_, hcost⟩
  apply preparationError_le_of_forall _ _ _ (by positivity)
  intro σ
  unfold preparationErrorAt
  rw [heq, Channel.replacer_applyState, ← neg_sub, traceNorm_neg]
  exact herr

/-- A subsequent channel pays the preparation error only once. The ideal output
estimate can include the complete adaptive loop, including overflow. -/
theorem postprocess_error_le {a b z : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype z] [DecidableEq z]
    {k : ℕ} (P : MultiRoundLOCC (a × BellHalf k) (b × BellHalf k) a b)
    (σ ω : State (a × b)) (Φ : Channel (a × b) z) (τ : State z)
    {δ : ℝ} (hp : preparationError k P ω ≤ δ / 2)
    (hi : traceNorm ((Φ.applyState ω).matrix - τ.matrix) ≤ δ / 2) :
    traceNorm ((Φ.applyState ((effectiveChannel k P).applyState σ)).matrix - τ.matrix) ≤ δ := by
  let ξ := (effectiveChannel k P).applyState σ
  have hξ : traceNorm (ξ.matrix - ω.matrix) ≤ δ / 2 :=
    (preparationErrorAt_le_preparationError k P ω σ).trans hp
  have hc := Channel.normalizedTraceDistance_applyState_le Φ ξ ω
  unfold State.normalizedTraceDistance QIT.normalizedTraceDistance QIT.traceNormDistance at hc
  change traceNorm ((Φ.applyState ξ).matrix - τ.matrix) ≤ δ
  rw [← sub_add_sub_cancel (Φ.applyState ξ).matrix (Φ.applyState ω).matrix τ.matrix]
  exact (traceNorm_add_le _ _).trans (by linarith)

end
end Decoupling.LOCC.WeakStock
