import Decoupling.LOCC.SignCorrectionNielsen
import Decoupling.LOCC.SignCorrectionProtocol

/-! Separate resource truncation and overflow bounds at the gate simulator's
internal tolerance. The approximation of the exponential uses the remaining
third of the requested error. -/

open QIT Matrix
namespace Decoupling.LOCC
noncomputable section

/-- With internal tolerance ε/3, the probability of overflow is at most ε/12.
The prepared resource and the overflow contribution each cost at most ε/6 in
full trace norm. The bound on k includes the exact teleportation reserve. -/
theorem signCorrection_error_components {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b]
    (gates : List (Gate a b)) {ε : ℝ} (he : 0 < ε) (he' : ε < 1 / 2)
    (hinv : ∀ g ∈ gates, g.2.1.IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      g.2.2.IsHermitian ∧ g.2.2 * g.2.2 = 1) :
    let M := gateAngleSum gates + Real.logb 2 (1 / (ε / 3))
    let st := rootState M gates
    om st ≤ ε / 12 ∧
    (∃ (k : ℕ) (Q : MultiRoundLOCC (BellHalf k) (BellHalf k)
      (Slot (rootSize M gates)) (Slot (rootSize M gates))),
      k ≤ ⌈11000 * M⌉₊ ∧ Q.maxBellCost = 0 ∧
      traceNorm ((Q.realization.applyState (bellResource k)).matrix -
        st.cfg.pure.state.matrix) ≤ ε / 6) ∧
    ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (r × (a × b))),
      let U := Matrix.kronecker (1 : CMatrix r) (gateProduct gates)
      traceNorm (((Channel.idChannel r).prod (loopTree st hinv).realization).map
        (inOf τ.matrix st.cfg.pure.state.matrix) - U * τ.matrix * Uᴴ) ≤ ε / 6 := by
  intro M st
  have ha : 0 ≤ gateAngleSum gates := by
    clear hinv st M
    induction gates with
    | nil => exact le_rfl
    | cons g gs ih => exact add_nonneg (abs_nonneg _) ih
  have hlog : 1 ≤ Real.logb 2 (1 / (ε / 3)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one,
      le_div_iff₀ (by positivity)]
    linarith
  have hM : m0 ≤ M := by unfold m0 M; linarith
  have ho : om st ≤ ε / 12 :=
    (overflow_root_le M gates hM rfl (by positivity : 0 < ε / 3) (by linarith)).trans
      (by linarith)
  refine ⟨ho, ?_, ?_⟩
  · obtain ⟨k,Q,hk,hQ,herr⟩ := WeakStock.exists_root_protocol gates hM
      (by positivity : 0 < ε / 3) (by unfold M; linarith)
    exact ⟨k,Q,hk,hQ,herr.trans (by linarith)⟩
  · intro r _ _ τ
    have hl := loopTree_error_le st hinv τ
    rw [show st.idealUnitary = gateProduct gates from rootState_idealUnitary M gates] at hl
    exact hl.trans (by linarith)

end
end Decoupling.LOCC
