import Decoupling.LOCC.GateSimulationComplex
import Decoupling.LOCC.SignCorrectionDepth
import Decoupling.LOCC.SignCorrectionErrors
import Decoupling.LOCC.SignCorrectionRank

/-! Statement contracts for fixed-budget simulation and the adaptive correction loop. -/

open QIT Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Decoupling.LOCC

theorem simulation_by_LOCC_complex_contract :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
        (D : ℕ) (coef : Fin D → ℂ) (UA : Fin D → CMatrix a) (UB : Fin D → CMatrix b),
        (∀ j, UA j ∈ Matrix.unitaryGroup a ℂ) →
        (∀ j, UB j ∈ Matrix.unitaryGroup b ℂ) →
        ∀ (H : CMatrix (a × b)),
          H = ∑ j, coef j • Matrix.kronecker (UA j) (UB j) →
          H.IsHermitian →
        ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
        ∃ (budget : ℕ)
          (P : MultiRoundLOCC (a × BellHalf budget) (b × BellHalf budget) a b),
          (budget : ℝ) ≤ C * ((∑ j, ‖coef j‖) + Real.logb 2 (1 / ε)) ∧
          P.maxBellCost ≤ budget ∧
          ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (r × (a × b))),
            traceNorm ((((Channel.idChannel r).prod
                (effectiveChannel budget P)).applyState τ).matrix -
              Matrix.kronecker (1 : CMatrix r) (NormedSpace.exp (Complex.I • H)) * τ.matrix *
                (Matrix.kronecker (1 : CMatrix r) (NormedSpace.exp (Complex.I • H)))ᴴ) ≤ ε :=
  @simulation_by_LOCC_complex

theorem exists_exact_sign_correction_contract {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    ∃ P : MultiRoundLOCC (a × BellHalf (groupOf x + 2)) (b × BellHalf (groupOf x + 2)) a b,
      P.maxBellCost = 0 ∧
      ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (r × (a × b))),
        ((Channel.idChannel r).prod (effectiveChannel (groupOf x + 2) P)).map τ.matrix =
          Matrix.kronecker (1 : CMatrix r) (rotationGate x A B) * τ.matrix *
            (Matrix.kronecker (1 : CMatrix r) (rotationGate x A B))ᴴ :=
  @exists_exact_sign_correction a b _ _ _ _ x A B hA hA2 hB hB2

theorem overflow_root_le_contract {a b : Type} (M : ℝ) (gates : List (Gate a b)) {δ : ℝ}
    (hM : m0 ≤ M) (hM_eq : M = gateAngleSum gates + Real.logb 2 (1 / δ))
    (hδ0 : 0 < δ) (hδ : δ < 2) : om (rootState M gates) ≤ δ / 4 :=
  @overflow_root_le a b M gates δ hM hM_eq hδ0 hδ

theorem signCorrection_error_components_contract {a b : Type} [Fintype a] [DecidableEq a]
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
        (inOf τ.matrix st.cfg.pure.state.matrix) - U * τ.matrix * Uᴴ) ≤ ε / 6 :=
  @signCorrection_error_components a b _ _ _ _ _ _ gates ε he he' hinv

namespace WeakStock

theorem truncated_rank_real_le_contract (l : List ℕ) (B : ℝ) (hd : discarded (prob l) B < 1) :
    ((truncated l B hd).amplitudeMatrix.rank : ℝ) ≤ (2 : ℝ) ^ B :=
  @truncated_rank_real_le l B hd

end WeakStock

theorem SingleRotation.rotation_stage_count_eq_contract {x : ℝ} (hx : x ≠ 0) :
    let n := ⌈Real.logb 2 (1 / (2 * |x|))⌉₊
    groupOf x + 1 = n + if |correctionAngle n x| = 1 / 2 then 2 else 1 :=
  SingleRotation.rotation_stage_count_eq hx

end Decoupling.LOCC
