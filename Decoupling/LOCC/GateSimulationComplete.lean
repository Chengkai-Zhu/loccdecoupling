import Decoupling.LOCC.SignCorrectionProtocol
import Decoupling.LOCC.SignCorrectionIdentity
import Decoupling.LOCC.GateSimulationAssembly

/-!
# Unconditional LOCC gate simulation

The adaptive protocol and the two identity branches use one numerical bound.
Taking natural ceilings also handles negative values of the signed budget
expression for large tolerances.
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.LOCC

private theorem identity_cap (M : ℝ) :
    ⌈SignCorrectionIdentity.C3 * M⌉₊ ≤ ⌈11000 * M⌉₊ := by
  unfold SignCorrectionIdentity.C3
  rcases le_total 0 M with h | h
  · exact Nat.ceil_mono (by linarith)
  · rw [Nat.ceil_eq_zero.mpr (by linarith : 2500 * M ≤ 0)]
    exact Nat.zero_le _

/-- A dimension-independent Bell bound for every finite list of rotations.
The tree is chosen before the reference system and input. -/
theorem signCorrection_hSim {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (gates : List (Gate a b)) {δ : ℝ} (hδ : 0 < δ)
    (hinv : ∀ g ∈ gates, g.2.1.IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      g.2.2.IsHermitian ∧ g.2.2 * g.2.2 = 1) :
    ∃ (k : ℕ) (P : MultiRoundLOCC (a × BellHalf k) (b × BellHalf k) a b),
      k ≤ ⌈11000 * (gateAngleSum gates + Real.logb 2 (1 / δ))⌉₊ ∧ P.maxBellCost ≤ k ∧
      ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (r × (a × b))),
        traceNorm ((((Channel.idChannel r).prod (effectiveChannel k P)).applyState τ).matrix -
          Matrix.kronecker (1 : CMatrix r) (gateProduct gates) * τ.matrix *
            (Matrix.kronecker (1 : CMatrix r) (gateProduct gates))ᴴ) ≤ δ := by
  rcases le_or_gt 2 δ with h | h
  · obtain ⟨k, P, hk, hp⟩ := SignCorrectionIdentity.exists_hSim_of_two_le gates hinv h
    exact ⟨k, P, hk.trans (identity_cap _), hp⟩
  rcases lt_or_ge (gateAngleSum gates + Real.logb 2 (1 / δ)) m0 with hM | hM
  · obtain ⟨k, P, hk, hp⟩ := SignCorrectionIdentity.exists_hSim_of_small_M gates hinv hδ h hM
    exact ⟨k, P, hk.trans (identity_cap _), hp⟩
  by_cases hn : Nonempty (a × b)
  · have : Nonempty a := hn.map Prod.fst
    have : Nonempty b := hn.map Prod.snd
    exact WeakStock.exists_loop_protocol gates hinv hδ h hM rfl
  refine ⟨0, identityProtocol 0, Nat.zero_le _, le_rfl, ?_⟩
  intro r _ _ τ
  exact (hn (τ.nonempty.map Prod.snd)).elim

/-- Lemma `sm:lem:simulation`. Both the Lie approximation and the adaptive
protocol are supplied internally. -/
theorem simulation_by_LOCC_unconditional :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
        (D : ℕ) (coef : Fin D → ℝ) (UA : Fin D → CMatrix a) (UB : Fin D → CMatrix b),
        (∀ j, UA j ∈ Matrix.unitaryGroup a ℂ) →
        (∀ j, UB j ∈ Matrix.unitaryGroup b ℂ) →
        ∀ (H : CMatrix (Prod a b)),
          H = ∑ j, (coef j : ℂ) • Matrix.kronecker (UA j) (UB j) →
          H.IsHermitian →
        ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
        ∃ (budget : ℕ)
          (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b),
          budget ≤ ⌈C * ((∑ j, |coef j|) + Real.logb 2 (1 / ε))⌉₊ ∧
          P.maxBellCost ≤ budget ∧
          ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (Prod r (Prod a b))),
            traceNorm ((((Channel.idChannel r).prod
                (effectiveChannel budget P)).applyState τ).matrix -
              Matrix.kronecker (1 : CMatrix r) (NormedSpace.exp (Complex.I • H)) * τ.matrix *
                (Matrix.kronecker (1 : CMatrix r) (NormedSpace.exp (Complex.I • H)))ᴴ) ≤ ε := by
  apply simulation_by_LOCC_of_hSim
  refine ⟨11000, by norm_num, ?_⟩
  intro a b _ _ _ _ D coef gates δ hδ hinv _
  exact signCorrection_hSim gates hδ hinv

end Decoupling.LOCC
