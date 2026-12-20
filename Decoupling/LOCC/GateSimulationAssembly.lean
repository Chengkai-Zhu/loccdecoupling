import Decoupling.LOCC.GateSimulationInvolution
import Decoupling.LOCC.GateSimulationLie

/-!
# Discharging `hLie`: Lemma `sm:lem:simulation` conditional on `hSim` alone

This file is the glue between the two modules that prove the pieces of the explicit
`hLie` hypothesis of `Decoupling.LOCC.simulation_by_LOCC`:

* `Decoupling.LOCC.GateSimulationInvolution` (`exists_involutionExpansion`): a Hermitian
  `H = ∑ j, coef j • (UA j ⊗ UB j)` with unitary factors is a real combination
  `H = ∑ i, c i • (A i ⊗ B i)` of tensors of Hermitian involutions with
  `∑ i, |c i| ≤ 2 * ∑ j, |coef j|`;
* `Decoupling.LOCC.GateSimulationLie` (`exists_gateProduct_approx_exp`): for such an
  expansion and any `0 < δ`, a gate list with involution factors, total absolute angle at
  most `∑ i, |c i|` and
  `(gateProduct gates − exp (I • H))ᴴ (gateProduct gates − exp (I • H)) ≤ δ² • 1`.

Exported results:

* `exists_hLie_gates` — the `hLie` witness, with `δ = ε / 6`;
* `simulation_by_LOCC_of_hSim` — `simulation_by_LOCC` with `hLie` discharged, so that the
  only remaining hypothesis is `hSim`, the paper's adaptive protocol (issues #39–#41).
  The exported constant is `3 * C₁`, as in `simulation_by_LOCC`.

This file does not touch the protocol and does not close issue #17.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator

open QIT

namespace Decoupling.LOCC

/-- **The `hLie` witness (step 1 of Lemma `sm:lem:simulation`).** A Hermitian
`H = ∑ j, coef j • (UA j ⊗ UB j)` with unitary factors has a finite list of rotation
gates with Hermitian-involution factors, total absolute angle at most `2 * ∑ j, |coef j|`,
whose product is `ε / 6`-close to `exp (I • H)` in the Loewner form of `hLie`.

The proof instantiates the involution expansion `exists_involutionExpansion`
(`H = ∑ i, c i • (A i ⊗ B i)` with `∑ i, |c i| ≤ 2 * ∑ j, |coef j|`) and then the Lie
product formula `exists_gateProduct_approx_exp` with `δ = ε / 6`, and chains the two angle
bounds. -/
theorem exists_hLie_gates (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (D : ℕ) (coef : Fin D → ℝ)
    (UA : Fin D → CMatrix a) (UB : Fin D → CMatrix b)
    (hUA : ∀ j, UA j ∈ Matrix.unitaryGroup a ℂ)
    (hUB : ∀ j, UB j ∈ Matrix.unitaryGroup b ℂ)
    (H : CMatrix (Prod a b))
    (hH : H = ∑ j, (coef j : ℂ) • Matrix.kronecker (UA j) (UB j))
    (hHerm : H.IsHermitian) (ε : ℝ) (hε : 0 < ε) :
    ∃ gates : List (Gate a b),
      (∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
        (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) ∧
      gateAngleSum gates ≤ 2 * (∑ j, |coef j|) ∧
      (gateProduct gates - NormedSpace.exp (Complex.I • H))ᴴ *
          (gateProduct gates - NormedSpace.exp (Complex.I • H)) ≤
        ((ε / 6) ^ 2 : ℝ) • (1 : CMatrix (Prod a b)) := by
  obtain ⟨m, c, A, B, hinv, hK, hsum⟩ :=
    exists_involutionExpansion a b D coef UA UB hUA hUB H hH hHerm
  obtain ⟨gates, hginv, hangle, hclose⟩ :=
    exists_gateProduct_approx_exp a b m c A B hinv H hK (ε / 6) (by linarith)
  exact ⟨gates, hginv, le_trans hangle hsum, hclose⟩

/-- **Lemma `sm:lem:simulation` (Simulation by LOCC), conditional on `hSim` alone.**
`simulation_by_LOCC` with its `hLie` hypothesis discharged by `exists_hLie_gates`: the only
remaining hypothesis is `hSim`, the paper's adaptive sign-correction protocol (steps 2–4,
issues #39–#41), with its uniform constant `C₁ ≥ 1`.  The exported constant is `3 * C₁`,
as in `simulation_by_LOCC`.

Let `H = ∑_{j=1}^D a_j U_j^A ⊗ U_j^B` be Hermitian, with unitary factors, and
`S = ∑ j, |a_j|`.  For `0 < ε < 1/2`, a trace-preserving LOCC protocol implements `e^{iH}`
to full trace-norm error at most `ε` on every joint input with a finite reference, using at
most `⌈C (S + log₂(1/ε))⌉₊` Bell pairs in every run, with `C` independent of the local
dimensions and of `D`. -/
theorem simulation_by_LOCC_of_hSim
    -- Steps 2–4: the adaptive sign-correction protocol with the doubling loop,
    -- the group/overflow bookkeeping and the Rényi truncation of the stock.
    -- One numerical constant `C₁ ≥ 1` works uniformly for every choice of local
    -- dimensions, coefficient list, gate list and target error.
    (hSim : ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
        (D : ℕ) (coef : Fin D → ℝ) (gates : List (Gate a b)) (δ : ℝ), 0 < δ →
        (∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
          (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) →
        gateAngleSum gates ≤ 2 * (∑ j, |coef j|) →
        ∃ (budget : ℕ)
          (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b),
          budget ≤ ⌈C₁ * (gateAngleSum gates + Real.logb 2 (1 / δ))⌉₊ ∧
          P.maxBellCost ≤ budget ∧
          ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (Prod r (Prod a b))),
            traceNorm ((((Channel.idChannel r).prod
                (effectiveChannel budget P)).applyState τ).matrix -
              Matrix.kronecker (1 : CMatrix r) (gateProduct gates) * τ.matrix *
                (Matrix.kronecker (1 : CMatrix r) (gateProduct gates))ᴴ) ≤ δ) :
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
  obtain ⟨C, hC, hbody⟩ := simulation_by_LOCC hSim
  exact ⟨C, hC, fun a b _ _ _ _ D coef UA UB hUA hUB H hH hHerm ε hε0 hε1 =>
    hbody a b D coef UA UB hUA hUB H hH hHerm ε hε0 hε1
      (exists_hLie_gates a b D coef UA UB hUA hUB H hH hHerm ε hε0)⟩

end Decoupling.LOCC
