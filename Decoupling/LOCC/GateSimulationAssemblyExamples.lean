import Decoupling.LOCC.GateSimulationAssembly

/-!
Regression checks for the assembly of the simulation lemma: the `hLie` witness
restated verbatim and on a concrete one-term qubit instance, and
`simulation_by_LOCC_of_hSim` restated verbatim with its single `hSim` hypothesis.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator

open QIT

namespace Decoupling.LOCC

#check exists_hLie_gates
#check simulation_by_LOCC_of_hSim

/-- The `hLie` witness, restated verbatim. -/
example (a b : Type) [Fintype a] [DecidableEq a]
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
        ((ε / 6) ^ 2 : ℝ) • (1 : CMatrix (Prod a b)) :=
  exists_hLie_gates a b D coef UA UB hUA hUB H hH hHerm ε hε

/-- A concrete instance on two qubits: `H = ½ (𝕀 ⊗ 𝕀)`, `ε = 1/4`, so the
product is `1/24`-close to `exp(iH)` in the `hLie` form. -/
example :
    ∃ gates : List (Gate (Fin 2) (Fin 2)),
      (∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
        (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) ∧
      gateAngleSum gates ≤ 2 * ∑ _j : Fin 1, |(1 / 2 : ℝ)| ∧
      (gateProduct gates - NormedSpace.exp (Complex.I •
          ((1 / 2 : ℂ) • Matrix.kronecker (1 : CMatrix (Fin 2)) (1 : CMatrix (Fin 2)))))ᴴ *
        (gateProduct gates - NormedSpace.exp (Complex.I •
          ((1 / 2 : ℂ) • Matrix.kronecker (1 : CMatrix (Fin 2)) (1 : CMatrix (Fin 2))))) ≤
        ((1 / 4 / 6 : ℝ) ^ 2) • (1 : CMatrix (Fin 2 × Fin 2)) := by
  refine exists_hLie_gates (Fin 2) (Fin 2) 1 (fun _ => 1 / 2) (fun _ => 1) (fun _ => 1)
    (fun _ => by simp) (fun _ => by simp)
    ((1 / 2 : ℂ) • Matrix.kronecker (1 : CMatrix (Fin 2)) (1 : CMatrix (Fin 2))) (by simp) ?_
    (1 / 4) (by norm_num)
  have hk : (Matrix.kronecker (1 : CMatrix (Fin 2)) (1 : CMatrix (Fin 2))).IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hk.eq]
  simp

/-- `simulation_by_LOCC_of_hSim`, restated verbatim: `hSim` is the only
hypothesis. -/
example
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
                (Matrix.kronecker (1 : CMatrix r) (NormedSpace.exp (Complex.I • H)))ᴴ) ≤ ε :=
  simulation_by_LOCC_of_hSim hSim

end Decoupling.LOCC
