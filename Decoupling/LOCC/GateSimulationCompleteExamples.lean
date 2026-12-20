import Decoupling.LOCC.GateSimulationComplete

open QIT Matrix Decoupling.LOCC
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

-- Zero total angle and large tolerance give a zero physical budget.
example (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    ∃ (k : ℕ) (P : MultiRoundLOCC (a × BellHalf k) (b × BellHalf k) a b),
      k = 0 ∧ P.maxBellCost = 0 := by
  obtain ⟨k, P, hk, hp, _⟩ := signCorrection_hSim ([] : List (Gate a b))
    (δ := 2) (by norm_num) (by simp)
  rw [gateAngleSum, one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at hk
  norm_num at hk
  rw [Nat.ceil_eq_zero.mpr (by norm_num : (-11000 : ℝ) ≤ 0)] at hk
  exact ⟨k, P, by omega, by omega⟩

-- Keep the universal constant outside all dimensions and inputs.
example :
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
  simulation_by_LOCC_unconditional

#print axioms Decoupling.LOCC.signCorrection_hSim
#print axioms Decoupling.LOCC.simulation_by_LOCC_unconditional
