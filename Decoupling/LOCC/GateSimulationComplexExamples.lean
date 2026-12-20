import Decoupling.LOCC.GateSimulationComplex

/-! Tests for the phase reduction and the real-valued Bell bound. -/

open QIT Matrix Decoupling.LOCC
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

-- Include one zero term and opposite imaginary phases in a Hermitian sum.
example :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
        (ε : ℝ), 0 < ε → ε < 1 / 2 →
        ∃ (k : ℕ) (P : MultiRoundLOCC (a × BellHalf k) (b × BellHalf k) a b),
          (k : ℝ) ≤ C * (2 + Real.logb 2 (1 / ε)) ∧ P.maxBellCost ≤ k ∧
          ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (r × (a × b))),
            traceNorm ((((Channel.idChannel r).prod (effectiveChannel k P)).applyState τ).matrix -
              τ.matrix) ≤ ε := by
  obtain ⟨C, hc, h⟩ := simulation_by_LOCC_complex
  refine ⟨C, hc, ?_⟩
  intro a b _ _ _ _ ε hε hε'
  let z : Fin 3 → ℂ := ![Complex.I, -Complex.I, 0]
  obtain ⟨k, P, hk, hp, herr⟩ := h a b 3 z (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ by simp) (fun _ ↦ by simp) 0 (by simp [Fin.sum_univ_three, z])
    Matrix.isHermitian_zero ε hε hε'
  refine ⟨k, P, ?_, hp, fun r _ _ τ ↦ ?_⟩
  · simpa [Fin.sum_univ_three, z, one_add_one_eq_two] using hk
  · simpa [Matrix.kronecker, Matrix.one_kronecker_one] using herr r τ

#print axioms Decoupling.LOCC.simulation_by_LOCC_complex
