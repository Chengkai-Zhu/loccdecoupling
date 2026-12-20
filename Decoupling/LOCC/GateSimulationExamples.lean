import Decoupling.LOCC.GateSimulationComplex

/-!
Regression checks for the proved gate-simulation helpers.

Check the conditional reduction and instantiate the unconditional theorem
on one nontrivial term. The same example tests the exact two-pair branch.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix

open QIT

namespace Decoupling.LOCC

#check rotationGate
#check unitaryChannel
#check unitaryChannel_map
#check Gate
#check gateProduct
#check gateAngleSum
#check rotationGate_mem_unitaryGroup
#check traceNorm_kronecker_conj_sub_le
#check exists_zeroCost_protocol_of_schmidtMajorizedBy_localPhase
#check exists_exact_stockPreparation
#check gateProduct_mem_unitaryGroup
#check simulation_by_LOCC

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (A : CMatrix a) (B : CMatrix b) : rotationGate 0 A B = 1 := by
  simp [rotationGate]

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    gateProduct ([] : List (Gate a b)) = 1 := rfl

example {a b : Type} : gateAngleSum ([] : List (Gate a b)) = 0 := rfl

open scoped Matrix.Norms.L2Operator

private theorem z_hermitian : weakSignPhase.IsHermitian := by
  rw [weakSignPhase, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [IsSelfAdjoint]

private theorem z_square : weakSignPhase * weakSignPhase = 1 := by
  rw [weakSignPhase, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp

private noncomputable abbrev zzHamiltonian : CMatrix (Fin 2 × Fin 2) :=
  (3 / 4 : ℂ) • Matrix.kronecker weakSignPhase weakSignPhase

/-- One-term Hamiltonian 3 Z ⊗ Z / 4. The protocol precedes every reference and input. -/
example :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ (k : ℕ) (P : MultiRoundLOCC (Fin 2 × BellHalf k) (Fin 2 × BellHalf k) (Fin 2) (Fin 2)),
        (k : ℝ) ≤ C * (3 / 4 + Real.logb 2 (1 / ε)) ∧ P.maxBellCost ≤ k ∧
        ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (r × (Fin 2 × Fin 2))),
          traceNorm ((((Channel.idChannel r).prod (effectiveChannel k P)).applyState τ).matrix -
            Matrix.kronecker (1 : CMatrix r) (NormedSpace.exp (Complex.I • zzHamiltonian)) *
              τ.matrix *
            (Matrix.kronecker (1 : CMatrix r) (NormedSpace.exp (Complex.I • zzHamiltonian)))ᴴ)
              ≤ ε := by
  obtain ⟨C, hc, h⟩ := simulation_by_LOCC_complex
  have hh : zzHamiltonian.IsHermitian := by
    rw [Matrix.IsHermitian, zzHamiltonian, Matrix.conjTranspose_smul]
    simp [Matrix.kronecker, Matrix.conjTranspose_kronecker, z_hermitian.eq]
  refine ⟨C, hc, fun ε hε hε' ↦ ?_⟩
  obtain ⟨k, P, hk, hp, herr⟩ :=
    h (Fin 2) (Fin 2) 1 (fun _ ↦ 3 / 4) (fun _ ↦ weakSignPhase) (fun _ ↦ weakSignPhase)
      (fun _ ↦ weakSignPhase_mem_unitaryGroup) (fun _ ↦ weakSignPhase_mem_unitaryGroup)
      zzHamiltonian (by simp [zzHamiltonian]) hh ε hε hε'
  exact ⟨k, P, by simpa using hk, hp, herr⟩

/-- Direct high-angle implementation of that same Hamiltonian on two physical Bell pairs. -/
example :
    ∃ P : MultiRoundLOCC (Fin 2 × BellHalf 2) (Fin 2 × BellHalf 2) (Fin 2) (Fin 2),
      P.maxBellCost = 0 ∧
      ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (r × (Fin 2 × Fin 2))),
        ((Channel.idChannel r).prod (effectiveChannel 2 P)).applyState τ =
          ((Channel.idChannel r).prod (unitaryChannel
            (rotationGate (3 / 4) weakSignPhase weakSignPhase)
            (rotationGate_mem_unitaryGroup _ _ _ z_hermitian z_square z_hermitian z_square)
          )).applyState τ :=
  ⟨highAngleProtocol _ _ _ z_hermitian z_square z_hermitian z_square,
    highAngleProtocol_maxBellCost _ _ _ z_hermitian z_square z_hermitian z_square,
    fun _ _ _ τ ↦ highAngleProtocol_effectiveChannel_reference _ _ _
      z_hermitian z_square z_hermitian z_square τ⟩

#print axioms Decoupling.LOCC.simulation_by_LOCC_complex
#print axioms Decoupling.LOCC.highAngleProtocol_effectiveChannel_reference

end Decoupling.LOCC
