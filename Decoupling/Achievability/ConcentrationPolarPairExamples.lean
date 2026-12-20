import Decoupling.Achievability.ConcentrationPolarPair

/-!
Regression checks for the polar-pair and spectral follow-ups: the public
interface, the main statements restated verbatim, and concrete instances of the
pushforward-law normalization and of the spectral admissibility step.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix Matrix.Norms.Frobenius

open QIT Decoupling.Achievability MeasureTheory

#check polar_phase_intermediate
#check polar_phase_bound_of_intermediate
#check polar_factor_posSemidef
#check polar_factor_mul
#check polar_factor_eq_psdSqrt
#check sphereControl_polarPair_posSemidef
#check sphereControl_polarPair_mul
#check sphereControl_polarPair_eq_psdSqrt
#check isProbabilityMeasure_packetPairMeasure_sphereControl
#check isProbabilityMeasure_packetPairMeasure_of_control
#check polarPair_mul_eq
#check polarPair_injective
#check leastEigenvalue
#check rayleighQuotient
#check stateLeastEigenvalue
#check sqrt_smul_one_le_psdSqrt
#check smul_one_le_state_matrix
#check sqrt_smul_one_le_psdSqrt_state_matrix
#check leastEigenvalue_eq_sInf_rayleighQuotient
#check concentration_modulo_phase_leastEigenvalue

/-- The second coordinate of the canonical polar pair is positive semidefinite
and is the positive square root of `AᴴA`, and `A = x Q`. -/
example {r : ℕ} (A : MatSphere r) :
    ((sphereControl A : Mat r)ᴴ * A.1).PosSemidef :=
  sphereControl_polarPair_posSemidef A

example {r : ℕ} (A : MatSphere r) :
    (sphereControl A : Mat r) * ((sphereControl A : Mat r)ᴴ * A.1) = A.1 :=
  sphereControl_polarPair_mul A

example {r : ℕ} (A : MatSphere r) :
    (sphereControl A : Mat r)ᴴ * A.1 = QIT.psdSqrt (A.1ᴴ * A.1) :=
  sphereControl_polarPair_eq_psdSqrt A

/-- The least eigenvalue of a state bounds its matrix from below, and its
square root bounds the matrix square root. -/
example {r : ℕ} (ρ : QIT.State (Fin r)) (hr : 0 < r) :
    (stateLeastEigenvalue ρ hr : ℂ) • (1 : Mat r) ≤ ρ.matrix :=
  smul_one_le_state_matrix ρ hr

example {r : ℕ} (ρ : QIT.State (Fin r)) (hr : 0 < r)
    (hp : 0 < stateLeastEigenvalue ρ hr) :
    ((Real.sqrt (stateLeastEigenvalue ρ hr) : ℝ) : ℂ) • (1 : Mat r) ≤
      QIT.psdSqrt ρ.matrix :=
  sqrt_smul_one_le_psdSqrt_state_matrix ρ hr hp

/-- The concentration bound with the exponent `p_*` for a full-rank state. -/
example {r : ℕ} (n : ℕ) (hr : 0 < r) (hn : 1 ≤ n) (ρ : QIT.State (Fin r))
    (hp : 0 < stateLeastEigenvalue ρ hr) :
    (∫ A : MatSphere r,
      Real.exp ((n : ℝ) * stateLeastEigenvalue ρ hr *
        phaseDistance (sphereControl A : Mat r) ^ 2 / 16)
      ∂packetMeasure n (QIT.psdSqrt ρ.matrix)) ≤ (2 : ℝ) ^ (r * r - 1) :=
  concentration_modulo_phase_leastEigenvalue n hr hn ρ hp

/-- A concrete target `D = diag(3/5, 4/5)`. -/
noncomputable def diagD : Mat 2 := Matrix.diagonal (![3 / 5, 4 / 5] : Fin 2 → ℂ)

private theorem diagD_isHermitian : diagD.IsHermitian := by
  rw [diagD, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [IsSelfAdjoint]

private theorem diagD_trace : (diagD * diagD).trace = 1 := by
  simp [diagD, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  norm_num

/-- The pushforward law of the canonical polar pair is a probability measure on
the concrete instance. -/
example : IsProbabilityMeasure (packetPairMeasure 1 diagD sphereControl) :=
  isProbabilityMeasure_packetPairMeasure_sphereControl 1 (by norm_num) diagD diagD_isHermitian
    diagD_trace

/-- A concrete spectral admissibility step: `M = diag(1/4, 3/4)` satisfies
`p • 1 ≤ M` with `p = 1/4`, so `√p • 1 ≤ psdSqrt M`. -/
example :
    ((Real.sqrt (1 / 4 : ℝ) : ℝ) : ℂ) • (1 : Mat 2) ≤
      QIT.psdSqrt (Matrix.diagonal (![1 / 4, 3 / 4] : Fin 2 → ℂ)) := by
  refine sqrt_smul_one_le_psdSqrt (by norm_num)
    (Matrix.PosSemidef.diagonal (by
      intro i
      fin_cases i
      · show (0 : ℂ) ≤ 1 / 4
        rw [Complex.le_def]
        norm_num
      · show (0 : ℂ) ≤ 3 / 4
        rw [Complex.le_def]
        norm_num)) ?_
  rw [Matrix.le_iff]
  have hdiff : Matrix.diagonal (![1 / 4, 3 / 4] : Fin 2 → ℂ) -
      ((1 / 4 : ℝ) : ℂ) • (1 : Mat 2) = Matrix.diagonal (![0, 1 / 2] : Fin 2 → ℂ) := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
    congr 1
    ext i
    fin_cases i
    · simp
    · simp
      norm_num
  rw [hdiff]
  exact Matrix.PosSemidef.diagonal (by
    intro i
    fin_cases i
    · show (0 : ℂ) ≤ 0
      exact le_rfl
    · show (0 : ℂ) ≤ 1 / 2
      rw [Complex.le_def]
      norm_num)
