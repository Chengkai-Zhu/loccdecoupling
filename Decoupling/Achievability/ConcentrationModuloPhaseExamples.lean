import Decoupling.Achievability.ConcentrationModuloPhase

/-!
Regression checks for the concentration-modulo-phase module: the public
interface, the dimension ratio at small concrete parameters, and the canonical
theorems on concrete instances in dimension one and in the non-degenerate
dimension two (`D = diag(3/5, 4/5)`, `p = (3/5)² = 9/25`).
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix Matrix.Norms.Frobenius

open QIT Decoupling.Achievability MeasureTheory

namespace ConcentrationModuloPhaseExamples

/-- The concrete target `D = diag(3/5, 4/5)`. -/
noncomputable def diagD : Mat 2 := Matrix.diagonal (![3 / 5, 4 / 5] : Fin 2 → ℂ)

private theorem diagD_posSemidef : diagD.PosSemidef :=
  Matrix.PosSemidef.diagonal (by
    intro i
    fin_cases i
    · show (0 : ℂ) ≤ 3 / 5
      rw [Complex.le_def]
      norm_num
    · show (0 : ℂ) ≤ 4 / 5
      rw [Complex.le_def]
      norm_num)

private theorem diagD_trace : (diagD * diagD).trace = 1 := by
  simp [diagD, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  norm_num

/-- `D − √p • 1 = diag(0, 1/5) ⪰ 0` for `p = (3/5)²`, so `p` is an admissible
lower bound: `(3/5)² = 9/25` is the smaller squared diagonal entry. -/
private theorem sqrt_le_diagD : ((Real.sqrt ((3 / 5 : ℝ) ^ 2) : ℝ) : ℂ) • (1 : Mat 2) ≤ diagD := by
  rw [Matrix.le_iff, Real.sqrt_sq (by norm_num), Matrix.smul_one_eq_diagonal]
  have hdiff : diagD - Matrix.diagonal (fun _ : Fin 2 => ((3 / 5 : ℝ) : ℂ)) =
      Matrix.diagonal (![0, 1 / 5] : Fin 2 → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [diagD, Matrix.diagonal, Matrix.sub_apply]
  rw [hdiff]
  exact Matrix.PosSemidef.diagonal (by
    intro i
    fin_cases i
    · show (0 : ℂ) ≤ 0
      exact le_rfl
    · show (0 : ℂ) ≤ 1 / 5
      rw [Complex.le_def]
      norm_num)

end ConcentrationModuloPhaseExamples

open ConcentrationModuloPhaseExamples

#check opNorm_le_frobenius
#check continuous_phaseDistance
#check phaseDistance_attained
#check phaseDistance_le
#check phaseDistance_le_frobenius
#check minimizing_phase_deviation_sq
#check minimizing_phase_le
#check polar_phase_bound
#check integral_overlap_moment
#check isProbabilityMeasure_packetMeasure
#check pow_mul_exp_le_floor_pow
#check symDim_div_floor_two_le
#check measurable_sphereControl
#check aemeasurable_sphereControl
#check sphereControl_maximizes
#check concentration_modulo_phase_of_control
#check concentration_modulo_phase
#check concentration_modulo_phase_sphereControl
#check concentration_modulo_phase_pair_sphereControl

/-- `n = 1` with `d = 4`: the ratio is `D₁ / D₀ = 4 ≤ 8 = 2^{d−1}`. -/
example : (symDim 2 1 : ℝ) / symDim 2 0 = 4 ∧ (4 : ℝ) ≤ (2 : ℝ) ^ (2 * 2 - 1) := by
  have h1 : symDim 2 1 = 4 := by decide
  have h0 : symDim 2 0 = 1 := by decide
  norm_num [h1, h0]

/-- `n = 2` with `d = 4`: the ratio is `D₂ / D₁ = 10 / 4 ≤ 8 = 2^{d−1}`. -/
example : (symDim 2 2 : ℝ) / symDim 2 1 = 5 / 2 ∧ (5 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 * 2 - 1) := by
  have h2 : symDim 2 2 = 10 := by decide
  have h1 : symDim 2 1 = 4 := by decide
  norm_num [h2, h1]

example (n : ℕ) :
    (symDim 2 n : ℝ) / symDim 2 (n / 2) ≤ (2 : ℝ) ^ (2 * 2 - 1) :=
  symDim_div_floor_two_le 2 n (by norm_num)

example {r : ℕ} (n : ℕ) (hr : 0 < r) :
    (symDim r n : ℝ) / symDim r (n / 2) ≤ (2 : ℝ) ^ (r * r - 1) :=
  symDim_div_floor_two_le r n hr

example (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) :
    y ^ n * Real.exp ((n : ℝ) * (1 - y) / 2) ≤ y ^ (n / 2) :=
  pow_mul_exp_le_floor_pow hy0 hy1 n

example {r : ℕ} (X : Mat r) (z : ℂ) (hz : ‖z‖ = 1) :
    phaseDistance X ≤ opNorm (X - z • (1 : Mat r)) :=
  phaseDistance_le X z hz

example {r : ℕ} (X : Mat r) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ phaseDistance X = opNorm (X - z • (1 : Mat r)) :=
  phaseDistance_attained X

example {r : ℕ} (A D : Mat r) (hA : ‖A‖ = 1) (hD : ‖D‖ = 1) (hDh : D.IsHermitian)
    (X : Matrix.unitaryGroup (Fin r) ℂ) (p : ℝ) (hp : 0 < p)
    (hpD : ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r) ≤ D)
    (hmax : ∀ U, polarObjective A U ≤ polarObjective A X) :
    p * phaseDistance (X : Mat r) ^ 2 ≤ 8 * (1 - ‖(Aᴴ * D).trace‖ ^ 2) :=
  polar_phase_bound A D hA hD hDh X p hp hpD hmax

example {r : ℕ} (A : MatSphere r) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    polarObjective A.1 U ≤ polarObjective A.1 (sphereControl A) :=
  sphereControl_maximizes A U

/-- The canonical theorem needs no control, maximization or measurability
hypothesis. -/
example {r : ℕ} (n : ℕ) (hr : 0 < r) (hn : 1 ≤ n)
    (D : Mat r) (hDpsd : D.PosSemidef) (htr : (D * D).trace = 1)
    (p : ℝ) (hp : 0 < p)
    (hpD : ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r) ≤ D) :
    (∫ xQ : Mat r × Mat r,
        Real.exp ((n : ℝ) * p * phaseDistance xQ.1 ^ 2 / 16)
        ∂packetPairMeasure n D sphereControl) ≤ (2 : ℝ) ^ (r * r - 1) :=
  concentration_modulo_phase_pair_sphereControl n hr hn D hDpsd htr p hp hpD

/-- A concrete instance in dimension one: `r = 1`, `D = 1`, `p = 1`, `n = 1`,
where the bound reads `E ≤ 2⁰ = 1`. -/
example :
    (∫ A : MatSphere 1,
        Real.exp (((1 : ℕ) : ℝ) * 1 * phaseDistance (sphereControl A : Mat 1) ^ 2 / 16)
        ∂packetMeasure 1 1) ≤ (2 : ℝ) ^ (1 * 1 - 1) :=
  concentration_modulo_phase_sphereControl (r := 1) 1 (by norm_num) (by norm_num) 1
    Matrix.PosSemidef.one (by simp) 1 (by norm_num) (by simp)

/-- A non-degenerate instance: `r = 2`, `D = diag(3/5, 4/5)`, `p = (3/5)²`,
`n = 1`, where the bound reads `E ≤ 2³ = 8`. -/
example :
    (∫ A : MatSphere 2,
        Real.exp (((1 : ℕ) : ℝ) * ((3 / 5 : ℝ) ^ 2) *
          phaseDistance (sphereControl A : Mat 2) ^ 2 / 16)
        ∂packetMeasure 1 diagD) ≤ (2 : ℝ) ^ (2 * 2 - 1) :=
  concentration_modulo_phase_sphereControl (r := 2) 1 (by norm_num) (by norm_num)
    diagD diagD_posSemidef diagD_trace _ (by norm_num) sqrt_le_diagD

/-- The same instance for the pair law. -/
example :
    (∫ xQ : Mat 2 × Mat 2,
        Real.exp (((1 : ℕ) : ℝ) * ((3 / 5 : ℝ) ^ 2) * phaseDistance xQ.1 ^ 2 / 16)
        ∂packetPairMeasure 1 diagD sphereControl) ≤ (2 : ℝ) ^ (2 * 2 - 1) :=
  concentration_modulo_phase_pair_sphereControl (r := 2) 1 (by norm_num) (by norm_num)
    diagD diagD_posSemidef diagD_trace _ (by norm_num) sqrt_le_diagD

/-- The packet law is a probability measure on the concrete instance, and its
density integrates to one against the sphere measure. -/
example : IsProbabilityMeasure (packetMeasure 1 diagD) :=
  isProbabilityMeasure_packetMeasure 1 (by norm_num) diagD diagD_posSemidef.isHermitian
    diagD_trace

example : (∫ A : MatSphere 2, packetWeightReal 1 diagD A ∂sphereMeasure 2) = 1 :=
  integral_packetWeightReal 1 (by norm_num) diagD diagD_posSemidef.isHermitian diagD_trace

/-- The canonical control is Borel measurable and almost everywhere measurable. -/
example (r : ℕ) : Measurable (sphereControl (r := r)) := measurable_sphereControl r

example (r : ℕ) :
    AEMeasurable (fun A : MatSphere r => (sphereControl A : Mat r)) (sphereMeasure r) :=
  aemeasurable_sphereControl r
