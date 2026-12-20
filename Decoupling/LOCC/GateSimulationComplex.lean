import Decoupling.LOCC.GateSimulationComplete

/-!
# Simulation with arbitrary complex coefficients

Absorb the phase of each coefficient in Alice's unitary. The resulting real
coefficient is its norm. A unit increase in the universal constant absorbs
the rounding of the integer Bell budget throughout the stated tolerance range.
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.LOCC

private theorem exists_gate_phase (z : ℂ) :
    ∃ u : ℂ, u * star u = 1 ∧ (‖z‖ : ℂ) * u = z := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  let u := z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    rw [show u = z / (‖z‖ : ℂ) from rfl, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]
  refine ⟨u, ?_, mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))⟩
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  norm_num

private theorem gate_phase_unitary {a : Type} [Fintype a] [DecidableEq a]
    {U : CMatrix a} (hU : U ∈ Matrix.unitaryGroup a ℂ) {u : ℂ} (hu : u * star u = 1) :
    u • U ∈ Matrix.unitaryGroup a ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hu, one_smul, hU]

/-- Lemma `sm:lem:simulation` with a numerical constant independent of both
local dimensions and the number of terms. The Bell cap holds in every run
of a single adaptive protocol chosen before the reference and input. -/
theorem simulation_by_LOCC_complex :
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
                (Matrix.kronecker (1 : CMatrix r) (NormedSpace.exp (Complex.I • H)))ᴴ) ≤ ε := by
  obtain ⟨C, hc, hsim⟩ := simulation_by_LOCC_unconditional
  refine ⟨C + 1, by positivity, ?_⟩
  intro a b _ _ _ _ D coef UA UB hA hB H he hh ε hε hε'
  choose u hu hcoef using fun j ↦ exists_gate_phase (coef j)
  have hsum : H = ∑ j, (‖coef j‖ : ℂ) • Matrix.kronecker (u j • UA j) (UB j) := by
    simp only [Matrix.kronecker, Matrix.smul_kronecker, smul_smul, hcoef, he]
  obtain ⟨k, P, hk, hcost, herr⟩ :=
    hsim a b D (fun j ↦ ‖coef j‖) (fun j ↦ u j • UA j) UB
      (fun j ↦ gate_phase_unitary (hA j) (hu j)) hB H hsum hh ε hε hε'
  refine ⟨k, P, ?_, hcost, herr⟩
  simp only [abs_of_nonneg (norm_nonneg _)] at hk
  let M := (∑ j, ‖coef j‖) + Real.logb 2 (1 / ε)
  have hlog : 1 ≤ Real.logb 2 (1 / ε) := by
    apply (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm.le.trans
    exact (Real.logb_le_logb (by norm_num) (by norm_num) (by positivity)).mpr
      ((le_div_iff₀ hε).mpr (by linarith))
  have hm : 1 ≤ M := hlog.trans (le_add_of_nonneg_left (Finset.sum_nonneg
    fun j _ ↦ norm_nonneg (coef j)))
  calc
    (k : ℝ) ≤ (⌈C * M⌉₊ : ℝ) := by exact_mod_cast hk
    _ ≤ C * M + 1 := (Nat.ceil_lt_add_one (mul_nonneg hc.le (zero_le_one.trans hm))).le
    _ ≤ (C + 1) * M := by rw [add_mul, one_mul]; exact add_le_add_right hm _

end Decoupling.LOCC
