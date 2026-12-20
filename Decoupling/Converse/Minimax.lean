import Decoupling.Converse.FixedTolerances

/-!
# Minimax for separable hypothesis testing

Sion's theorem applies to the matrices of the separable states and the feasible
effects. Pulling its saddle point back to states identifies the two testing
values in Eq. `sm:eq:testing`, including zero tolerance and zero copies.
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.Converse

noncomputable section

/-- Both the effect interval and the acceptance constraint are convex. -/
theorem convex_feasibleEffects {X : Type} [Fintype X] [DecidableEq X]
    (α : State X) (ε : ℝ) : Convex ℝ (feasibleEffects α ε) := by
  intro T hT U hU x y hx hy hxy
  have hI : Convex ℝ (Set.Icc (0 : CMatrix X) 1) := convex_Icc _ _
  have hTU := hI (x := T) ⟨hT.1, hT.2.1⟩ (y := U) ⟨hU.1, hU.2.1⟩ hx hy hxy
  refine ⟨hTU.1, hTU.2, ?_⟩
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re, Complex.smul_re, smul_eq_mul]
  calc
    1 - ε = x * (1 - ε) + y * (1 - ε) := by rw [← add_mul, hxy, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hT.2.2 hx)
      (mul_le_mul_of_nonneg_left hU.2.2 hy)

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A single test and a single separable state witness both sides of the minimax game. -/
theorem exists_testing_saddle (ρ : State (Prod a b)) (j : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ T ∈ feasibleEffects (ρ.tensorPowerBipartite j) ε, ∃ τ ∈ separableSet a b j,
      ∀ U ∈ feasibleEffects (ρ.tensorPowerBipartite j) ε, ∀ σ ∈ separableSet a b j,
        payoff σ T ≤ payoff τ U := by
  have ha : Nonempty a := Nonempty.map Prod.fst (State.nonempty ρ)
  have hb : Nonempty b := Nonempty.map Prod.snd (State.nonempty ρ)
  let α := ρ.tensorPowerBipartite j
  let f := fun T M : CMatrix (Prod (TensorPower a j) (TensorPower b j)) ↦ (M * T).trace.re
  have hE := convex_feasibleEffects α ε
  have hS := convex_separableMatrixSet a b j
  have hne : (separableMatrixSet a b j).Nonempty := (separableSet_nonempty a b j).image _
  have hconv : ∀ M, ConvexOn ℝ (feasibleEffects α ε) (fun T ↦ f T M) := by
    intro M
    refine ⟨hE, ?_⟩
    intro T _ U _ x y _ _ _
    simp only [f, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Complex.add_re, Complex.smul_re, le_refl]
  have hconc : ∀ T, ConcaveOn ℝ (separableMatrixSet a b j) (f T) := by
    intro T
    refine ⟨hS, ?_⟩
    intro M _ N _ x y _ _ _
    simp only [f, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Complex.add_re, Complex.smul_re, le_refl]
  have hleft : ∀ M, Continuous (fun T ↦ f T M) := fun M ↦
    Complex.continuous_re.comp (Continuous.matrix_trace (continuous_const.matrix_mul continuous_id))
  have hright : ∀ T, Continuous (f T) := fun T ↦
    Complex.continuous_re.comp (Continuous.matrix_trace (continuous_id.matrix_mul continuous_const))
  obtain ⟨T, hT, M, hM, h⟩ := Sion.exists_isSaddlePointOn (f := f)
    (feasibleEffects_nonempty α hε) hE (isCompact_feasibleEffects α ε)
    (fun M _ ↦ (hleft M).continuousOn.lowerSemicontinuousOn)
    (fun M _ ↦ (hconv M).quasiconvexOn) hS hne (isCompact_separableMatrixSet a b j)
    (fun T _ ↦ (hright T).continuousOn.upperSemicontinuousOn)
    (fun T _ ↦ (hconc T).quasiconcaveOn)
  obtain ⟨τ, hτ, rfl⟩ := hM
  exact ⟨T, hT, τ, hτ, fun U hU σ hσ ↦ h U hU σ.matrix ⟨σ, hσ, rfl⟩⟩

/-- One separable alternative forces the optimal type-II error against every
test satisfying the type-I constraint. The alternative is chosen before the test. -/
theorem exists_leastFavorableSeparable (ρ : State (Prod a b)) (j : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ τ ∈ separableSet a b j, ∀ T ∈ feasibleEffects (ρ.tensorPowerBipartite j) ε,
      testingValue a b ρ j ε ≤ payoff τ T := by
  have ha : Nonempty a := Nonempty.map Prod.fst (State.nonempty ρ)
  have hb : Nonempty b := Nonempty.map Prod.snd (State.nonempty ρ)
  obtain ⟨T, hT, τ, hτ, hs⟩ := exists_testing_saddle ρ j hε
  obtain ⟨σ, hσ, hmax⟩ := exists_separableMax_eq a b j (T := T)
  refine ⟨τ, hτ, fun U hU ↦ (testingValue_le a b ρ j ε hT).trans ?_⟩
  rw [hmax]
  exact hs U hU σ hσ

/-- The minimum of the worst-case acceptance equals the maximum of the minimum
acceptance, for all nonnegative tolerances. -/
theorem testingValue_eq_dualTestingValue (ρ : State (Prod a b)) (j : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) : testingValue a b ρ j ε = dualTestingValue a b ρ j ε := by
  have ha : Nonempty a := Nonempty.map Prod.fst (State.nonempty ρ)
  have hb : Nonempty b := Nonempty.map Prod.snd (State.nonempty ρ)
  let E := feasibleEffects (ρ.tensorPowerBipartite j) ε
  let g := fun τ ↦ sInf (payoff τ '' E)
  have hweak : ∀ σ ∈ separableSet a b j, g σ ≤ testingValue a b ρ j ε := by
    intro σ hσ
    refine le_testingValue a b ρ j hε (fun U hU ↦ ?_)
    have hbdd : BddBelow (payoff σ '' E) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨V, hV, rfl⟩
      exact payoff_nonneg σ hV.1
    exact (csInf_le hbdd ⟨U, hU, rfl⟩).trans (payoff_le_separableMax a b j hU.2.1 hσ)
  obtain ⟨τ, hτ, hs⟩ := exists_leastFavorableSeparable ρ j hε
  have hstrong : testingValue a b ρ j ε ≤ g τ := by
    refine le_csInf ((feasibleEffects_nonempty (ρ.tensorPowerBipartite j) hε).image _) ?_
    rintro _ ⟨U, hU, rfl⟩
    exact hs U hU
  have hgreatest : IsGreatest (g '' separableSet a b j) (testingValue a b ρ j ε) := by
    refine ⟨⟨τ, hτ, le_antisymm (hweak τ hτ) hstrong⟩, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact hweak σ hσ
  exact hgreatest.csSup_eq.symm

/-- Discharge the minimax input of the fixed-tolerances lemma. -/
theorem minimaxIdentification (ρ : State (Prod a b)) : MinimaxIdentification a b ρ :=
  ⟨fun j _ hε _ ↦ testingValue_eq_dualTestingValue ρ j hε.le⟩

/-- Lemma `sm:lem:centre` with only the Grinko–Lami smoothing estimates remaining. -/
theorem fixedTolerances_of_gl (ρ : State (Prod a b)) (hGL : GLSmoothingEstimate (dimAB a b)) :
    ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
      testingExponent a b ρ j (1 / 2) - testingExponent a b ρ j (1 / 4) ≤
        C * Real.sqrt (j : ℝ) :=
  fixedTolerances a b ρ hGL (minimaxIdentification ρ)

end

end Decoupling.Converse
