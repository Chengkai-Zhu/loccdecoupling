import Decoupling.LOCC.ConversionColumns
import Decoupling.LOCC.ConversionRepair

/-!
# Regression examples for the conversion-rate layer

This file checks:

* the pair-marginal computation on IID tensor powers and a concrete hybrid
  state at `q = 2, N = 1` with target `Φ₂`;
* the three proved rate inequalities `R ≤ R_m`, `R ≤ R_c ≤ R_mc`;
* the scalar rate arithmetic of Eq. `sm:eq:convert-rate` (a sequence with
  `B N = q N κ + o(N)` and the ceiling overheads has the stated limit);
* kernel axiom dependencies of the exported results.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology

open Filter QIT

namespace Decoupling.LOCC

noncomputable section

/-- The maximally entangled qubit state `Φ₂`. -/
def examplePhi2 : State (Prod (Fin 2) (Fin 2)) :=
  State.maximallyEntangled (Equiv.refl (Fin 2))

/-- Every pair marginal of an IID tensor power equals the base state. -/
example (q : ℕ) (i : Fin q) :
    pairMarginal (c := Fin 2) (d := Fin 2) i
        (examplePhi2.tensorPowerBipartite q) = examplePhi2 :=
  pairMarginal_tensorPowerBipartite examplePhi2 q i

/-- Concrete `q = 2, N = 1` hybrid: the two-pair copy `ω = Φ₂^{⊗2}` already
has both pair marginals equal to `Φ₂`, so both hybrids `Ω₀` and `Ω₁` coincide
and the hybrid distance is zero. -/
example :
    pairMarginal (c := Fin 2) (d := Fin 2) 0
        (examplePhi2.tensorPowerBipartite 2) = examplePhi2 ∧
      pairMarginal (c := Fin 2) (d := Fin 2) 1
        (examplePhi2.tensorPowerBipartite 2) = examplePhi2 ∧
      jointError examplePhi2 (examplePhi2.tensorPowerBipartite 2) = 0 := by
  refine ⟨pairMarginal_tensorPowerBipartite examplePhi2 2 0,
    pairMarginal_tensorPowerBipartite examplePhi2 2 1, ?_⟩
  simp [jointError]

/-- The marginal error of an exact product target vanishes. -/
example :
    marginalError examplePhi2 (examplePhi2.tensorPowerBipartite 2) = 0 := by
  apply le_antisymm
  · have h := marginalError_le_jointError examplePhi2
      (examplePhi2.tensorPowerBipartite 2)
    simpa [jointError] using h
  · exact marginalError_nonneg examplePhi2 _

/-- The marginal error never exceeds the joint error. -/
example {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (σ : State (Prod c d)) {q : ℕ}
    (τ : State (Prod (TensorPower c q) (TensorPower d q))) :
    marginalError σ τ ≤ jointError σ τ :=
  marginalError_le_jointError σ τ

/-- `R ≤ R_m`. -/
example (α σ : State (Prod (Fin 2) (Fin 2))) :
    conversionRate α σ ≤ conversionRateMarginal α σ :=
  conversionRate_le_conversionRateMarginal α σ

/-- `R ≤ R_c` (trivial catalyst is returned). -/
example (α σ : State (Prod (Fin 2) (Fin 2))) :
    conversionRate α σ ≤ conversionRateCatalytic α σ :=
  conversionRate_le_conversionRateCatalytic α σ

/-- `R_c ≤ R_mc`. -/
example (α σ : State (Prod (Fin 2) (Fin 2))) :
    conversionRateCatalytic α σ ≤ conversionRateCatalyticMarginal α σ :=
  conversionRateCatalytic_le_conversionRateCatalyticMarginal α σ

/-- `C_m(σ) ≤ E_C(σ)`. -/
example (σ : State (Prod (Fin 2) (Fin 2))) :
    marginalPreparationCost σ ≤ entanglementCost σ :=
  marginalPreparationCost_le_entanglementCost σ

/-- The scalar rate arithmetic of Eq. `sm:eq:convert-rate`: with
`B N = q N κ + o(N)`, the ratio
`q N / (m N + B N / d_0 + √N + 2)` converges to `q / (m + q κ / d_0)`. -/
theorem convertRateArithmetic
    {q m : ℕ} {κ d0 : ℝ} (hm : 0 < m) (hκ : 0 ≤ κ) (hd0 : 0 < d0)
    (B : ℕ → ℕ)
    (hB : Tendsto (fun N : ℕ =>
      ((B N : ℝ) - (q : ℝ) * κ * (N : ℝ)) / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ =>
      ((q : ℝ) * (N : ℝ)) /
        ((m : ℝ) * (N : ℝ) + (B N : ℝ) / d0 + Real.sqrt (N : ℝ) + 2))
      atTop (𝓝 ((q : ℝ) / ((m : ℝ) + (q : ℝ) * κ / d0))) := by
  -- `B N / N → q κ`
  have hBN : Tendsto (fun N : ℕ => (B N : ℝ) / (N : ℝ)) atTop (𝓝 ((q : ℝ) * κ)) := by
    have h := hB.add_const ((q : ℝ) * κ)
    have hlim : Tendsto (fun N : ℕ =>
        ((B N : ℝ) - (q : ℝ) * κ * (N : ℝ)) / (N : ℝ) + (q : ℝ) * κ)
        atTop (𝓝 ((q : ℝ) * κ)) := by
      simpa using h
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp [hN0]
    ring
  have hterm1 : Tendsto (fun N : ℕ => ((B N : ℝ) / (N : ℝ)) / d0)
      atTop (𝓝 (((q : ℝ) * κ) / d0)) := hBN.div_const d0
  have hsqrtDiv : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
    have hsqrtTop : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinvSqrt : Tendsto (fun N : ℕ => (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrtTop
    refine hinvSqrt.congr' ?_
    filter_upwards with N
    simp [Real.sqrt_div_self]
  have htwoDiv : Tendsto (fun N : ℕ => (2 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ => (2 : ℝ) * ((N : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul (2 : ℝ)
    refine h2.congr' ?_
    filter_upwards with N
    ring
  have hD : Tendsto (fun N : ℕ =>
      (m : ℝ) + ((B N : ℝ) / (N : ℝ)) / d0 +
        Real.sqrt (N : ℝ) / (N : ℝ) + (2 : ℝ) / (N : ℝ))
      atTop (𝓝 ((m : ℝ) + ((q : ℝ) * κ) / d0)) := by
    have h := ((hterm1.add hsqrtDiv).add htwoDiv).const_add (m : ℝ)
    simpa [add_assoc] using h
  have hDlim : (m : ℝ) + ((q : ℝ) * κ) / d0 ≠ 0 := by
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hnonneg : 0 ≤ ((q : ℝ) * κ) / d0 := by positivity
    linarith
  have hquot := (tendsto_const_nhds (x := (q : ℝ))).div hD hDlim
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hden : (m : ℝ) * (N : ℝ) + (B N : ℝ) / d0 + Real.sqrt (N : ℝ) + 2 ≠ 0 := by
    have hB0 : (0 : ℝ) ≤ (B N : ℝ) := by positivity
    have hmR : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have hmul : (0 : ℝ) ≤ (m : ℝ) * (N : ℝ) := mul_nonneg hmR hNpos.le
    have hdiv : (0 : ℝ) ≤ (B N : ℝ) / d0 := div_nonneg hB0 hd0.le
    have hs : (0 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    linarith
  simp only [Pi.div_apply]
  field_simp [hN0, hd0.ne', hden]

/-- A concrete instance of the rate arithmetic: `q = 2`, `m = 4`, `κ = 1`,
`d₀ = 1`, and `B N = 2 N` (so `B N / N → 2 = q κ`). -/
example : Tendsto (fun N : ℕ =>
    ((2 : ℝ) * (N : ℝ)) /
      ((4 : ℝ) * (N : ℝ) + ((2 * N : ℕ) : ℝ) / 1 + Real.sqrt (N : ℝ) + 2))
    atTop (𝓝 ((2 : ℝ) / ((4 : ℝ) + (2 : ℝ) * (1 : ℝ) / 1))) := by
  refine convertRateArithmetic (q := 2) (m := 4) (κ := (1 : ℝ)) (d0 := 1)
    (B := fun N => 2 * N) (by norm_num) (by norm_num) (by norm_num) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  push_cast
  simp

/-- The four-rate equality reduces to the two remaining one-sided
inequalities. -/
example (α σ : State (Prod (Fin 2) (Fin 2)))
    (h1 : conversionRateMarginal α σ ≤ conversionRate α σ)
    (h2 : conversionRateCatalyticMarginal α σ ≤ conversionRateMarginal α σ) :
    ConversionTheoremConclusion α σ :=
  conversionRates_eq_of_main_inequalities α σ h1 h2

/-- Conditional assembly with the named hypotheses of Theorem `sm:thm:convert`
and Corollary `sm:cor:cm`. -/
example (α σ : State (Prod (Fin 2) (Fin 2)))
    (hMain : MarginalConversionHypothesis α σ)
    (hGKS : GKSAmortizationHypothesis α σ) :
    ConversionTheoremConclusion α σ :=
  conversionTheoremConclusion_of_hypotheses α σ hMain hGKS

example (σ : State (Prod (Fin 2) (Fin 2)))
    (hMain : MarginalConversionHypothesis phi2State σ)
    (hGKS : GKSAmortizationHypothesis phi2State σ)
    (hrec : ReciprocalRateIdentifications σ) :
    MarginalCostCorollaryConclusion σ :=
  marginalPreparationCost_eq_entanglementCost_of_hypotheses σ hMain hGKS hrec

/-- `E_D(Φ₂) > 0`. -/
example : 0 < distillableEntanglement phi2State :=
  distillableEntanglement_phi2_pos

/-- The column replacement computes `μ^{⊗N}` in the distinguished column. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (μ : State (Prod a b)) (q N : ℕ) (j : Fin q)
    (ρ : State (Prod (TensorPower (TensorPower a q) N)
      (TensorPower (TensorPower b q) N))) :
    columnState q N j (replaceColumnState μ q N j ρ) =
      μ.tensorPowerBipartite N :=
  columnState_replaceColumnState μ q N j ρ

#print axioms conversionRates_eq_of_main_inequalities
#print axioms conversionTheoremConclusion_of_hypotheses
#print axioms marginalPreparationCost_eq_entanglementCost_of_hypotheses
#print axioms distillableEntanglement_phi2_ge_one
#print axioms distillableEntanglement_phi2_pos
#print axioms columnState_replaceColumnState
#print axioms extensionError_protocolEffectiveChannel_le
#print axioms conversionTelescope_error
#print axioms smLemRepairStatement_of_schmittSutter
#print axioms repairBlockSize_le_self
#print axioms tensorPowerBipartite_prod_reindex_pairAppend
#print axioms marginalPreparationCost_eq_entanglementCost_of_reciprocal
#print axioms pairMarginal_tensorPowerBipartite
#print axioms marginalError_le_jointError
#print axioms conversionRate_le_conversionRateMarginal
#print axioms liftSpectator_realization_map
#print axioms conversionRate_le_conversionRateCatalytic
#print axioms conversionRateCatalytic_le_conversionRateCatalyticMarginal
#print axioms marginalPreparationCost_le_entanglementCost
#print axioms repairBlockSize_ratio_tendsto_zero
#print axioms repair_cost_rem_ceiling
#print axioms repair_error_bound_of_channels
#print axioms repair_error_eventually_le
#print axioms convertRateArithmetic

end

end Decoupling.LOCC
