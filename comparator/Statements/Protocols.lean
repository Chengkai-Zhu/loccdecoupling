import Decoupling

open QIT
open scoped Topology ENNReal

namespace Decoupling.Achievability

open QIT.TensorPower Matrix Decoupling.LOCC Decoupling.Representation
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem eqFree_general_contract {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (a × b)) : eqFree ρ :=
  eqFree_general ρ

theorem eqFree_general_budget_contract {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (a × b)) :
    ∃ (K : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ n h : ℕ, 1 ≤ h → h ≤ n →
      ∃ P : MultiRoundLOCC (TensorPower a n × BellHalf (K*h))
        (TensorPower b n × BellHalf (K*h)) (TensorPower a n) (TensorPower b n),
        P.maxBellCost ≤ K*h ∧
        protocolError (K*h) P (ρ.tensorPowerBipartite n) ≤ C * Real.exp (-c*(h : ℝ)^2/n) ∧
        iidOperationalError n (K*h) ρ ≤ C * Real.exp (-c*(h : ℝ)^2/n) ∧
        ∀ (R : Type) [Fintype R] [DecidableEq R]
          (τ : State (R × (TensorPower a n × TensorPower b n))),
          τ.marginalB = ρ.tensorPowerBipartite n →
          extensionError (effectiveChannel (K*h) P) (ρ.tensorPowerBipartite n) τ ≤
            C * Real.exp (-c*(h : ℝ)^2/n) :=
  eqFree_general_budget ρ

theorem exists_finiteControl_contract {r n : ℕ} (hr : 0 < r) (hn : 1 ≤ n) (s : ℕ) (D : Mat r)
    (C : PolarControl r) (hD : D.PosSemidef) (htr : (D * D).trace = 1)
    (p : ℝ) (hp : 0 < p) (hpD : (Real.sqrt p : ℂ) • (1 : Mat r) ≤ D) :
    Nonempty (FiniteControl r n s D C p) :=
  exists_finiteControl hr hn s D C hD htr p hp hpD

theorem finiteControl_power_contract (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] :
    ∃ K : ℕ, ∀ {r s h : ℕ} {D : Mat r} {C : PolarControl r} {p : ℝ}
      (ρ : State (a × b)) (E : Matrix (a × b) (Fin r) ℂ), Eᴴ * E = 1 →
      E * (D * D) * Eᴴ = ρ.matrix → 2 ≤ r → 1 ≤ h → 1 ≤ s →
      D.PosSemidef → (D * D).trace = 1 → ∀ F : FiniteControl r (s+h) s D C p,
      ∃ (ω : State (Word r s × (TensorPower a (s+h) × TensorPower b (s+h))))
        (P : MultiRoundLOCC (TensorPower a (s+h) × BellHalf (K*h))
          (TensorPower b (s+h) × BellHalf (K*h)) (TensorPower a (s+h)) (TensorPower b (s+h))),
        ω.marginalA.matrix = tensorPowMatrixPi (D * D) s ∧
        ω.marginalB = (ρ.tensorPowerBipartite (s+h)).canonicalPurification.state.marginalA ∧
        P.maxBellCost ≤ K*h ∧ protocolError (K*h) P (ρ.tensorPowerBipartite (s+h)) ≤
          2 * occupiedFailure h D C ω + 4 * Real.sqrt (F.cutMass h) + ((2 : ℝ)^(h+1))⁻¹ :=
  finiteControl_power a b

theorem detectionByAveraging_contract {r : ℕ} (hr : 2 ≤ r) (s h : ℕ)
    (D : Mat r) (C : PolarControl r) {a : ℝ} (ha : 0 ≤ a) (hra : r*a ≤ 1) :
    ((1/2:ℝ)*(a/2)^(r-1)) • (1 - occupiedProjection s h D C) ≤ tailAverage s h D C a :=
  detectionByAveraging hr s h D C ha hra

end Decoupling.Achievability

namespace Decoupling.Converse

open Filter Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem threshold_iff_general_contract (ρ : State (a × b)) (he : ThresholdIsEntangled ρ)
    (hp : ThresholdSupportContainsProductVector ρ) (budget : ℕ → ℕ) :
    Tendsto (fun n ↦ iidOperationalError n (budget n) ρ) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ (budget n : ℝ) / Real.sqrt n) atTop atTop :=
  threshold_iff_general ρ he hp budget

theorem threshold_operational_converse_contract (ρ : State (a × b))
    (hent : ThresholdIsEntangled ρ) (hprod : ThresholdSupportContainsProductVector ρ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ n₀ : ℕ, ∀ n budget : ℕ,
      n₀ ≤ n → (budget : ℝ) ≤ δ * n →
        (2 : ℝ) ^ (-(C * (1 + (budget : ℝ) ^ 2 / n))) ≤ iidOperationalError n budget ρ :=
  threshold_operational_converse ρ hent hprod

theorem threshold_oneBit_converse_contract (ρ : State (a × b))
    (hent : ThresholdIsEntangled ρ) (hprod : ThresholdSupportContainsProductVector ρ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ n₀ : ℕ, ∀ n budget : ℕ,
      n₀ ≤ n → (budget : ℝ) ≤ δ * n →
        ∀ P : MultiRoundLOCC (TensorPower a n × BellHalf budget)
            (TensorPower b n × BellHalf budget) (TensorPower a n) (TensorPower b n),
          (2 : ℝ) ^ (-(C * (1 + (budget : ℝ) ^ 2 / n))) ≤
            thresholdOneBitProtocolError ρ n budget P :=
  threshold_oneBit_converse ρ hent hprod

end Decoupling.Converse

namespace Decoupling.LOCC

theorem groverIIDReadout_contract (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] : GroverIIDReadout a b :=
  groverIIDReadout a b

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

theorem mixedConversion_general_contract (ρ : State (a × b)) (σ : State (c × d))
    (hED : 0 < distillableEntanglement ρ) :
    ConversionTheoremConclusion ρ σ :=
  mixedConversion_general ρ σ hED

theorem marginalPreparationCost_eq_entanglementCost_contract (σ : State (a × b)) :
    marginalPreparationCost σ = entanglementCost σ :=
  marginalPreparationCost_eq_entanglementCost σ

theorem reliabilityMinimum_general_contract (ρ : State (a × b)) {γ : ℝ} (hγ : 0 ≤ γ) :
    ReliabilityCostMinimum ρ γ :=
  reliabilityMinimum_general ρ hγ

end Decoupling.LOCC

namespace Decoupling.Achievability

open MeasureTheory

theorem haarVec_sqNorm_dirichlet_contract (n : ℕ) :
    Measure.map (fun v : UnitVec (n+1) ↦ fun i ↦ ‖v.1 i‖ ^ 2) (haarVec (n+1)) =
      uniformDirichlet n :=
  haarVec_sqNorm_dirichlet n

end Decoupling.Achievability
