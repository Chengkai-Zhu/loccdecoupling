import Decoupling.Converse.LocalTest

/-!
Regression checks for the local-test interface and the composite effect: the
public interface, the effect theorem restated verbatim, and a concrete score
with its rate and acceptance indicator.
-/

open scoped BigOperators ComplexOrder MatrixOrder NNReal

open QIT Matrix Decoupling.LOCC

namespace Decoupling.Converse

#check Pair
#check LocalScore
#check scoreRate
#check acceptIndicator
#check LocalTest
#check resourceEffect
#check compositeEffect
#check compositeEffect_mem_effectSet
#check payoff_compositeEffect_product
#check payoff_compositeEffect_product_gt_half
#check resource_payoff_le_of_subSeparable
#check separableMax_compositeEffect_le
#check gain_of_localTest

/-- The composite effect is a genuine effect, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {S : LocalScore a b ρ} {k m : ℕ}
    (L : LocalTest a b ρ S k m) (Λ : Channel (Pair a b m) (Pair a b (m + k)))
    {T : CMatrix (Pair a b (m + k))} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    compositeEffect L Λ T ∈ effectSet (Pair a b (m + k)) :=
  compositeEffect_mem_effectSet L Λ hT0 hT1

/-- A concrete score on a product state of two qubits: two outcomes with scores
`0` and `1`, mean `1/2`, gap `1/2`. -/
noncomputable def twoOutcomeScore (τ₁ τ₂ : State (Fin 2)) :
    LocalScore (Fin 2) (Fin 2) (τ₁.prod τ₂) where
  card := 2
  score o := if o = 0 then 0 else 1
  mean := 1 / 2
  gap := 1 / 2
  hgap := by norm_num
  hscore0 o := by fin_cases o <;> norm_num
  hscore1 o := by fin_cases o <;> norm_num

/-- Its rate is `u = Δ² / (2 ln 2) = 1 / (8 ln 2)`. -/
example (τ₁ τ₂ : State (Fin 2)) :
    scoreRate (twoOutcomeScore τ₁ τ₂) = (1 / 2 : ℝ) ^ 2 / (2 * Real.log 2) := rfl

/-- A record of a single low outcome is rejected and a single high outcome is
accepted. -/
example (τ₁ τ₂ : State (Fin 2)) :
    acceptIndicator (twoOutcomeScore τ₁ τ₂) 1 (fun _ : Fin 1 => (0 : Fin 2)) = 0 := by
  simp [acceptIndicator, twoOutcomeScore]

example (τ₁ τ₂ : State (Fin 2)) :
    acceptIndicator (twoOutcomeScore τ₁ τ₂) 1 (fun _ : Fin 1 => (1 : Fin 2)) = 1 := by
  simp [acceptIndicator, twoOutcomeScore]
  norm_num

/-- The `α_n`-side estimate for the payoff of the composite effect, restated
verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {S : LocalScore a b ρ} {k m : ℕ}
    (L : LocalTest a b ρ S k m) (Λ : Channel (Pair a b m) (Pair a b (m + k)))
    {T : CMatrix (Pair a b (m + k))} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    (1 - (2 : ℝ) ^ (-(k : ℝ) * scoreRate S)) *
      (payoff (ρ.tensorPowerBipartite (m + k)) T -
        (1 / 2) * traceNorm ((Λ.applyState (ρ.tensorPowerBipartite m)).matrix -
          (ρ.tensorPowerBipartite (m + k)).matrix)) ≤
      payoff (ρ.tensorPowerBipartite (m + k)) (compositeEffect L Λ T) :=
  payoff_compositeEffect_product L Λ hT0 hT1

/-- The composite effect is strictly better than one half on `α_{m+k}` under
the stated hypotheses, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {S : LocalScore a b ρ} {k m : ℕ}
    (L : LocalTest a b ρ S k m) (Λ : Channel (Pair a b m) (Pair a b (m + k)))
    {T : CMatrix (Pair a b (m + k))}
    (hT : T ∈ feasibleEffects (ρ.tensorPowerBipartite (m + k)) (1 / 4))
    (herr : traceNorm ((Λ.applyState (ρ.tensorPowerBipartite m)).matrix -
      (ρ.tensorPowerBipartite (m + k)).matrix) ≤ 1 / 4)
    (hsmall : (2 : ℝ) ^ (-(k : ℝ) * scoreRate S) ≤ 1 / 8) :
    (1 / 2 : ℝ) < payoff (ρ.tensorPowerBipartite (m + k)) (compositeEffect L Λ T) :=
  payoff_compositeEffect_product_gt_half L Λ hT herr hsmall

/-- The separable-side estimate for a subnormalized separable input, restated
verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (m k budget : ℕ)
    (P : MultiRoundLOCC (Prod (TensorPower a m) (BellHalf budget))
      (Prod (TensorPower b m) (BellHalf budget)) (TensorPower a (m + k)) (TensorPower b (m + k)))
    {T : CMatrix (Pair a b (m + k))} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hTopt : separableMax a b (m + k) T = testingValue a b ρ (m + k) (1 / 4))
    {Y : CMatrix (Pair a b m)} (hY : SubSeparable Y) :
    (((P.realization.comp (appendBellResource budget)).map Y) * T).trace.re ≤
      (2 : ℝ) ^ (budget : ℝ) * Y.trace.re * testingValue a b ρ (m + k) (1 / 4) :=
  resource_payoff_le_of_subSeparable ρ m k budget P hT0 hT1 hTopt hY

/-- The separable-side estimate for the composite effect, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {S : LocalScore a b ρ} {k m budget : ℕ}
    (L : LocalTest a b ρ S k m)
    (P : MultiRoundLOCC (Prod (TensorPower a m) (BellHalf budget))
      (Prod (TensorPower b m) (BellHalf budget)) (TensorPower a (m + k)) (TensorPower b (m + k)))
    {T : CMatrix (Pair a b (m + k))} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hTopt : separableMax a b (m + k) T = testingValue a b ρ (m + k) (1 / 4)) :
    separableMax a b (m + k)
        (compositeEffect L (P.realization.comp (appendBellResource budget)) T) ≤
      (2 : ℝ) ^ (-(k : ℝ) * scoreRate S) * (2 : ℝ) ^ (budget : ℝ) *
        testingValue a b ρ (m + k) (1 / 4) :=
  separableMax_compositeEffect_le L P hT0 hT1 hTopt

/-- The gain inequality conditional on the local test, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (S : LocalScore a b ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) (hMM : MinimaxIdentification a b ρ)
    (hL : ∀ k m : ℕ, LocalTest a b ρ S k m) :
    ∃ u C0 : ℝ, 0 < u ∧ 0 < C0 ∧
      ∀ (m k n budget : ℕ), 1 ≤ k → n = m + k →
        ∀ P : MultiRoundLOCC (Prod (TensorPower a m) (BellHalf budget))
            (Prod (TensorPower b m) (BellHalf budget)) (TensorPower a n) (TensorPower b n),
          traceNorm (((P.realization.comp (appendBellResource budget)).applyState
              (ρ.tensorPowerBipartite m)).matrix - (ρ.tensorPowerBipartite n).matrix) ≤ 1 / 4 →
          (budget : ℝ) ≥ (k : ℝ) * u - C0 * Real.sqrt (n : ℝ) :=
  gain_of_localTest ρ S hGL hMM hL

end Decoupling.Converse
