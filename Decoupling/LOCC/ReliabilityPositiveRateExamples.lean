import Decoupling.LOCC.ReliabilityPositiveRate

/-!
# Regression suite and concrete examples for `Decoupling.LOCC.ReliabilityPositiveRate`

This file re-checks every exported declaration of
`Decoupling.LOCC.ReliabilityPositiveRate` and records `#print axioms` for the
main results, including the bridge theorems to
`Decoupling.LOCC.ReliabilityConverse` (issue #25).  It also checks concrete
instances of the elementary binary-divergence bound and the small-divergence
estimate.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology

open Filter QIT Matrix

namespace Decoupling.LOCC

noncomputable section

/-! ## Concrete instances of the binary-divergence estimate -/

example :
    binaryDivergence (3 / 4 : ℝ) (1 / 2) ≤
      (3 / 4 - 1 / 2) ^ 2 / ((1 / 2) * (1 - 1 / 2) * Real.log 2) :=
  binaryDivergence_le_sq (3 / 4) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

example :
    binaryDivergence (0 : ℝ) (1 / 2) ≤
      (0 - 1 / 2) ^ 2 / ((1 / 2) * (1 - 1 / 2) * Real.log 2) :=
  binaryDivergence_le_sq 0 (1 / 2) (by norm_num) (by norm_num)
    (le_refl 0) (by norm_num)

example :
    binaryDivergence (1 : ℝ) (2 / 3) ≤
      (1 - 2 / 3) ^ 2 / ((2 / 3) * (1 - 2 / 3) * Real.log 2) :=
  binaryDivergence_le_sq 1 (2 / 3) (by norm_num) (by norm_num)
    (by norm_num) (le_refl 1)

example :
    binaryDivergence (1 / 10 : ℝ) (2 / 3) ≤
      (1 / 10 - 2 / 3) ^ 2 / ((2 / 3) * (1 - 2 / 3) * Real.log 2) :=
  binaryDivergence_le_sq (1 / 10) (2 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-! ## Regression: definitions and endpoint lemmas -/

example (q w : ℝ) :
    binaryDivergence q w =
      (q * Real.log (q / w) + (1 - q) * Real.log ((1 - q) / (1 - w))) /
        Real.log 2 := rfl

example {X : Type} [Fintype X] [DecidableEq X] (σ τ : State X) :
    convexMix 0 (le_refl (0 : ℝ)) zero_le_one σ τ = σ :=
  convexMix_zero σ τ

example {X : Type} [Fintype X] [DecidableEq X] (σ τ : State X) :
    convexMix 1 zero_le_one (le_refl (1 : ℝ)) σ τ = τ :=
  convexMix_one σ τ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) :
    reverseRelativeEntropy ρ =
      ⨅ χ : {χ : State (Prod a b) // QIT.IsSeparable.{0, 0, 0} χ},
        χ.1.relativeEntropy ρ := rfl

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (γ : ℝ) :
    converseCostMin ρ γ =
      sInf {r : ℝ | ∃ ξ : State (Prod a b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
        r = (entanglementCost ξ).toReal} := rfl

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (γ : ℝ) :
    converseCost ρ γ = (entanglementCost ρ).toReal - converseCostMin ρ γ :=
  converseCost_eq_sub ρ γ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) :
    ConverseCostHypothesis ρ =
      (∀ γ : ℝ, 0 ≤ γ →
        ENNReal.ofReal (converseCost ρ γ) ≤
          reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2))) := rfl

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ χ : State (Prod a b)) :
    ECConvexityHypothesis ρ χ =
      (∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
        (entanglementCost (convexMix t ht0 ht1 ρ χ)).toReal ≤
          (1 - t) * (entanglementCost ρ).toReal + t * (entanglementCost χ).toReal) := rfl

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) :
    RelativeEntropyConvexityHypothesis ρ =
      (∀ (ξ : State (Prod a b)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
        (convexMix t ht0 ht1 ξ ρ).relativeEntropy ρ ≤ (1 - t) * ξ.relativeEntropy ρ) := rfl

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    ECFaithfulness (a := a) (b := b) =
      (∀ ξ : State (Prod a b), entanglementCost ξ = 0 ↔ QIT.IsSeparable.{0, 0, 0} ξ) := rfl

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    ECFiniteHypothesis (a := a) (b := b) =
      (∀ ξ : State (Prod a b), entanglementCost ξ ≠ ⊤) := rfl

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) :
    ReverseEntropyAttainmentHypothesis ρ =
      (∃ χ₀ : State (Prod a b), QIT.IsSeparable.{0, 0, 0} χ₀ ∧
        χ₀.relativeEntropy ρ = reverseRelativeEntropy ρ ∧ reverseRelativeEntropy ρ ≠ ⊤) := rfl

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) :
    FeasibleCostAttainmentHypothesis ρ =
      (∀ γ : ℝ, 0 ≤ γ → ∃ ξ₀ : State (Prod a b),
        ξ₀.relativeEntropy ρ ≤ (γ : EReal) ∧
          (entanglementCost ξ₀).toReal = converseCostMin ρ γ) := rfl

/-! ## Regression: every exported theorem -/

example (q w : ℝ) (hw0 : 0 < w) (hw1 : w < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    binaryDivergence q w ≤ (q - w) ^ 2 / (w * (1 - w) * Real.log 2) :=
  binaryDivergence_le_sq q w hw0 hw1 hq0 hq1

example {X : Type} [Fintype X] [DecidableEq X]
    (ω χ : State X) (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (convexMix t ht0 ht1 (convexMix w hw0.le hw1.le ω χ) χ).relativeEntropy
        (convexMix w hw0.le hw1.le ω χ) ≤
      (binaryDivergence (w + (1 - w) * t) w : EReal) :=
  relativeEntropy_convexMix_le_binary ω χ w hw0 hw1 t ht0 ht1

example {X : Type} [Fintype X] [DecidableEq X]
    (ω χ : State X) (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (convexMix t ht0 ht1 (convexMix w hw0.le hw1.le ω χ) χ).relativeEntropy
        (convexMix w hw0.le hw1.le ω χ) ≤
      (((w + (1 - w) * t - w) ^ 2 / (w * (1 - w) * Real.log 2) : ℝ) : EReal) :=
  relativeEntropy_convexMix_le ω χ w hw0 hw1 t ht0 ht1

example {X : Type} [Fintype X] [DecidableEq X]
    (ω χ : State X) (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (convexMix t ht0 ht1 (convexMix w hw0.le hw1.le ω χ) χ).relativeEntropy
        (convexMix w hw0.le hw1.le ω χ) ≤
      (((1 - w) * t ^ 2 / (w * Real.log 2) : ℝ) : EReal) :=
  relativeEntropy_convexMix_le_paper ω χ w hw0 hw1 t ht0 ht1

example :
    (convexMix (1 / 3) (by norm_num) (by norm_num)
        (convexMix (1 / 2) (by norm_num) (by norm_num) State.unit State.unit) State.unit).relativeEntropy
      (convexMix (1 / 2) (by norm_num) (by norm_num) State.unit State.unit) ≤
    (((1 - (1 / 2 : ℝ)) * (1 / 3) ^ 2 / ((1 / 2) * Real.log 2) : ℝ) : EReal) :=
  relativeEntropy_convexMix_le_paper State.unit State.unit (1 / 2) (by norm_num) (by norm_num)
    (1 / 3) (by norm_num) (by norm_num)

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ χ : State (Prod a b)} (hsep : QIT.IsSeparable.{0, 0, 0} χ) :
    reverseRelativeEntropy ρ ≤ χ.relativeEntropy ρ :=
  reverseRelativeEntropy_le_of_isSeparable hsep

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (γ : ℝ) :
    0 ≤ converseCostMin ρ γ :=
  converseCostMin_nonneg ρ γ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ ξ : State (Prod a b)} {γ : ℝ} (hξ : ξ.relativeEntropy ρ ≤ (γ : EReal)) :
    converseCostMin ρ γ ≤ (entanglementCost ξ).toReal :=
  converseCostMin_le_of_feasible hξ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hconv : ConverseCostHypothesis ρ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ENNReal.ofReal (converseCost ρ γ) ≤
      reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) :=
  reliabilityRate_ge_converseCost ρ hconv hγ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ ω χ : State (Prod a b))
    (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1)
    (hρ : ρ = convexMix w hw0.le hw1.le ω χ)
    (hconvCost : ConverseCostHypothesis ρ)
    (hconvEC : ECConvexityHypothesis ρ χ)
    (hfinρ : entanglementCost ρ ≠ ⊤)
    (hfinχ : entanglementCost χ ≠ ⊤)
    (hχlt : (entanglementCost χ).toReal < (entanglementCost ρ).toReal)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    ENNReal.ofReal (((entanglementCost ρ).toReal - (entanglementCost χ).toReal) *
        min 1 (Real.sqrt (γ * w * Real.log 2 / (1 - w)))) ≤
      reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) :=
  reliabilityRate_ge_root ρ ω χ w hw0 hw1 hρ hconvCost hconvEC hfinρ hfinχ hχlt γ hγ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ χ₀ : State (Prod a b))
    (hsep : QIT.IsSeparable.{0, 0, 0} χ₀)
    (hmin : χ₀.relativeEntropy ρ = reverseRelativeEntropy ρ)
    (hrevFin : reverseRelativeEntropy ρ ≠ ⊤)
    (hEpos : 0 < (reverseRelativeEntropy ρ).toReal)
    (hconvCost : ConverseCostHypothesis ρ)
    (hconvEC : ECConvexityHypothesis ρ χ₀)
    (hconvD : RelativeEntropyConvexityHypothesis ρ)
    (hfaith : ECFaithfulness (a := a) (b := b))
    (hfinρ : entanglementCost ρ ≠ ⊤)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    ENNReal.ofReal ((entanglementCost ρ).toReal *
        min 1 (γ / (reverseRelativeEntropy ρ).toReal)) ≤
      reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) :=
  reliabilityRate_ge_reverseEntropy ρ χ₀ hsep hmin hrevFin hEpos hconvCost hconvEC hconvD
    hfaith hfinρ γ hγ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b))
    (hfaith : ECFaithfulness (a := a) (b := b))
    (hfin : ECFiniteHypothesis (a := a) (b := b))
    (hrevAtt : ReverseEntropyAttainmentHypothesis ρ)
    (hfeasAtt : FeasibleCostAttainmentHypothesis ρ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    converseCostMin ρ γ = 0 ↔ reverseRelativeEntropy ρ ≤ (γ : EReal) :=
  converseCostMin_eq_zero_iff_reverseRelativeEntropy ρ hfaith hfin hrevAtt hfeasAtt hγ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b))
    (hfaith : ECFaithfulness (a := a) (b := b))
    (hfin : ECFiniteHypothesis (a := a) (b := b))
    (hrevAtt : ReverseEntropyAttainmentHypothesis ρ)
    (hfeasAtt : FeasibleCostAttainmentHypothesis ρ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    converseCost ρ γ = (entanglementCost ρ).toReal ↔
      reverseRelativeEntropy ρ ≤ (γ : EReal) :=
  converseCost_eq_entanglementCost_iff_reverseRelativeEntropy ρ hfaith hfin hrevAtt hfeasAtt hγ

/-! ## Regression: bridge to `ReliabilityConverse` (issue #25) -/

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (γ : ℝ) :
    converseCost ρ γ = reliabilityCost ρ γ :=
  converseCost_eq_reliabilityCost ρ γ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b))
    (hfin : ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (σ : State (Prod A B)), entanglementCost σ ≠ ⊤)
    (hAdd : ∀ (σ : State (Prod a b)) (n : ℕ), 1 ≤ n →
      entanglementCost (σ.tensorPowerBipartite n) = (n : ℝ≥0∞) * entanglementCost σ)
    (hMono : ∀ (n budget : ℕ)
      (Q : MultiRoundLOCC (Prod (TensorPower a n) (BellHalf budget))
        (Prod (TensorPower b n) (BellHalf budget)) (TensorPower a n) (TensorPower b n))
      (σ : State (Prod (TensorPower a n) (TensorPower b n))),
      entanglementCost ((effectiveChannel budget Q).applyState σ) ≤
        entanglementCost
          ((appendBellResource (a := TensorPower a n) (b := TensorPower b n) budget).applyState σ))
    (hSub : ∀ (n budget : ℕ) (σ : State (Prod (TensorPower a n) (TensorPower b n))),
      entanglementCost
        ((appendBellResource (a := TensorPower a n) (b := TensorPower b n) budget).applyState σ) ≤
        entanglementCost σ + (budget : ℝ≥0∞))
    (hWinter : ∀ (n : ℕ) (σ τ : State (Prod (TensorPower a n) (TensorPower b n))),
      |(entanglementCost σ).toReal - (entanglementCost τ).toReal| ≤
        winterBound (min (Fintype.card a) (Fintype.card b)) n (winterX σ τ))
    (hDnonneg : ∀ ξ : State (Prod a b), (0 : EReal) ≤ ξ.relativeEntropy ρ)
    (hFaith : ∀ ξ : State (Prod a b), ξ.relativeEntropy ρ = 0 → ξ = ρ)
    (hConvD : ∀ (ξ : State (Prod a b)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      (mixState t ξ ρ ht0 ht1).relativeEntropy ρ ≤ (1 - t) * ξ.relativeEntropy ρ)
    (hCont : ∀ (ξ : State (Prod a b)) (ε : ℝ), 0 < ε →
      ∃ δ : ℝ, ∃ (hδ : 0 < δ ∧ δ ≤ 1), ∀ (t : ℝ) (ht0 : 0 < t) (htδ : t < δ),
        |(entanglementCost (mixState t ξ ρ ht0.le (htδ.le.trans hδ.2))).toReal -
          (entanglementCost ξ).toReal| < ε) :
    ConverseCostHypothesis ρ :=
  converseCostHypothesis_of_reliabilityConverse ρ hfin hAdd hMono hSub hWinter hDnonneg
    hFaith hConvD hCont

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ ω χ : State (Prod a b))
    (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1)
    (hρ : ρ = convexMix w hw0.le hw1.le ω χ)
    (hfin : ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (σ : State (Prod A B)), entanglementCost σ ≠ ⊤)
    (hAdd : ∀ (σ : State (Prod a b)) (n : ℕ), 1 ≤ n →
      entanglementCost (σ.tensorPowerBipartite n) = (n : ℝ≥0∞) * entanglementCost σ)
    (hMono : ∀ (n budget : ℕ)
      (Q : MultiRoundLOCC (Prod (TensorPower a n) (BellHalf budget))
        (Prod (TensorPower b n) (BellHalf budget)) (TensorPower a n) (TensorPower b n))
      (σ : State (Prod (TensorPower a n) (TensorPower b n))),
      entanglementCost ((effectiveChannel budget Q).applyState σ) ≤
        entanglementCost
          ((appendBellResource (a := TensorPower a n) (b := TensorPower b n) budget).applyState σ))
    (hSub : ∀ (n budget : ℕ) (σ : State (Prod (TensorPower a n) (TensorPower b n))),
      entanglementCost
        ((appendBellResource (a := TensorPower a n) (b := TensorPower b n) budget).applyState σ) ≤
        entanglementCost σ + (budget : ℝ≥0∞))
    (hWinter : ∀ (n : ℕ) (σ τ : State (Prod (TensorPower a n) (TensorPower b n))),
      |(entanglementCost σ).toReal - (entanglementCost τ).toReal| ≤
        winterBound (min (Fintype.card a) (Fintype.card b)) n (winterX σ τ))
    (hDnonneg : ∀ ξ : State (Prod a b), (0 : EReal) ≤ ξ.relativeEntropy ρ)
    (hFaith : ∀ ξ : State (Prod a b), ξ.relativeEntropy ρ = 0 → ξ = ρ)
    (hConvD : ∀ (ξ : State (Prod a b)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      (mixState t ξ ρ ht0 ht1).relativeEntropy ρ ≤ (1 - t) * ξ.relativeEntropy ρ)
    (hCont : ∀ (ξ : State (Prod a b)) (ε : ℝ), 0 < ε →
      ∃ δ : ℝ, ∃ (hδ : 0 < δ ∧ δ ≤ 1), ∀ (t : ℝ) (ht0 : 0 < t) (htδ : t < δ),
        |(entanglementCost (mixState t ξ ρ ht0.le (htδ.le.trans hδ.2))).toReal -
          (entanglementCost ξ).toReal| < ε)
    (hconvEC : ECConvexityHypothesis ρ χ)
    (hfinρ : entanglementCost ρ ≠ ⊤)
    (hfinχ : entanglementCost χ ≠ ⊤)
    (hχlt : (entanglementCost χ).toReal < (entanglementCost ρ).toReal)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    ENNReal.ofReal (((entanglementCost ρ).toReal - (entanglementCost χ).toReal) *
        min 1 (Real.sqrt (γ * w * Real.log 2 / (1 - w)))) ≤
      reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) :=
  reliabilityRate_ge_root_of_reliabilityConverse ρ ω χ w hw0 hw1 hρ hfin hAdd hMono hSub
    hWinter hDnonneg hFaith hConvD hCont hconvEC hfinρ hfinχ hχlt γ hγ

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ χ₀ : State (Prod a b))
    (hsep : QIT.IsSeparable.{0, 0, 0} χ₀)
    (hmin : χ₀.relativeEntropy ρ = reverseRelativeEntropy ρ)
    (hrevFin : reverseRelativeEntropy ρ ≠ ⊤)
    (hEpos : 0 < (reverseRelativeEntropy ρ).toReal)
    (hfin : ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (σ : State (Prod A B)), entanglementCost σ ≠ ⊤)
    (hAdd : ∀ (σ : State (Prod a b)) (n : ℕ), 1 ≤ n →
      entanglementCost (σ.tensorPowerBipartite n) = (n : ℝ≥0∞) * entanglementCost σ)
    (hMono : ∀ (n budget : ℕ)
      (Q : MultiRoundLOCC (Prod (TensorPower a n) (BellHalf budget))
        (Prod (TensorPower b n) (BellHalf budget)) (TensorPower a n) (TensorPower b n))
      (σ : State (Prod (TensorPower a n) (TensorPower b n))),
      entanglementCost ((effectiveChannel budget Q).applyState σ) ≤
        entanglementCost
          ((appendBellResource (a := TensorPower a n) (b := TensorPower b n) budget).applyState σ))
    (hSub : ∀ (n budget : ℕ) (σ : State (Prod (TensorPower a n) (TensorPower b n))),
      entanglementCost
        ((appendBellResource (a := TensorPower a n) (b := TensorPower b n) budget).applyState σ) ≤
        entanglementCost σ + (budget : ℝ≥0∞))
    (hWinter : ∀ (n : ℕ) (σ τ : State (Prod (TensorPower a n) (TensorPower b n))),
      |(entanglementCost σ).toReal - (entanglementCost τ).toReal| ≤
        winterBound (min (Fintype.card a) (Fintype.card b)) n (winterX σ τ))
    (hDnonneg : ∀ ξ : State (Prod a b), (0 : EReal) ≤ ξ.relativeEntropy ρ)
    (hFaith : ∀ ξ : State (Prod a b), ξ.relativeEntropy ρ = 0 → ξ = ρ)
    (hConvD : ∀ (ξ : State (Prod a b)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      (mixState t ξ ρ ht0 ht1).relativeEntropy ρ ≤ (1 - t) * ξ.relativeEntropy ρ)
    (hCont : ∀ (ξ : State (Prod a b)) (ε : ℝ), 0 < ε →
      ∃ δ : ℝ, ∃ (hδ : 0 < δ ∧ δ ≤ 1), ∀ (t : ℝ) (ht0 : 0 < t) (htδ : t < δ),
        |(entanglementCost (mixState t ξ ρ ht0.le (htδ.le.trans hδ.2))).toReal -
          (entanglementCost ξ).toReal| < ε)
    (hconvEC : ECConvexityHypothesis ρ χ₀)
    (hconvD : RelativeEntropyConvexityHypothesis ρ)
    (hfaith : ECFaithfulness (a := a) (b := b))
    (hfinρ : entanglementCost ρ ≠ ⊤)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    ENNReal.ofReal ((entanglementCost ρ).toReal *
        min 1 (γ / (reverseRelativeEntropy ρ).toReal)) ≤
      reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) :=
  reliabilityRate_ge_reverseEntropy_of_reliabilityConverse ρ χ₀ hsep hmin hrevFin hEpos hfin
    hAdd hMono hSub hWinter hDnonneg hFaith hConvD hCont hconvEC hconvD hfaith hfinρ γ hγ

/-! ## Axiom audit -/

#print axioms Decoupling.LOCC.convexMix_zero
#print axioms Decoupling.LOCC.convexMix_one
#print axioms Decoupling.LOCC.binaryDivergence_le_sq
#print axioms Decoupling.LOCC.relativeEntropy_convexMix_le_binary
#print axioms Decoupling.LOCC.relativeEntropy_convexMix_le
#print axioms Decoupling.LOCC.relativeEntropy_convexMix_le_paper
#print axioms Decoupling.LOCC.reverseRelativeEntropy_le_of_isSeparable
#print axioms Decoupling.LOCC.converseCost_eq_sub
#print axioms Decoupling.LOCC.converseCost_eq_reliabilityCost
#print axioms Decoupling.LOCC.converseCostMin_nonneg
#print axioms Decoupling.LOCC.converseCostMin_le_of_feasible
#print axioms Decoupling.LOCC.reliabilityRate_ge_converseCost
#print axioms Decoupling.LOCC.reliabilityRate_ge_root
#print axioms Decoupling.LOCC.reliabilityRate_ge_reverseEntropy
#print axioms Decoupling.LOCC.converseCostMin_eq_zero_iff_reverseRelativeEntropy
#print axioms Decoupling.LOCC.converseCostHypothesis_of_reliabilityConverse
#print axioms Decoupling.LOCC.converseCost_eq_entanglementCost_iff_reverseRelativeEntropy
#print axioms Decoupling.LOCC.reliabilityRate_ge_root_of_reliabilityConverse
#print axioms Decoupling.LOCC.reliabilityRate_ge_reverseEntropy_of_reliabilityConverse

end

end Decoupling.LOCC
