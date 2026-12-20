import Decoupling.LOCC.EntanglementCost

/-!
# Operational distillable entanglement

This module introduces the operational entanglement-distillation rate used for
the equality `E_D(ω_p) = E_C(ω_p) = p` (Supplement S9, lines 1445–1447 and
1655).

**Modelling choice for `E_D`.**  The manuscript does not give a displayed
definition of `E_D`; its only operational description is the sentence opening
Theorem `sm:thm:convert` (line 1699): *"Let `E_D(α)` be the supremum of
achievable LOCC rates for distilling Bell pairs with vanishing global
error."*  Modelled on `achievablePrepRate` and `entanglementCost` from
`Decoupling.LOCC.EntanglementCost`, we define a rate `r` to be achievable for
`α` if there is a sequence of adaptive multi-round LOCC protocols
(`MultiRoundLOCC`, the same operational semantics as `Decoupling.LOCC.Core` and
`Decoupling.LOCC.Operational`) taking `α^{⊗n}` to `q_n` physical qubit Bell
pairs (`bellResource (q_n)`) with trace-norm error tending to zero and
`r * n ≤ q_n` eventually.  The external Bell-pair cap is `0`
(`BellHalf 0`): no pre-shared entanglement is supplied, there is no
postselection (every instrument branch is summed in `realization`) and no
catalyst.  `distillableEntanglement α` is the supremum of all achievable
rates.  This is a modelling choice matching line 1699 and is not presented as
the manuscript's own displayed definition.

**The inequality `E_D ≤ E_C`.**  The manuscript asserts `E_D ≤ E_C` at line
1447 without proof or citation.  We isolate the general inequality as the
explicit named hypothesis `DistillableLeEntanglementCost`; a full proof would
require a strong converse for Bell-pair distillation (or a monotone
entanglement measure) and is not carried out here.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology

open Filter QIT

namespace Decoupling.LOCC

noncomputable section

/-! ## Distillation protocols with a deterministic physical Bell cap -/

/-- The effective CPTP map `ω ↦ Λ(ω ⊗ Φ₂^⊗budget)` of an adaptive multi-round
LOCC protocol producing `q` physical qubit Bell pairs, with deterministic
physical Bell cap `budget`. -/
def distillChannel {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget q : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget))
      (BellHalf q) (BellHalf q)) :
    Channel (Prod a b) (Prod (BellHalf q) (BellHalf q)) :=
  P.realization.comp (appendBellResource budget)

@[simp] theorem distillChannel_applyState {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget q : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget))
      (BellHalf q) (BellHalf q))
    (ρ : State (Prod a b)) :
    (distillChannel budget q P).applyState ρ =
      P.realization.applyState ((appendBellResource budget).applyState ρ) := by
  unfold distillChannel
  rw [Channel.applyState_comp]

/-- Full trace-norm distillation error of one adaptive protocol with
deterministic physical Bell cap `budget` and output `q` Bell pairs. -/
def distillError {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget q : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget))
      (BellHalf q) (BellHalf q))
    (ρ : State (Prod a b)) : ℝ :=
  traceNorm (((distillChannel budget q P).applyState ρ).matrix -
    (bellResource q).matrix)

/-- The distillation error is nonnegative. -/
theorem distillError_nonneg {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget q : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget))
      (BellHalf q) (BellHalf q))
    (ρ : State (Prod a b)) : 0 ≤ distillError budget q P ρ :=
  traceNorm_nonneg _

/-- The full trace-norm distillation error is at most two. -/
theorem distillError_le_two {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget q : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget))
      (BellHalf q) (BellHalf q))
    (ρ : State (Prod a b)) : distillError budget q P ρ ≤ 2 := by
  simpa [distillError, State.traceNormDistance, QIT.traceNormDistance] using
    State.traceNormDistance_le_two ((distillChannel budget q P).applyState ρ)
      (bellResource q)

/-! ## Asymptotic distillable entanglement -/

/-- A rate `r` is achievable for `ρ` if there is a sequence of adaptive
multi-round LOCC protocols on `ρ^{⊗n}` with deterministic external Bell cap
`0` (no pre-shared entanglement, no postselection, no catalyst) that output
`q n` physical qubit Bell pairs with trace-norm error tending to zero and
`r * n ≤ q n` eventually.

The eventual bound encodes `liminf q_n / n ≥ r` in the same way that
`achievablePrepRate` encodes the cost bound by `budget n ≤ r * n`; the
supremum over achievable `r` equals the supremum over protocol sequences of
`liminf q_n / n`.  The physical Bell cap is fixed to `0` (`BellHalf 0`):
allowing an unconstrained growing cap would make every rate trivially
achievable. -/
def achievableDistillRate {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (r : ℝ≥0∞) : Prop :=
  ∃ (q : ℕ → ℕ)
    (P : ∀ n : ℕ, MultiRoundLOCC
      (Prod (TensorPower a n) (BellHalf 0))
      (Prod (TensorPower b n) (BellHalf 0))
      (BellHalf (q n)) (BellHalf (q n))),
    Tendsto (fun n : ℕ => distillError 0 (q n) (P n) (ρ.tensorPowerBipartite n))
      atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, r * (n : ℝ≥0∞) ≤ (q n : ℝ≥0∞)

/-- The operational distillable entanglement: supremum of achievable
distillation rates (line 1699).  The empty rate set has supremum zero in
`ℝ≥0∞`. -/
def distillableEntanglement {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | achievableDistillRate ρ r}

/-- Unfolding lemma for the distillable entanglement. -/
theorem distillableEntanglement_eq_sSup {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) :
    distillableEntanglement ρ = sSup {r : ℝ≥0∞ | achievableDistillRate ρ r} := rfl

/-- Decreasing an achievable rate preserves achievability. -/
theorem achievableDistillRate_mono {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {r r' : ℝ≥0∞}
    (hrr' : r ≤ r') (h : achievableDistillRate ρ r') :
    achievableDistillRate ρ r := by
  rcases h with ⟨q, P, herr, hrate⟩
  refine ⟨q, P, herr, ?_⟩
  filter_upwards [hrate] with n hn
  have hmono : r * (n : ℝ≥0∞) ≤ r' * (n : ℝ≥0∞) :=
    mul_le_mul_of_nonneg_right hrr' (zero_le : (0 : ℝ≥0∞) ≤ (n : ℝ≥0∞))
  exact hmono.trans hn

/-- Every achievable rate is at most the distillable entanglement. -/
theorem le_distillableEntanglement {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {r : ℝ≥0∞}
    (h : achievableDistillRate ρ r) : r ≤ distillableEntanglement ρ := by
  unfold distillableEntanglement
  exact le_sSup h

/-- The distillable entanglement is an upper bound on every achievable rate. -/
theorem distillableEntanglement_le_of_forall {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {q : ℝ≥0∞}
    (h : ∀ r : ℝ≥0∞, achievableDistillRate ρ r → r ≤ q) :
    distillableEntanglement ρ ≤ q := by
  unfold distillableEntanglement
  exact sSup_le (fun r hr => h r hr)

/-- The distillable entanglement is nonnegative. -/
theorem distillableEntanglement_nonneg {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) :
    0 ≤ distillableEntanglement ρ := zero_le

/-- The distillable entanglement is at most infinity. -/
theorem distillableEntanglement_le_top {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) :
    distillableEntanglement ρ ≤ ⊤ := le_top

/-- Real-valued rate witness: a concrete protocol sequence with eventual
`r * n ≤ q n` (with `r ≥ 0`) gives distillable entanglement at least
`ofReal r`. -/
theorem le_distillableEntanglement_ofReal {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {q : ℕ → ℕ}
    {P : ∀ n : ℕ, MultiRoundLOCC
      (Prod (TensorPower a n) (BellHalf 0))
      (Prod (TensorPower b n) (BellHalf 0))
      (BellHalf (q n)) (BellHalf (q n))}
    (herr : Tendsto (fun n : ℕ => distillError 0 (q n) (P n) (ρ.tensorPowerBipartite n))
      atTop (𝓝 0))
    {r : ℝ} (hr0 : 0 ≤ r)
    (hrate : ∀ᶠ n : ℕ in atTop, r * (n : ℝ) ≤ (q n : ℝ)) :
    ENNReal.ofReal r ≤ distillableEntanglement ρ := by
  apply le_distillableEntanglement
  refine ⟨q, P, herr, ?_⟩
  filter_upwards [hrate] with n hn
  have hle : ENNReal.ofReal (r * (n : ℝ)) ≤ ENNReal.ofReal (q n : ℝ) :=
    ENNReal.ofReal_le_ofReal hn
  have hleft : ENNReal.ofReal (r * (n : ℝ)) = ENNReal.ofReal r * (n : ℝ≥0∞) := by
    rw [ENNReal.ofReal_mul hr0, ENNReal.ofReal_natCast]
  have hright : ENNReal.ofReal (q n : ℝ) = (q n : ℝ≥0∞) := ENNReal.ofReal_natCast _
  rwa [hleft, hright] at hle

/-! ## The inequality `E_D ≤ E_C` as an explicit hypothesis -/

/-- The pointwise form of the inequality `E_D(α) ≤ E_C(α)`. -/
def DistillableLeEntanglementCostAt {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) : Prop :=
  distillableEntanglement ρ ≤ entanglementCost ρ

/-- The general inequality `E_D(α) ≤ E_C(α)`, asserted in the manuscript at
line 1447 without proof or citation and isolated here as an explicit named
hypothesis. -/
def DistillableLeEntanglementCost : Prop :=
  ∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)), distillableEntanglement ρ ≤ entanglementCost ρ

/-- The general hypothesis implies its pointwise instance. -/
theorem distillableEntanglement_le_entanglementCost_of
    (h : DistillableLeEntanglementCost)
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) : distillableEntanglement ρ ≤ entanglementCost ρ :=
  h ρ

end

end Decoupling.LOCC
