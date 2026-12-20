import Decoupling.Converse.Reweighting
import Decoupling.Converse.ForcedInsertion
import Decoupling.LOCC.ConversionColumns
import Decoupling.LOCC.ResourceMonotonicity
import QIT.Entanglement.Separable
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic

/-!
# Assembly of the converse threshold theorem `th:threshold` and Corollary `cor:threshold`

This module assembles the general-state converse of *Decoupling shared quantum
states with sublinear entanglement* (Theorem `th:threshold`, Eq. `eq:lower`,
proof lines 1089–1133, and Corollary `cor:threshold`, Eqs. `eq:match`,
`eq:threshold`, `eq:moderate`, lines 182–203), together with the one-bit remark
of line 179.

## Conditional hypotheses

The paper's four supporting lemmas are:

* Lemma `sm:lem:centre` (fixed tolerances), formalized in this module as the
  named predicate `CentreHypothesis ρ`;
* Lemma `sm:lem:gain` (additional copies), formalized as the named predicate
  `GainHypothesis ρ` (entanglement of `ρ` together with a core inequality
  `GainHypothesisCore ρ u C₀` quantifying over adaptive multi-round LOCC
  protocols with a physical Bell cap; the repository's `MultiRoundLOCC` and
  `effectiveChannel`); the support hypothesis
  `ThresholdSupportContainsProductVector ρ` is a separate premise of the main
  theorems below;
* Lemma `sm:lem:reweight` and Eq. `sm:eq:forced` (the `sm:eq:forced` issue),
  which are already on `main` in `Decoupling/Converse/Reweighting.lean` and
  `Decoupling/Converse/ForcedInsertion.lean` and are used here without
  assumption.

This file separates the assembly from the proofs of the inputs.
`ThresholdConverse` proves `fixedTolerances_unconditional` and
`additionalCopies_unconditional` and gives the operational and one-bit
lower bounds under the state assumptions. `ThresholdGeneral` supplies
achievability from `eqFree_general` and proves the two-sided results.

The conditional corollaries here use the following interfaces.

* `BudgetUpperHypothesis ρ` is Eq. `eq:budget-upper`:
  `e_n(b;ρ) ≤ C'_ρ 2^{-c'_ρ b²/n}` for `b ≥ 0`;
* `LinearZeroErrorBudgetHypothesis ρ` is the `h = n` case of Theorem
  `th:universal` used at line 202: some `K_ρ` Bell pairs per copy give exact
  decoupling, i.e. `e_n(K_ρ n; ρ) = 0`.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker NNReal Topology

open Filter QIT

open Decoupling.LOCC

namespace Decoupling.Converse

noncomputable section

/-! ## Entanglement, support assumptions and the hypothesis interfaces -/

/-- The `Type 0` specialization of QIT's separability predicate used by the
converse threshold statements. -/
abbrev ThresholdIsSeparable {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] : State (Prod a b) → Prop :=
  QIT.IsSeparable.{0, 0, 0}

/-- A bipartite state is entangled when it is not separable. -/
def ThresholdIsEntangled {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) : Prop :=
  ¬ ThresholdIsSeparable ρ

/-- The support of `ρ` contains a unit product vector `ψ_A ⊗ ψ_B`. -/
def ThresholdSupportContainsProductVector {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) : Prop :=
  ∃ (ψA : PureVector a) (ψB : PureVector b), InSupport ρ (ψA.prod ψB)

/-- Monomials `T` on the `j`-copy system satisfying `0 ≤ T ≤ I`. -/
def thresholdEffectSet (X : Type) [Fintype X] [DecidableEq X] : Set (CMatrix X) :=
  { T | T.PosSemidef ∧ (1 - T).PosSemidef }

/-- The separable states on `A^j B^j` of Eq. `sm:eq:testing`. -/
def thresholdSeparableSet {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (j : ℕ) :
    Set (State (Prod (TensorPower a j) (TensorPower b j))) :=
  { τ | ThresholdIsSeparable τ }

/-- Effects `T` feasible for the testing exponent `H_j(ε)`: `0 ≤ T ≤ I` and
`Tr(α_j T) ≥ 1 - ε`. -/
def thresholdFeasibleEffects {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (j : ℕ) (ε : ℝ) :
    Set (CMatrix (Prod (TensorPower a j) (TensorPower b j))) :=
  { T | T ∈ thresholdEffectSet (Prod (TensorPower a j) (TensorPower b j)) ∧
      1 - ε ≤ (Matrix.trace ((ρ.tensorPowerBipartite j).matrix * T)).re }

/-- The maximum acceptance `max_{τ ∈ S_j} Tr(τ T)` appearing in
Eq. `sm:eq:testing`. -/
def thresholdSeparableMax {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (j : ℕ)
    (T : CMatrix (Prod (TensorPower a j) (TensorPower b j))) : ℝ :=
  sSup { x : ℝ | ∃ τ : State (Prod (TensorPower a j) (TensorPower b j)),
      ThresholdIsSeparable τ ∧ x = (Matrix.trace (τ.matrix * T)).re }

/-- The separable hypothesis-testing exponent `H_j(ε)` of
Eq. `sm:eq:testing` (base-two logarithm):
`-log₂ min_{0≤T≤I, Tr(α_j T) ≥ 1-ε} max_{τ∈S_j} Tr(τ T)`.

Since `x ↦ -log₂ x` is antitone, `-log₂ (inf_T max_τ Tr(τ T))` is the
supremum of `-log₂ (max_τ Tr(τ T))` over the feasible effects `T`, hence the
`sSup` below (not an `sInf`). -/
def thresholdTestingExponent {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (j : ℕ) (ε : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ T : CMatrix (Prod (TensorPower a j) (TensorPower b j)),
      T ∈ thresholdFeasibleEffects ρ j ε ∧
      y = - Real.logb 2 (thresholdSeparableMax j T) }

/-- Lemma `sm:lem:centre` (fixed tolerances), stated as an explicit hypothesis:
there is `C_ρ > 0` with `H_j(1/2) - H_j(1/4) ≤ C_ρ √j` for all `j ≥ 1`. -/
def CentreHypothesis {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j →
    thresholdTestingExponent ρ j (1 / 2) - thresholdTestingExponent ρ j (1 / 4) ≤
      C * Real.sqrt (j : ℝ)

/-- Effective channel of an adaptive LOCC protocol with a physical Bell cap,
for arbitrary input and output registers (generalizing `effectiveChannel`,
which is the special case of equal input and output registers). -/
def thresholdEffectiveChannel {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) c d) :
    Channel (Prod a b) (Prod c d) :=
  P.realization.comp (appendBellResource (a := a) (b := b) budget)

/-- For same-register protocols, `thresholdEffectiveChannel` is the
repository's `effectiveChannel`. -/
theorem thresholdEffectiveChannel_eq_effectiveChannel
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b) :
    thresholdEffectiveChannel budget P = effectiveChannel budget P := rfl

/-- The load-bearing content of Lemma `sm:lem:gain` for fixed constants
`u, C_0 > 0`: every budget-`budget` LOCC protocol mapping `α_m` to within
`1/4` of `α_{m+k}` satisfies `budget ≥ k u - C_0 √(m+k)`. -/
def GainHypothesisCore {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (u C₀ : ℝ) : Prop :=
  ∀ (m k budget : ℕ), 1 ≤ k →
    ∀ P : MultiRoundLOCC
        (Prod (TensorPower a m) (BellHalf budget))
        (Prod (TensorPower b m) (BellHalf budget))
        (TensorPower a (m + k)) (TensorPower b (m + k)),
      traceNorm (((thresholdEffectiveChannel budget P).applyState
            (ρ.tensorPowerBipartite m)).matrix -
          (ρ.tensorPowerBipartite (m + k)).matrix) ≤ (1 / 4 : ℝ) →
      (budget : ℝ) ≥ (k : ℝ) * u - C₀ * Real.sqrt ((m + k : ℕ) : ℝ)

/-- Lemma `sm:lem:gain` (additional copies), stated as an explicit hypothesis
with the paper's constants `u_ρ, C_0 > 0`.  Here `m = n - k`, so the target
state is `α_{m+k} = ρ^{⊗(m+k)}` and the input is `α_m`.

The hypothesis is `ThresholdIsEntangled ρ` together with `GainHypothesisCore ρ
u C₀`, which is stated for every adaptive multi-round LOCC protocol with the
physical Bell resource supplied (`thresholdEffectiveChannel`, i.e. the
paper's `Λ` acting on `α_m ⊗ Φ_2^{⊗budget}`).  It does not include the
product-vector support condition, which is a separate premise
(`ThresholdSupportContainsProductVector ρ`) of the main theorems. -/
def GainHypothesis {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) : Prop :=
  ThresholdIsEntangled ρ ∧
    ∃ (u C₀ : ℝ), 0 < u ∧ 0 < C₀ ∧ GainHypothesisCore ρ u C₀

/-- Eq. `eq:budget-upper`: the achievability upper bound
`e_n(b;ρ) ≤ C'_ρ 2^{-c'_ρ b²/n}` for `b ≥ 0`, stated as an explicit
hypothesis because the Roadmap A chain is not yet on `main`. -/
def BudgetUpperHypothesis {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) : Prop :=
  ∃ (C' c' : ℝ), 0 < C' ∧ 0 < c' ∧ ∀ (n budget : ℕ), 1 ≤ n →
    iidOperationalError n budget ρ ≤
      C' * (2 : ℝ) ^ (-(c' * (budget : ℝ) ^ 2 / (n : ℝ)))

/-- The `h = n` case of Theorem `th:universal` used at line 202: some fixed
linear budget `K_ρ n` achieves exact decoupling of `ρ^{⊗n}`.  This is an
explicit hypothesis because the repository's exact-preparation theorem
`operationalError_teleportationTarget_zero` only covers a qubit tensor-power
Bob register. -/
def LinearZeroErrorBudgetHypothesis {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n → iidOperationalError n (K * n) ρ = 0

/-- The choice of the number `k` of inserted copies in the proof of Theorem
`th:threshold`: `k = ⌈(b + (C_0 + 1) √n) / u_ρ⌉`. -/
def thresholdK (u C₀ : ℝ) (n b : ℕ) : ℕ :=
  ⌈((b : ℝ) + (C₀ + 1) * Real.sqrt (n : ℝ)) / u⌉₊

/-! ## Auxiliary lemmas on the Bernoulli ensemble and the insertion state -/

/-! ### Reindexing the Bernoulli ensemble to `A^n × B^n` -/

/-- The Bernoulli ensemble of `ρ_z = ⊗_i (z_i = 1 ? χ : ω)`, with the tensor
power `TensorPower (Prod a b) n` relabeled as `A^n × B^n`. -/
private def reindexedBernoulliEnsemble {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b]
    (χ ω : State (Prod a b)) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) :
    Ensemble (Fin n → Bool) (Prod (TensorPower a n) (TensorPower b n)) where
  probs z := (bernoulliEnsemble χ ω w hw0 hw1 n).probs z
  weights_sum := (bernoulliEnsemble χ ω w hw0 hw1 n).weights_sum
  states z := ((bernoulliEnsemble χ ω w hw0 hw1 n).states z).reindex
    (tensorPowerProdEquiv a b n)

private lemma reindexedBernoulliEnsemble_probs_coe
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (χ ω : State (Prod a b)) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ)
    (z : Fin n → Bool) :
    ((reindexedBernoulliEnsemble χ ω w hw0 hw1 n).probs z : ℝ) =
      bernoulliBitWeight w n z :=
  bernoulliEnsemble_probs_coe χ ω w hw0 hw1 n z

private lemma ensemble_averageState_matrix_complex
    {ι X : Type} [Fintype ι] [Fintype X] [DecidableEq X] (E : Ensemble ι X) :
    E.averageState.matrix = ∑ z, (((E.probs z : ℝ)) : ℂ) • (E.states z).matrix := by
  rw [Ensemble.averageState_matrix]
  refine Finset.sum_congr rfl fun z _ => ?_
  ext i j
  simp [NNReal.smul_def, Complex.real_smul]

private lemma reindexedBernoulliEnsemble_averageState
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (χ ω ρ : State (Prod a b)) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hdecomp : ρ.matrix = w • χ.matrix + (1 - w) • ω.matrix) (n : ℕ) :
    (reindexedBernoulliEnsemble χ ω w hw0 hw1 n).averageState =
      ρ.tensorPowerBipartite n := by
  let E0 := bernoulliEnsemble χ ω w hw0 hw1 n
  let e := tensorPowerProdEquiv a b n
  have hmean : E0.averageState = ρ.tensorPower n :=
    bernoulliEnsemble_averageState_eq_tensorPower χ ω ρ w hw0 hw1 hdecomp n
  apply State.ext
  ext x y
  rw [ensemble_averageState_matrix_complex (E := reindexedBernoulliEnsemble χ ω w hw0 hw1 n)]
  rw [show ρ.tensorPowerBipartite n = ((ρ.tensorPower n).reindex e) from rfl]
  rw [← hmean]
  rw [State.reindex_matrix, Matrix.submatrix_apply]
  rw [ensemble_averageState_matrix_complex (E := E0)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro z _
  have hst : ((reindexedBernoulliEnsemble χ ω w hw0 hw1 n).states z).matrix x y =
      (E0.states z).matrix (e.symm x) (e.symm y) := by
    simp [reindexedBernoulliEnsemble, E0, e, State.reindex_matrix]
  rw [hst]
  have hpr : ((reindexedBernoulliEnsemble χ ω w hw0 hw1 n).probs z : ℝ) =
      (E0.probs z : ℝ) := rfl
  rw [hpr]

private lemma reindexedBernoulliEnsemble_bitMixtureWeight_sum_one
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (χ ω : State (Prod a b)) (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1)
    {n k : ℕ} (hk : k ≤ n) :
    ∑ z : Fin n → Bool,
      ((reindexedBernoulliEnsemble χ ω w hw0.le hw1.le n).probs z : ℝ) *
        forcedWeight w n k z = 1 := by
  simp_rw [reindexedBernoulliEnsemble_probs_coe]
  simpa [bitMixtureWeight] using
    sum_bitWeight_mul_forcedWeight_eq_one (w := w) hw0 hw1 hk

/-- The reweighted Bernoulli state `β_k = E[W ρ_z]` agrees with the forced
mixture state `forcedMixtureState`, viewed on `A^n × B^n`. -/
private lemma reweightedState_eq_forcedMixtureState_reindex
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (χ ω : State (Prod a b)) (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1)
    (n k : ℕ) (hk : k ≤ n)
    (hW : ∀ z : Fin n → Bool, 0 ≤ forcedWeight w n k z)
    (hWsum : ∑ z : Fin n → Bool,
      ((reindexedBernoulliEnsemble χ ω w hw0.le hw1.le n).probs z : ℝ) *
        forcedWeight w n k z = 1) :
    reweightedState (reindexedBernoulliEnsemble χ ω w hw0.le hw1.le n)
        (forcedWeight w n k) hW hWsum =
      (forcedMixtureState χ ω w hw0 hw1 n k hk).reindex
        (tensorPowerProdEquiv a b n) := by
  let E := reindexedBernoulliEnsemble χ ω w hw0.le hw1.le n
  let E0 := bernoulliEnsemble χ ω w hw0.le hw1.le n
  let e := tensorPowerProdEquiv a b n
  apply State.ext
  ext x y
  rw [State.reindex_matrix, Matrix.submatrix_apply]
  have hL : (reweightedState E (forcedWeight w n k) hW hWsum).matrix x y =
      ∑ z : Fin n → Bool,
        ((((E.probs z : ℝ) * forcedWeight w n k z : ℝ)) : ℂ) *
          (E.states z).matrix x y := by
    simp [E, reweightedState, Matrix.sum_apply, Matrix.smul_apply]
  have hR : (forcedMixtureState χ ω w hw0 hw1 n k hk).matrix (e.symm x) (e.symm y) =
      ∑ z : Fin n → Bool,
        ((((bitMixtureWeight w n k z : ℝ)) : ℂ) *
          (bitProductState χ ω z).matrix (e.symm x) (e.symm y)) := by
    simp [e, forcedMixtureState, probAverage_matrix, Matrix.sum_apply,
      Matrix.smul_apply, Complex.real_smul]
  rw [hL, hR]
  apply Finset.sum_congr rfl
  intro z _
  have hst : (E.states z).matrix x y =
      (bitProductState χ ω z).matrix (e.symm x) (e.symm y) := by
    change (((bernoulliEnsemble χ ω w hw0.le hw1.le n).states z).reindex e).matrix x y =
      (bitProductState χ ω z).matrix (e.symm x) (e.symm y)
    rw [State.reindex_matrix]
    rfl
  have hpr : ((E.probs z : ℝ)) = bernoulliBitWeight w n z :=
    reindexedBernoulliEnsemble_probs_coe χ ω w hw0.le hw1.le n z
  rw [hst, hpr]
  simp [bitMixtureWeight]

/-- The realization of the insertion-plus-shuffle protocol applied to `α_m`
is the reweighted Bernoulli state `β_k` of Eq. `sm:eq:forced`. -/
private lemma insertionShuffleProtocol_applyState_eq_reweightedState
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (ψA : PureVector a) (ψB : PureVector b)
    (ω : State (Prod a b)) (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1)
    (hdecomp : ρ.matrix = w • (ψA.state.prod ψB.state).matrix + (1 - w) • ω.matrix)
    (m k : ℕ) :
    (insertionShuffleProtocol ψA ψB m k).realization.applyState
        (ρ.tensorPowerBipartite m) =
      reweightedState
        (reindexedBernoulliEnsemble (ψA.state.prod ψB.state) ω w hw0.le hw1.le (m + k))
        (forcedWeight w (m + k) k)
        (forcedWeight_nonneg hw0.le (m + k) k)
        (reindexedBernoulliEnsemble_bitMixtureWeight_sum_one
          (ψA.state.prod ψB.state) ω w hw0 hw1 (n := m + k) (k := k) (by omega)) := by
  rw [insertionShuffleProtocol_realization_applyState_beta]
  rw [subsetAverageState_eq_forcedMixtureState (ψA.state.prod ψB.state) ω ρ w hw0 hw1
    hdecomp m k]
  exact (reweightedState_eq_forcedMixtureState_reindex (ψA.state.prod ψB.state) ω w hw0 hw1
    (m + k) k (by omega) _ _).symm

/-! ### Lifting the insertion protocol across the physical Bell registers -/

private lemma spectatorEquiv_eq_resourceInputEquiv
    (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (budget : ℕ) :
    spectatorEquiv A B (BellHalf budget) (BellHalf budget) =
      resourceInputEquiv A B (BellHalf budget) := rfl

private lemma state_reindex_reindex_symm {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ρ : State α) (e : α ≃ β) :
    (ρ.reindex e).reindex e.symm = ρ := by
  apply State.ext
  ext i j
  simp [State.reindex]

/-- Lifting a zero-Bell protocol across the Bell-half spectator registers and
then appending the physical Bell resource commutes with appending the Bell
resource after the protocol. -/
private lemma liftSpectator_applyState_appendBellResource
    {A' B' A B : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (budget : ℕ) (Q : MultiRoundLOCC A' B' A B) (σ : State (Prod A' B')) :
    ((Q.liftSpectator (BellHalf budget) (BellHalf budget)).realization).applyState
        ((appendBellResource (a := A') (b := B') budget).applyState σ) =
      (appendBellResource (a := A) (b := B) budget).applyState
        (Q.realization.applyState σ) := by
  rw [liftSpectator_realization_map]
  unfold spectatorChannel
  rw [Channel.applyState_comp, Channel.applyState_comp]
  rw [Channel.reindex_applyState, Channel.reindex_applyState]
  rw [appendBellResource_applyState, appendBellResource_applyState]
  have h_in : spectatorEquiv A' B' (BellHalf budget) (BellHalf budget) =
      resourceInputEquiv A' B' (BellHalf budget) := rfl
  have h_out : spectatorEquiv A B (BellHalf budget) (BellHalf budget) =
      resourceInputEquiv A B (BellHalf budget) := rfl
  rw [h_in, h_out, state_reindex_reindex_symm]
  rw [Channel.applyState_prod, State.idChannel_applyState]

/-- Composing a budget-`budget` protocol with a zero-Bell protocol lifted
across the Bell registers gives an effective channel acting first by the
zero-Bell protocol and then by the budget-`budget` protocol. -/
private lemma thresholdEffectiveChannel_seq_liftSpectator_eq
    {A' B' A B : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (budget : ℕ) (Q : MultiRoundLOCC A' B' A B)
    (P : MultiRoundLOCC (Prod A (BellHalf budget)) (Prod B (BellHalf budget)) A B)
    (σ : State (Prod A' B')) :
    (thresholdEffectiveChannel budget
        (MultiRoundLOCC.seq (Q.liftSpectator (BellHalf budget) (BellHalf budget)) P)).applyState σ =
      (effectiveChannel budget P).applyState (Q.realization.applyState σ) := by
  unfold thresholdEffectiveChannel effectiveChannel
  rw [Channel.applyState_comp, MultiRoundLOCC.seq_realization_applyState,
    liftSpectator_applyState_appendBellResource]
  rw [Channel.applyState_comp]

/-! ## The choice of the number of inserted copies -/

/-- Properties of the choice `k = ⌈(b + (C_0 + 1) √n) / u_ρ⌉` in the proof of
Theorem `th:threshold` (lines 1115–1120 and the estimate `k²/n = O_ρ(1 + b²/n)`):

for `n ≥ n₀`, `0 ≤ b ≤ (u/4) n`:
* `1 ≤ k` and `k ≤ n / 2` (hence `k ≤ n`);
* `k u - C_0 √n ≥ b + √n`;
* `k² / n ≤ K (1 + b²/n)` with `K = 3/u² + 3 (C_0+1)²/u² + 3`.

These estimates are uniform in `b`. -/
theorem threshold_k_bounds {u C₀ : ℝ} (hu : 0 < u) (hC₀ : 0 < C₀) :
    ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ (n budget : ℕ), n₀ ≤ n →
        (budget : ℝ) ≤ (u / 4) * (n : ℝ) →
        1 ≤ thresholdK u C₀ n budget ∧
        thresholdK u C₀ n budget ≤ n ∧
        2 * thresholdK u C₀ n budget ≤ n ∧
        (thresholdK u C₀ n budget : ℝ) * u - C₀ * Real.sqrt (n : ℝ) ≥
          (budget : ℝ) + Real.sqrt (n : ℝ) ∧
        ((thresholdK u C₀ n budget : ℝ) ^ 2) / (n : ℝ) ≤
          (3 / u ^ 2 + 3 * (C₀ + 1) ^ 2 / u ^ 2 + 3) *
            (1 + (budget : ℝ) ^ 2 / (n : ℝ)) := by
  let A : ℝ := C₀ + 1
  have hA : 0 < A := by dsimp [A]; linarith
  let n₀ : ℕ := max 8 (Nat.ceil ((8 * A / u) ^ 2) + 1)
  refine ⟨n₀, by omega, ?_⟩
  intro n budget hn hbudget
  let k : ℕ := thresholdK u C₀ n budget
  let y : ℝ := ((budget : ℝ) + A * Real.sqrt (n : ℝ)) / u
  have hn8 : 8 ≤ n := le_trans (le_max_left 8 _) hn
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn8R : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hx_le_n : (8 * A / u) ^ 2 ≤ (n : ℝ) := by
    have hceil : (Nat.ceil ((8 * A / u) ^ 2) : ℝ) < (8 * A / u) ^ 2 + 1 :=
      Nat.ceil_lt_add_one (sq_nonneg _)
    have hn_lower : (Nat.ceil ((8 * A / u) ^ 2) + 1 : ℕ) ≤ n :=
      le_trans (le_max_right 8 _) hn
    have hnR' : ((Nat.ceil ((8 * A / u) ^ 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lower
    push_cast at hnR'
    have hle_ceil : (8 * A / u) ^ 2 ≤ (Nat.ceil ((8 * A / u) ^ 2) : ℝ) :=
      Nat.le_ceil _
    linarith
  have hsqrt_ge : 8 * A / u ≤ Real.sqrt (n : ℝ) := by
    have hsq : Real.sqrt ((8 * A / u) ^ 2) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt hx_le_n
    have hval : Real.sqrt ((8 * A / u) ^ 2) = 8 * A / u := by
      rw [Real.sqrt_sq (by positivity)]
    rwa [hval] at hsq
  have hypos : 0 < y := by
    dsimp [y]
    apply div_pos _ hu
    have hAbig : 0 < A * Real.sqrt (n : ℝ) := mul_pos hA hsqrt_pos
    have hb0 : (0 : ℝ) ≤ (budget : ℝ) := by positivity
    linarith
  have hk_def : k = Nat.ceil y := rfl
  have hk_ge_one : 1 ≤ k := by
    rw [hk_def]
    exact (Nat.one_le_ceil_iff (R := ℝ) (a := y)).mpr hypos
  have hy_le_k : y ≤ (k : ℝ) := by
    rw [hk_def]
    exact Nat.le_ceil y
  have hk_lt : (k : ℝ) < y + 1 := by
    rw [hk_def]
    exact Nat.ceil_lt_add_one hypos.le
  have hmain_gain : (k : ℝ) * u - C₀ * Real.sqrt (n : ℝ) ≥
      (budget : ℝ) + Real.sqrt (n : ℝ) := by
    have hmul : (budget : ℝ) + A * Real.sqrt (n : ℝ) ≤ (k : ℝ) * u := by
      have := (div_le_iff₀ hu).mp hy_le_k
      simpa [mul_comm] using this
    dsimp [A] at hmul
    linarith
  have hbudget_div : (budget : ℝ) / u ≤ (n : ℝ) / 4 := by
    have hmul : (budget : ℝ) ≤ (n : ℝ) / 4 * u := by
      have := hbudget
      have hre : (u / 4) * (n : ℝ) = (n : ℝ) / 4 * u := by ring
      linarith
    exact (div_le_iff₀ hu).mpr hmul
  have hAterm : A / u * Real.sqrt (n : ℝ) ≤ (n : ℝ) / 8 := by
    have hsqrt_ge' : 8 * (A / u) ≤ Real.sqrt (n : ℝ) := by
      have h : 8 * A / u = 8 * (A / u) := by ring
      linarith
    have hcoef : A / u ≤ Real.sqrt (n : ℝ) / 8 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hsqrt_pos.le
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt hnR.le
    calc A / u * Real.sqrt (n : ℝ)
        ≤ Real.sqrt (n : ℝ) / 8 * Real.sqrt (n : ℝ) := hmul
      _ = (n : ℝ) / 8 := by rw [div_mul_eq_mul_div, hsq]
  have hk_le_half : (k : ℝ) ≤ (n : ℝ) / 2 := by
    have h1 : (k : ℝ) < y + 1 := hk_lt
    have hy_eq : y + 1 = (budget : ℝ) / u + A / u * Real.sqrt (n : ℝ) + 1 := by
      dsimp [y]
      field_simp [hu.ne']
    have h1le : (1 : ℝ) ≤ (n : ℝ) / 8 := by linarith
    rw [hy_eq] at h1
    linarith
  have h2k : 2 * k ≤ n := by
    have : ((2 * k : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hkn : k ≤ n := by omega
  have hk_sq : (k : ℝ) ^ 2 ≤
      3 * ((budget : ℝ) ^ 2 + A ^ 2 * (n : ℝ) + u ^ 2) / u ^ 2 := by
    have hy1_nonneg : 0 ≤ y + 1 := by linarith [hypos]
    have h1 : (k : ℝ) ^ 2 ≤ (y + 1) ^ 2 := by
      have := hk_lt.le
      exact pow_le_pow_left₀ (by positivity) this 2
    have hy1 : y + 1 = ((budget : ℝ) + A * Real.sqrt (n : ℝ) + u) / u := by
      dsimp [y]
      field_simp [hu.ne']
    have hnum_nonneg : 0 ≤ (budget : ℝ) + A * Real.sqrt (n : ℝ) + u := by positivity
    have h2 : ((budget : ℝ) + A * Real.sqrt (n : ℝ) + u) ^ 2 / u ^ 2 =
        (y + 1) ^ 2 := by
      rw [hy1]
      ring
    rw [← h2] at h1
    have h3 : ((budget : ℝ) + A * Real.sqrt (n : ℝ) + u) ^ 2 ≤
        3 * ((budget : ℝ) ^ 2 + (A * Real.sqrt (n : ℝ)) ^ 2 + u ^ 2) := by
      nlinarith [sq_nonneg ((budget : ℝ) - A * Real.sqrt (n : ℝ)),
        sq_nonneg (A * Real.sqrt (n : ℝ) - u),
        sq_nonneg ((budget : ℝ) - u)]
    have hsq : (A * Real.sqrt (n : ℝ)) ^ 2 = A ^ 2 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hnR.le]
    rw [hsq] at h3
    have hu2 : 0 < u ^ 2 := by positivity
    calc (k : ℝ) ^ 2
        ≤ ((budget : ℝ) + A * Real.sqrt (n : ℝ) + u) ^ 2 / u ^ 2 := h1
      _ ≤ 3 * ((budget : ℝ) ^ 2 + A ^ 2 * (n : ℝ) + u ^ 2) / u ^ 2 :=
          div_le_div_of_nonneg_right h3 hu2.le
  have hK_bound : ((k : ℝ) ^ 2) / (n : ℝ) ≤
      (3 / u ^ 2 + 3 * A ^ 2 / u ^ 2 + 3) * (1 + (budget : ℝ) ^ 2 / (n : ℝ)) := by
    have hK_eq : (3 / u ^ 2 + 3 * A ^ 2 / u ^ 2 + 3) =
        3 * (1 + A ^ 2 + u ^ 2) / u ^ 2 := by
      field_simp [hu.ne']
    have hineq : (budget : ℝ) ^ 2 + A ^ 2 * (n : ℝ) + u ^ 2 ≤
        (1 + A ^ 2 + u ^ 2) * ((n : ℝ) + (budget : ℝ) ^ 2) := by
      have hn1 : 0 ≤ (n : ℝ) - 1 := by linarith
      have hb2 : 0 ≤ (budget : ℝ) ^ 2 := sq_nonneg _
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg hn1 (sq_nonneg u), mul_nonneg hb2 (sq_nonneg A),
        mul_nonneg hb2 hu2, mul_nonneg (by linarith : 0 ≤ (n : ℝ) + (budget : ℝ) ^ 2)
          (sq_nonneg A)]
    have hmul : (k : ℝ) ^ 2 ≤
        3 * ((budget : ℝ) ^ 2 + A ^ 2 * (n : ℝ) + u ^ 2) / u ^ 2 := hk_sq
    have hstep : 3 * ((budget : ℝ) ^ 2 + A ^ 2 * (n : ℝ) + u ^ 2) / u ^ 2 ≤
        3 * ((1 + A ^ 2 + u ^ 2) * ((n : ℝ) + (budget : ℝ) ^ 2)) / u ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [mul_le_mul_of_nonneg_left hineq (by norm_num : (0 : ℝ) ≤ 3)]
    have hfinal : 3 * ((1 + A ^ 2 + u ^ 2) * ((n : ℝ) + (budget : ℝ) ^ 2)) / u ^ 2 =
        3 * (1 + A ^ 2 + u ^ 2) / u ^ 2 * ((n : ℝ) + (budget : ℝ) ^ 2) := by
      ring
    have hle : 3 * (1 + A ^ 2 + u ^ 2) / u ^ 2 * ((n : ℝ) + (budget : ℝ) ^ 2) =
        3 * (1 + A ^ 2 + u ^ 2) / u ^ 2 * ((n : ℝ) * (1 + (budget : ℝ) ^ 2 / (n : ℝ))) := by
      field_simp [hnR.ne']
    rw [hle] at hfinal
    have hKpos : 0 ≤ 3 * (1 + A ^ 2 + u ^ 2) / u ^ 2 := by positivity
    calc ((k : ℝ) ^ 2) / (n : ℝ)
        ≤ (3 * ((1 + A ^ 2 + u ^ 2) * ((n : ℝ) + (budget : ℝ) ^ 2)) / u ^ 2) / (n : ℝ) :=
          div_le_div_of_nonneg_right (hmul.trans hstep) hnR.le
      _ = 3 * (1 + A ^ 2 + u ^ 2) / u ^ 2 * ((1 + (budget : ℝ) ^ 2 / (n : ℝ))) := by
          rw [hfinal]
          field_simp [hnR.ne']
      _ = (3 / u ^ 2 + 3 * A ^ 2 / u ^ 2 + 3) * (1 + (budget : ℝ) ^ 2 / (n : ℝ)) := by
          rw [hK_eq]
  refine ⟨hk_ge_one, hkn, h2k, by simpa [A] using hmain_gain, ?_⟩
  simpa [A] using hK_bound

/-! ## The reweighting lower bound for a fixed insertion size -/

private lemma reweightSecondMoment_reindexedBernoulli
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (χ ω : State (Prod a b)) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n k : ℕ) :
    reweightSecondMoment (reindexedBernoulliEnsemble χ ω w hw0 hw1 n) (forcedWeight w n k) =
      forcedSecondMoment w n k := by
  unfold reweightSecondMoment forcedSecondMoment
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [reindexedBernoulliEnsemble_probs_coe]

/-- Step 2–5 of the proof of Theorem `th:threshold` for an arbitrary insertion
size `k ≥ 1` satisfying the contradiction inequality `k u - C_0 √(m+k) > b`:
every budget-`b` protocol on `m + k` copies fails by more than `1/4` on the
inserted state `β_k`, and Eq. `sm:eq:reweight` plus Eq. `sm:eq:forced` give

`e_{m+k}(b;ρ) ≥ (1/32) exp(-(w^{-1}-1) k²/(m+k))`.

This is conditional on `GainHypothesisCore ρ u C_0` (Lemma `sm:lem:gain`). -/
private lemma threshold_error_lower_of_gain
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (ψA : PureVector a) (ψB : PureVector b)
    (ω : State (Prod a b)) (w : ℝ)
    (hw0 : 0 < w) (hw1 : w < 1)
    (hdecomp : ρ.matrix = w • (ψA.state.prod ψB.state).matrix + (1 - w) • ω.matrix)
    (u C₀ : ℝ) (hGainCore : GainHypothesisCore ρ u C₀)
    (m k budget : ℕ) (hk1 : 1 ≤ k)
    (hcontra : (budget : ℝ) < (k : ℝ) * u - C₀ * Real.sqrt ((m + k : ℕ) : ℝ)) :
    (1 / 32 : ℝ) * Real.exp (-((w⁻¹ - 1) * (k : ℝ) ^ 2 / ((m + k : ℕ) : ℝ))) ≤
        iidOperationalError (m + k) budget ρ := by
  let n : ℕ := m + k
  have hkn : k ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  let χ : State (Prod a b) := ψA.state.prod ψB.state
  let E := reindexedBernoulliEnsemble χ ω w hw0.le hw1.le n
  have hE : E.averageState = ρ.tensorPowerBipartite n :=
    reindexedBernoulliEnsemble_averageState χ ω ρ w hw0.le hw1.le hdecomp n
  let W : (Fin n → Bool) → ℝ := forcedWeight w n k
  have hW : ∀ z, 0 ≤ W z := forcedWeight_nonneg hw0.le n k
  have hWsum : ∑ z : Fin n → Bool, (E.probs z : ℝ) * W z = 1 := by
    have h := reindexedBernoulliEnsemble_bitMixtureWeight_sum_one χ ω w hw0 hw1
      (n := n) (k := k) hkn
    simpa [E, W] using h
  let β : State (Prod (TensorPower a n) (TensorPower b n)) :=
    reweightedState E W hW hWsum
  have hβ : (insertionShuffleProtocol ψA ψB m k).realization.applyState
      (ρ.tensorPowerBipartite m) = β := by
    have h := insertionShuffleProtocol_applyState_eq_reweightedState ρ ψA ψB ω w hw0 hw1
      hdecomp m k
    simpa [E, W, β, n, χ] using h
  have hVeq : reweightSecondMoment E W = forcedSecondMoment w n k := by
    simpa [E, W] using
      (reweightSecondMoment_reindexedBernoulli (χ := χ) (ω := ω) w hw0.le hw1.le n k)
  have hlower : (1 / 32 : ℝ) * (reweightSecondMoment E W)⁻¹ ≤
      iidOperationalError n budget ρ := by
    apply le_operationalError budget (ρ.tensorPowerBipartite n)
    intro P
    have hdist : (1 / 4 : ℝ) <
        traceNorm (((effectiveChannel budget P).applyState β).matrix -
          (ρ.tensorPowerBipartite n).matrix) := by
      by_contra hnot
      have hle : traceNorm (((effectiveChannel budget P).applyState β).matrix -
          (ρ.tensorPowerBipartite n).matrix) ≤ 1 / 4 := le_of_not_gt hnot
      let Q : MultiRoundLOCC (TensorPower a m) (TensorPower b m)
          (TensorPower a n) (TensorPower b n) :=
        insertionShuffleProtocol ψA ψB m k
      let Pcomp : MultiRoundLOCC
          (Prod (TensorPower a m) (BellHalf budget))
          (Prod (TensorPower b m) (BellHalf budget))
          (TensorPower a n) (TensorPower b n) :=
        MultiRoundLOCC.seq (Q.liftSpectator (BellHalf budget) (BellHalf budget)) P
      have hcomp := thresholdEffectiveChannel_seq_liftSpectator_eq (budget := budget)
        (Q := Q) (P := P) (σ := ρ.tensorPowerBipartite m)
      have hout_eq : (thresholdEffectiveChannel budget Pcomp).applyState
          (ρ.tensorPowerBipartite m) = (effectiveChannel budget P).applyState β := by
        have hQ : Q.realization.applyState (ρ.tensorPowerBipartite m) = β := hβ
        simpa [Pcomp, Q, hQ, Pcomp] using hcomp
      have hsmall : traceNorm (((thresholdEffectiveChannel budget Pcomp).applyState
            (ρ.tensorPowerBipartite m)).matrix -
          (ρ.tensorPowerBipartite n).matrix) ≤ (1 / 4 : ℝ) := by
        rw [hout_eq]
        exact hle
      have hgain := hGainCore m k budget hk1 Pcomp hsmall
      linarith
    have hrew := reweighting_inequality_protocolError
      (a := a) (b := b) (n := n) (budget := budget) (ρ := ρ) (P := P)
      (E := E) hE (W := W) hW hWsum
    have hsq_gt : (1 / 4 : ℝ) ^ 2 <
        (traceNorm (((effectiveChannel budget P).applyState β).matrix -
          (ρ.tensorPowerBipartite n).matrix)) ^ 2 :=
      pow_lt_pow_left₀ hdist (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)
    have hrew' : (1 / 16 : ℝ) <
        2 * reweightSecondMoment E W * protocolError budget P (ρ.tensorPowerBipartite n) := by
      have hrewβ : (traceNorm (((effectiveChannel budget P).applyState β).matrix -
          (ρ.tensorPowerBipartite n).matrix)) ^ 2 ≤
          2 * reweightSecondMoment E W * protocolError budget P (ρ.tensorPowerBipartite n) := by
        simpa [β] using hrew
      linarith
    have hVpos : 0 < reweightSecondMoment E W :=
      lt_of_lt_of_le zero_lt_one (one_le_reweightSecondMoment E W hW hWsum)
    have h2Vpos : 0 < 2 * reweightSecondMoment E W := by linarith
    have hdiv : (1 / 16 : ℝ) / (2 * reweightSecondMoment E W) ≤
        protocolError budget P (ρ.tensorPowerBipartite n) := by
      apply le_of_lt
      rw [div_lt_iff₀ h2Vpos]
      linarith [hrew']
    have h32 : (1 / 16 : ℝ) / (2 * reweightSecondMoment E W) =
        (1 / 32 : ℝ) * (reweightSecondMoment E W)⁻¹ := by
      field_simp [hVpos.ne']
      norm_num
    rw [h32] at hdiv
    exact hdiv
  have hVexp : reweightSecondMoment E W ≤
      Real.exp ((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ)) := by
    rw [hVeq]
    exact forcedSecondMoment_le_exp hw0 hw1 hkn hnpos
  have hVpos : 0 < reweightSecondMoment E W :=
    lt_of_lt_of_le zero_lt_one (one_le_reweightSecondMoment E W hW hWsum)
  have hexp_pos : 0 < Real.exp ((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ)) := Real.exp_pos _
  have hinv : Real.exp (-((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ))) ≤
      (reweightSecondMoment E W)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ hexp_pos hVpos).mpr hVexp
  have hfinal : (1 / 32 : ℝ) * Real.exp (-((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ))) ≤
      (1 / 32 : ℝ) * (reweightSecondMoment E W)⁻¹ :=
    mul_le_mul_of_nonneg_left hinv (by norm_num)
  exact hfinal.trans hlower

/-! ## Theorem `th:threshold`: Eq. `eq:lower` -/

/-- Converting a natural exponential to base two: `exp(-x) = 2^{-x / log 2}`. -/
private lemma exp_neg_eq_rpow_two (x : ℝ) :
    Real.exp (-x) = (2 : ℝ) ^ (-(x / Real.log 2)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  field_simp [hlog]

/-- `(1/32) · 2^{-y} = 2^{-(5 + y)}`. -/
private lemma one_div_32_mul_rpow_two (y : ℝ) :
    (1 / 32 : ℝ) * (2 : ℝ) ^ (-y) = (2 : ℝ) ^ (-(5 + y)) := by
  have hpow : (1 / 32 : ℝ) = (2 : ℝ) ^ (-(5 : ℝ)) := by
    rw [show (-(5 : ℝ)) = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  rw [hpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Theorem `th:threshold` (Converse), Eq. `eq:lower`: for an entangled state
`ρ` whose support contains a product vector,

`e_n(b;ρ) ≥ 2^{-C(1 + b²/n)}` for all sufficiently large `n` and all integer
`0 ≤ b ≤ δ n`, uniformly in `b`.

This theorem is conditional on the named hypotheses `CentreHypothesis ρ`
(Lemma `sm:lem:centre`) and `GainHypothesis ρ` (Lemma `sm:lem:gain`); the proof
below uses only `GainHypothesis` together with the already-formalized Lemmas
`sm:lem:reweight` and Eq. `sm:eq:forced`. -/
theorem threshold_lower_bound
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (_hCentre : CentreHypothesis ρ)
    (hGain : GainHypothesis ρ)
    (hprod : ThresholdSupportContainsProductVector ρ) :
    ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧ ∃ (n₀ : ℕ),
      ∀ (n budget : ℕ), n₀ ≤ n → (budget : ℝ) ≤ δ * (n : ℝ) →
        (2 : ℝ) ^ (-(C * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) ≤
          iidOperationalError n budget ρ := by
  obtain ⟨_hent, u, C₀, hu, hC₀, hGainCore⟩ := hGain
  obtain ⟨ψA, ψB, hsupp⟩ := hprod
  obtain ⟨w, ω, hw0, hw1, _hw_spec, hdecomp0⟩ :=
    exists_state_decomposition_of_support ρ (ψA.prod ψB) hsupp
  have hdecomp : ρ.matrix = w • (ψA.state.prod ψB.state).matrix + (1 - w) • ω.matrix := by
    rw [PureVector.prod_state] at hdecomp0
    exact hdecomp0
  obtain ⟨n₀, hn₀pos, hprops⟩ := threshold_k_bounds (u := u) (C₀ := C₀) hu hC₀
  have hw_inv_gt : 0 < w⁻¹ - 1 := by
    have hinv : 1 < w⁻¹ := (one_lt_inv₀ hw0).mpr hw1
    linarith
  let K : ℝ := 3 / u ^ 2 + 3 * (C₀ + 1) ^ 2 / u ^ 2 + 3
  have hKpos : 0 < K := by dsimp [K]; positivity
  let D : ℝ := (w⁻¹ - 1) * K
  have hDpos : 0 < D := mul_pos hw_inv_gt hKpos
  let C : ℝ := D / Real.log 2 + 5
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, u / 4, hCpos, by positivity, n₀, ?_⟩
  intro n budget hn hbudget
  obtain ⟨hk1, hkn, _h2k, hgain_ineq, hk_bound⟩ := hprops n budget hn hbudget
  let k : ℕ := thresholdK u C₀ n budget
  have hk1' : 1 ≤ k := hk1
  have hkn' : k ≤ n := hkn
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hmk : n - k + k = n := Nat.sub_add_cancel hkn
  have hcontra : (budget : ℝ) <
      (k : ℝ) * u - C₀ * Real.sqrt (((n - k) + k : ℕ) : ℝ) := by
    rw [hmk]
    have hgain_ineq' : (k : ℝ) * u - C₀ * Real.sqrt (n : ℝ) ≥
        (budget : ℝ) + Real.sqrt (n : ℝ) := by simpa [k] using hgain_ineq
    linarith
  have hcore := threshold_error_lower_of_gain ρ ψA ψB ω w hw0 hw1 hdecomp
    u C₀ hGainCore (n - k) k budget hk1' hcontra
  have hcore' : (1 / 32 : ℝ) * Real.exp (-((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ))) ≤
      iidOperationalError n budget ρ := by
    simpa [hmk] using hcore
  have hk_le_K : ((k : ℝ) ^ 2) / (n : ℝ) ≤ K * (1 + (budget : ℝ) ^ 2 / (n : ℝ)) := by
    simpa [k, K] using hk_bound
  have hX : (1 : ℝ) ≤ 1 + (budget : ℝ) ^ 2 / (n : ℝ) := by
    have hb2 : 0 ≤ (budget : ℝ) ^ 2 / (n : ℝ) := by positivity
    linarith
  have hkinv : (w⁻¹ - 1) * ((k : ℝ) ^ 2 / (n : ℝ)) ≤
      D * (1 + (budget : ℝ) ^ 2 / (n : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hk_le_K (le_of_lt hw_inv_gt)
    calc (w⁻¹ - 1) * ((k : ℝ) ^ 2 / (n : ℝ))
        ≤ (w⁻¹ - 1) * (K * (1 + (budget : ℝ) ^ 2 / (n : ℝ))) := h
      _ = D * (1 + (budget : ℝ) ^ 2 / (n : ℝ)) := by
        dsimp [D]
        ring
  have harg : -((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ)) ≥
      -(D * (1 + (budget : ℝ) ^ 2 / (n : ℝ))) := by
    have hrew : (w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ) =
        (w⁻¹ - 1) * ((k : ℝ) ^ 2 / (n : ℝ)) := by ring
    rw [hrew]
    linarith
  have hexp_ge : Real.exp (-((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ))) ≥
      (2 : ℝ) ^ (-((D / Real.log 2) * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) := by
    have h1 : Real.exp (-((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ))) ≥
        Real.exp (-(D * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) :=
      Real.exp_le_exp.mpr harg
    have hrpow : Real.exp (-(D * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) =
        (2 : ℝ) ^ (-((D / Real.log 2) * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) := by
      rw [exp_neg_eq_rpow_two]
      congr 1
      field_simp [hlog2pos.ne']
    rwa [hrpow] at h1
  have hmul_exp : (1 / 32 : ℝ) *
        (2 : ℝ) ^ (-((D / Real.log 2) * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) ≤
      (1 / 32 : ℝ) * Real.exp (-((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ))) :=
    mul_le_mul_of_nonneg_left hexp_ge (by norm_num)
  have hC_ineq : -(5 + (D / Real.log 2) * (1 + (budget : ℝ) ^ 2 / (n : ℝ))) ≥
      -(C * (1 + (budget : ℝ) ^ 2 / (n : ℝ))) := by
    dsimp [C]
    have : (5 : ℝ) ≤ 5 * (1 + (budget : ℝ) ^ 2 / (n : ℝ)) := by nlinarith [hX]
    linarith
  have hpow_le : (2 : ℝ) ^ (-(C * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) ≤
      (2 : ℝ) ^ (-(5 + (D / Real.log 2) * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hC_ineq
  calc (2 : ℝ) ^ (-(C * (1 + (budget : ℝ) ^ 2 / (n : ℝ))))
      ≤ (2 : ℝ) ^ (-(5 + (D / Real.log 2) * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) := hpow_le
    _ = (1 / 32 : ℝ) *
          (2 : ℝ) ^ (-((D / Real.log 2) * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) :=
        (one_div_32_mul_rpow_two _).symm
    _ ≤ (1 / 32 : ℝ) * Real.exp (-((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ))) := hmul_exp
    _ ≤ iidOperationalError n budget ρ := hcore'

/-! ## Bounded subsequences (lines 1130–1132) and necessity in Eq. `eq:threshold` -/

/-- For positive `M, δ`, eventually `M √n ≤ δ n`. -/
private lemma eventually_mul_sqrt_le_mul {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → M * Real.sqrt (n : ℝ) ≤ δ * (n : ℝ) := by
  let x : ℝ := (M / δ) ^ 2
  refine ⟨max 1 (Nat.ceil x + 1), by omega, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hx_lt : x < (n : ℝ) := by
    have hceil : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
    have hn_lower : (Nat.ceil x + 1 : ℕ) ≤ n := le_trans (le_max_right 1 _) hn
    have hnR' : ((Nat.ceil x + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lower
    push_cast at hnR'
    have hle : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    linarith
  have hsq : x ≤ (n : ℝ) := le_of_lt hx_lt
  have hratio : M / δ ≤ Real.sqrt (n : ℝ) := by
    have h1 : Real.sqrt x ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq
    have h2 : Real.sqrt x = M / δ := by
      dsimp [x]
      rw [Real.sqrt_sq (by positivity)]
    rwa [h2] at h1
  have hmul : M / δ * δ ≤ Real.sqrt (n : ℝ) * δ :=
    mul_le_mul_of_nonneg_right hratio hδ.le
  have hM_eq : M / δ * δ = M := by field_simp [hδ.ne']
  have h := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (n : ℝ))
  rw [hM_eq] at h
  have hsqrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt hnR.le
  calc M * Real.sqrt (n : ℝ)
      ≤ (Real.sqrt (n : ℝ) * δ) * Real.sqrt (n : ℝ) := h
    _ = δ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
    _ = δ * (n : ℝ) := by rw [hsqrt_sq]

/-- Bounded-subsequence statement of the proof of Theorem `th:threshold`
(lines 1130–1132): for every bound `M > 0` there are `ε > 0` and `N` such that
for all `n ≥ N`, any budget `b n` with `b n ≤ M √n` keeps the error at least
`ε`.  Thus a bounded subsequence of `b n / √n` stays strictly above zero.
Conditional on `CentreHypothesis` and `GainHypothesis` as in Theorem
`th:threshold`. -/
theorem threshold_bounded_subsequence_lower_bound
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hCentre : CentreHypothesis ρ)
    (hGain : GainHypothesis ρ)
    (hprod : ThresholdSupportContainsProductVector ρ) :
    ∀ M : ℝ, 0 < M → ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
      ∀ (budget : ℕ → ℕ) (n : ℕ), N ≤ n →
        (budget n : ℝ) ≤ M * Real.sqrt (n : ℝ) →
        ε ≤ iidOperationalError n (budget n) ρ := by
  intro M hM
  obtain ⟨C, δ, hCpos, hδpos, n₀, hlower⟩ :=
    threshold_lower_bound ρ hCentre hGain hprod
  obtain ⟨Nδ, hNδ1, hNδ⟩ := eventually_mul_sqrt_le_mul hM hδpos
  let ε : ℝ := (2 : ℝ) ^ (-(C * (1 + M ^ 2)))
  have hεpos : 0 < ε := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  refine ⟨ε, max n₀ Nδ, hεpos, ?_⟩
  intro budget n hn hbound
  have hn₀ : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hnNδ : Nδ ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := le_trans hNδ1 hnNδ
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hbδ : (budget n : ℝ) ≤ δ * (n : ℝ) := by
    have h1 := hNδ n hnNδ
    linarith
  have hlow := hlower n (budget n) hn₀ hbδ
  have hbn : (budget n : ℝ) ^ 2 / (n : ℝ) ≤ M ^ 2 := by
    have hbnonneg : (0 : ℝ) ≤ (budget n : ℝ) := by positivity
    have hs : (budget n : ℝ) ^ 2 ≤ (M * Real.sqrt (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hbnonneg hbound 2
    have hrhs : (M * Real.sqrt (n : ℝ)) ^ 2 = M ^ 2 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hnR.le]
    rw [hrhs] at hs
    rw [div_le_iff₀ hnR]
    nlinarith [hs]
  have hpow : ε ≤ (2 : ℝ) ^ (-(C * (1 + (budget n : ℝ) ^ 2 / (n : ℝ)))) := by
    dsimp [ε]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have hle : 1 + (budget n : ℝ) ^ 2 / (n : ℝ) ≤ 1 + M ^ 2 := by linarith
    nlinarith [hCpos]
  exact hpow.trans hlow

/-- Necessity in Eq. `eq:threshold`: if `e_n(b_n;ρ) → 0`, then
`b_n / √n → ∞`.  Conditional on `CentreHypothesis` and `GainHypothesis` as in
Theorem `th:threshold`. -/
theorem threshold_budget_div_sqrt_atTop_of_tendsto_zero
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hCentre : CentreHypothesis ρ)
    (hGain : GainHypothesis ρ)
    (hprod : ThresholdSupportContainsProductVector ρ)
    (budget : ℕ → ℕ)
    (he : Tendsto (fun n => iidOperationalError n (budget n) ρ) atTop (𝓝 0)) :
    Tendsto (fun n => (budget n : ℝ) / Real.sqrt (n : ℝ)) atTop atTop := by
  by_contra hb
  rw [tendsto_atTop] at hb
  push Not at hb
  obtain ⟨M₀, hM₀⟩ := hb
  let M : ℝ := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₀le : M₀ ≤ M := le_max_left _ _
  obtain ⟨ε, N, hεpos, hbound⟩ :=
    threshold_bounded_subsequence_lower_bound ρ hCentre hGain hprod M hMpos
  have hev : ∀ᶠ n : ℕ in atTop, N ≤ n ∧ 1 ≤ n ∧
      iidOperationalError n (budget n) ρ < ε := by
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1,
      he.eventually_lt_const hεpos] with n hN hn1 hlt
    exact ⟨hN, hn1, hlt⟩
  obtain ⟨n, hratio, hNn, hn1, hlt⟩ := (hM₀.and_eventually hev).exists
  have hnpos : 0 < n := by omega
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hnpos)
  have hbudget_le : (budget n : ℝ) ≤ M * Real.sqrt (n : ℝ) := by
    have h1 : (budget n : ℝ) < M₀ * Real.sqrt (n : ℝ) := by
      rwa [div_lt_iff₀ hsqrt_pos] at hratio
    have h2 : M₀ * Real.sqrt (n : ℝ) ≤ M * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right hM₀le (Real.sqrt_nonneg _)
    linarith
  have hge := hbound budget n hNn hbudget_le
  linarith

/-! ## Eq. `eq:match`: the two-sided square-root-scale bound -/

/-- `N ≤ 2^N` as real numbers. -/
private lemma natCast_le_two_pow (N : ℕ) : (N : ℝ) ≤ (2 : ℝ) ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      cases N with
      | zero => norm_num
      | succ m =>
          rw [pow_succ]
          have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := pow_pos (by norm_num) _
          push_cast at ih ⊢
          nlinarith [ih, hpow]

/-- Absorbing a constant into a base-two exponential: if
`⌈C⌉ ≤ (c/2) x` and `0 ≤ x`, then `C · 2^{-c x} ≤ 2^{-(c/2) x}`. -/
private lemma mul_rpow_two_neg_le {C c x : ℝ} (_hC : 0 < C) (_hc : 0 < c)
    (_hx : 0 ≤ x) (hN : (Nat.ceil C : ℝ) ≤ (c / 2) * x) :
    C * (2 : ℝ) ^ (-(c * x)) ≤ (2 : ℝ) ^ (-((c / 2) * x)) := by
  have hle_ceil : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
  have hceil_le_pow : (Nat.ceil C : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil C) :=
    natCast_le_two_pow (Nat.ceil C)
  have hceil_le_rpow : (Nat.ceil C : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil C : ℝ) := by
    refine hceil_le_pow.trans ?_
    rw [Real.rpow_natCast]
  have hC_le : C ≤ (2 : ℝ) ^ (Nat.ceil C : ℝ) := hle_ceil.trans hceil_le_rpow
  have h1 : C * (2 : ℝ) ^ (-(c * x)) ≤
      (2 : ℝ) ^ (Nat.ceil C : ℝ) * (2 : ℝ) ^ (-(c * x)) :=
    mul_le_mul_of_nonneg_right hC_le
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  have h2 : (2 : ℝ) ^ (Nat.ceil C : ℝ) * (2 : ℝ) ^ (-(c * x)) =
      (2 : ℝ) ^ ((Nat.ceil C : ℝ) + (-(c * x))) :=
    (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
  have h3 : (2 : ℝ) ^ ((Nat.ceil C : ℝ) + (-(c * x))) ≤
      (2 : ℝ) ^ (-((c / 2) * x)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith
  calc C * (2 : ℝ) ^ (-(c * x))
      ≤ (2 : ℝ) ^ (Nat.ceil C : ℝ) * (2 : ℝ) ^ (-(c * x)) := h1
    _ = (2 : ℝ) ^ ((Nat.ceil C : ℝ) + (-(c * x))) := h2
    _ ≤ (2 : ℝ) ^ (-((c / 2) * x)) := h3

/-- If `b_n / √n → ∞`, then `b_n² / n → ∞`. -/
private lemma tendsto_budget_sq_div_atTop {budget : ℕ → ℕ}
    (hb : Tendsto (fun n => (budget n : ℝ) / Real.sqrt (n : ℝ)) atTop atTop) :
    Tendsto (fun n => (budget n : ℝ) ^ 2 / (n : ℝ)) atTop atTop := by
  rw [tendsto_atTop] at hb ⊢
  intro K
  by_cases hK : K ≤ 0
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnonneg : 0 ≤ (budget n : ℝ) ^ 2 / (n : ℝ) := by positivity
    linarith
  · have hKpos : 0 < K := lt_of_not_ge hK
    have hsqrtK : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
    filter_upwards [hb (Real.sqrt K), eventually_ge_atTop 1] with n ht hn1
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsq := pow_le_pow_left₀ hsqrtK ht 2
    rw [Real.sq_sqrt hKpos.le] at hsq
    have hdiv : ((budget n : ℝ) / Real.sqrt (n : ℝ)) ^ 2 =
        (budget n : ℝ) ^ 2 / (n : ℝ) := by
      rw [div_pow, Real.sq_sqrt hnR.le]
    rwa [hdiv] at hsq

/-- `C · 2^{-c x_n} → 0` when `c > 0` and `x_n → ∞`. -/
private lemma tendsto_mul_rpow_two_neg_atTop_zero {C c : ℝ} (hc : 0 < c)
    (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) :
    Tendsto (fun n => C * (2 : ℝ) ^ (-(c * x n))) atTop (𝓝 0) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hclog : 0 < c * Real.log 2 := mul_pos hc hlog
  have hneg : -(c * Real.log 2) < 0 := by linarith
  have hatbot : Tendsto (fun n => x n * (-(c * Real.log 2))) atTop atBot :=
    hx.atTop_mul_const_of_neg' hneg
  have hexp : Tendsto (fun n => Real.exp (x n * (-(c * Real.log 2)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hatbot
  have hpow_eq : ∀ n, (2 : ℝ) ^ (-(c * x n)) =
      Real.exp (x n * (-(c * Real.log 2))) := by
    intro n
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hfun : (fun n => C * (2 : ℝ) ^ (-(c * x n))) =
      fun n => C * Real.exp (x n * (-(c * Real.log 2))) := by
    funext n
    rw [hpow_eq n]
  rw [hfun]
  simpa using hexp.const_mul C

/-- Eq. `eq:match`: the two-sided bound
`2^{-A b²/n} ≤ e_n(b;ρ) ≤ 2^{-a b²/n}` for `B √n ≤ b ≤ δ n`.

The lower bound comes from Theorem `th:threshold` (conditional on
`CentreHypothesis` and `GainHypothesis`); the upper bound is Eq.
`eq:budget-upper`, supplied as the explicit hypothesis `BudgetUpperHypothesis`.
The paper's constants `a, A` are named `aRate, ARate` here to avoid clashes
with the system types `a, b`. -/
theorem threshold_match
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hCentre : CentreHypothesis ρ)
    (hGain : GainHypothesis ρ)
    (hprod : ThresholdSupportContainsProductVector ρ)
    (hUpper : BudgetUpperHypothesis ρ) :
    ∃ (B aRate ARate δ : ℝ), 0 < B ∧ 0 < aRate ∧ 0 < ARate ∧ 0 < δ ∧
      ∃ (n₀ : ℕ),
        ∀ (n budget : ℕ), n₀ ≤ n →
          B * Real.sqrt (n : ℝ) ≤ (budget : ℝ) →
          (budget : ℝ) ≤ δ * (n : ℝ) →
          (2 : ℝ) ^ (-(ARate * (budget : ℝ) ^ 2 / (n : ℝ))) ≤
              iidOperationalError n budget ρ ∧
            iidOperationalError n budget ρ ≤
              (2 : ℝ) ^ (-(aRate * (budget : ℝ) ^ 2 / (n : ℝ))) := by
  obtain ⟨C, δ, hCpos, hδpos, n₁, hlower⟩ :=
    threshold_lower_bound ρ hCentre hGain hprod
  obtain ⟨C', c', hC'pos, hc'pos, hupper⟩ := hUpper
  let NC : ℝ := (Nat.ceil C' : ℝ)
  have hNCpos : 0 < NC := by
    have hle : C' ≤ NC := by dsimp [NC]; exact Nat.le_ceil C'
    linarith
  have hNC1 : (1 : ℝ) ≤ NC := by
    have hceilpos : 0 < Nat.ceil C' := Nat.ceil_pos.mpr hC'pos
    have : (1 : ℝ) ≤ (Nat.ceil C' : ℝ) := by exact_mod_cast hceilpos
    exact this
  let B : ℝ := Real.sqrt (2 * NC / c') + 1
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by
    dsimp [B]
    have := Real.sqrt_nonneg (2 * NC / c')
    linarith
  have hB_sq : NC ≤ (c' / 2) * B ^ 2 := by
    have harg_pos : 0 < 2 * NC / c' := by positivity
    have hsqrt_lt : Real.sqrt (2 * NC / c') < B := by dsimp [B]; linarith
    have hsq_lt : 2 * NC / c' < B ^ 2 := by
      have h1 : (Real.sqrt (2 * NC / c')) ^ 2 < B ^ 2 :=
        pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)
      rw [Real.sq_sqrt harg_pos.le] at h1
      exact h1
    have h2 : 2 * NC < B ^ 2 * c' := (div_lt_iff₀ hc'pos).mp hsq_lt
    nlinarith
  refine ⟨B, c' / 2, 2 * C, δ, hBpos, by positivity, by positivity, hδpos,
    max n₁ 1, ?_⟩
  intro n budget hn hB_budget hδ_budget
  have hn₁ : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hx_ge_B2 : B ^ 2 ≤ (budget : ℝ) ^ 2 / (n : ℝ) := by
    have h1 : B * Real.sqrt (n : ℝ) ≤ (budget : ℝ) := hB_budget
    have h2 : (B * Real.sqrt (n : ℝ)) ^ 2 ≤ (budget : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (le_of_lt hBpos) (Real.sqrt_nonneg _)) h1 2
    have h3 : (B * Real.sqrt (n : ℝ)) ^ 2 = B ^ 2 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hnR.le]
    rw [h3] at h2
    rw [le_div_iff₀ hnR]
    linarith
  have hx1 : (1 : ℝ) ≤ (budget : ℝ) ^ 2 / (n : ℝ) := by
    have hB1sq : (1 : ℝ) ≤ B ^ 2 := by nlinarith [hB1]
    linarith
  constructor
  · have hlow := hlower n budget hn₁ hδ_budget
    have h1x : 1 + (budget : ℝ) ^ 2 / (n : ℝ) ≤
        2 * ((budget : ℝ) ^ 2 / (n : ℝ)) := by linarith
    have hExp : -((2 * C) * (budget : ℝ) ^ 2 / (n : ℝ)) ≤
        -(C * (1 + (budget : ℝ) ^ 2 / (n : ℝ))) := by
      have hmul : C * (1 + (budget : ℝ) ^ 2 / (n : ℝ)) ≤
          C * (2 * ((budget : ℝ) ^ 2 / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left h1x hCpos.le
      have heq : (2 * C) * (budget : ℝ) ^ 2 / (n : ℝ) =
          2 * C * ((budget : ℝ) ^ 2 / (n : ℝ)) := by ring
      rw [heq]
      have hceq : C * (2 * ((budget : ℝ) ^ 2 / (n : ℝ))) =
          2 * C * ((budget : ℝ) ^ 2 / (n : ℝ)) := by ring
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hExp
    exact hpow.trans hlow
  · have hupp := hupper n budget hn1
    have hxu : NC ≤ (c' / 2) * ((budget : ℝ) ^ 2 / (n : ℝ)) := by
      have := hB_sq
      have hc := hc'pos
      nlinarith
    have hM := mul_rpow_two_neg_le (C := C') (c := c') hC'pos hc'pos
      (by positivity : (0 : ℝ) ≤ (budget : ℝ) ^ 2 / (n : ℝ)) hxu
    have hupp' : iidOperationalError n budget ρ ≤
        C' * (2 : ℝ) ^ (-(c' * ((budget : ℝ) ^ 2 / (n : ℝ)))) := by
      simpa [mul_div_assoc] using hupp
    have hExpEq : -(c' * ((budget : ℝ) ^ 2 / (n : ℝ))) =
        -(c' * (budget : ℝ) ^ 2 / (n : ℝ)) := by ring
    have hExpEq2 : -((c' / 2) * ((budget : ℝ) ^ 2 / (n : ℝ))) =
        -((c' / 2) * (budget : ℝ) ^ 2 / (n : ℝ)) := by ring
    calc iidOperationalError n budget ρ
        ≤ C' * (2 : ℝ) ^ (-(c' * ((budget : ℝ) ^ 2 / (n : ℝ)))) := hupp'
      _ ≤ (2 : ℝ) ^ (-((c' / 2) * ((budget : ℝ) ^ 2 / (n : ℝ)))) := hM
      _ = (2 : ℝ) ^ (-((c' / 2) * (budget : ℝ) ^ 2 / (n : ℝ))) := by rw [hExpEq2]

/-! ## Eq. `eq:threshold`: sufficiency and the equivalence -/

/-- Sufficiency in Eq. `eq:threshold`: if `b_n / √n → ∞`, then
`e_n(b_n;ρ) → 0`, using Eq. `eq:budget-upper` as the explicit hypothesis
`BudgetUpperHypothesis`. -/
theorem threshold_tendsto_zero_of_budget_div_sqrt_atTop
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hUpper : BudgetUpperHypothesis ρ)
    (budget : ℕ → ℕ)
    (hb : Tendsto (fun n => (budget n : ℝ) / Real.sqrt (n : ℝ)) atTop atTop) :
    Tendsto (fun n => iidOperationalError n (budget n) ρ) atTop (𝓝 0) := by
  obtain ⟨C', c', hC'pos, hc'pos, hbound⟩ := hUpper
  have hx : Tendsto (fun n => (budget n : ℝ) ^ 2 / (n : ℝ)) atTop atTop :=
    tendsto_budget_sq_div_atTop hb
  have hupper : Tendsto
      (fun n => C' * (2 : ℝ) ^ (-(c' * ((budget n : ℝ) ^ 2 / (n : ℝ)))))
      atTop (𝓝 0) :=
    tendsto_mul_rpow_two_neg_atTop_zero hc'pos _ hx
  have hbound_ev : ∀ᶠ n : ℕ in atTop, iidOperationalError n (budget n) ρ ≤
      C' * (2 : ℝ) ^ (-(c' * ((budget n : ℝ) ^ 2 / (n : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h := hbound n (budget n) hn
    simpa [mul_div_assoc] using h
  have hnonneg : ∀ n : ℕ, (0 : ℝ) ≤ iidOperationalError n (budget n) ρ :=
    fun n => operationalError_nonneg (budget n) (ρ.tensorPowerBipartite n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ : ℕ => (0 : ℝ))
    (h := fun n => C' * (2 : ℝ) ^ (-(c' * ((budget n : ℝ) ^ 2 / (n : ℝ)))))
    tendsto_const_nhds hupper (Eventually.of_forall hnonneg) hbound_ev

/-- Eq. `eq:threshold`: for arbitrary integer budgets `b_n ≥ 0`,
`e_n(b_n;ρ) → 0 ⟺ b_n/√n → ∞`.

Necessity uses Theorem `th:threshold` (conditional on `CentreHypothesis` and
`GainHypothesis`); sufficiency uses Eq. `eq:budget-upper`, supplied as the
explicit hypothesis `BudgetUpperHypothesis`. -/
theorem threshold_tendsto_error_zero_iff
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hCentre : CentreHypothesis ρ)
    (hGain : GainHypothesis ρ)
    (hprod : ThresholdSupportContainsProductVector ρ)
    (hUpper : BudgetUpperHypothesis ρ) (budget : ℕ → ℕ) :
    Tendsto (fun n => iidOperationalError n (budget n) ρ) atTop (𝓝 0) ↔
      Tendsto (fun n => (budget n : ℝ) / Real.sqrt (n : ℝ)) atTop atTop :=
  ⟨threshold_budget_div_sqrt_atTop_of_tendsto_zero ρ hCentre hGain hprod budget,
   threshold_tendsto_zero_of_budget_div_sqrt_atTop ρ hUpper budget⟩

/-! ## Eq. `eq:moderate`: the optimal budget order -/

/-- The minimum budget for error at most `ε`: the infimum over integer budgets
`b` with `e_n(b;ρ) ≤ ε`.  (By `iidOperationalError_antitone`, a nonempty
sublevel set is an upper interval in `ℕ`; the bounds used below are
`thresholdMinBudget_le_of_error_le` and `le_thresholdMinBudget_of_forall`.) -/
noncomputable def thresholdMinBudget {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (n : ℕ) (ε : ℝ) : ℝ :=
  sInf ((fun budget : ℕ => (budget : ℝ)) ''
    { budget : ℕ | iidOperationalError n budget ρ ≤ ε })

theorem thresholdMinBudget_le_of_error_le
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (n budget : ℕ) (ε : ℝ)
    (h : iidOperationalError n budget ρ ≤ ε) :
    thresholdMinBudget ρ n ε ≤ (budget : ℝ) := by
  unfold thresholdMinBudget
  refine csInf_le ?_ ⟨budget, h, rfl⟩
  refine ⟨0, ?_⟩
  rintro x ⟨b, _, rfl⟩
  exact Nat.cast_nonneg b

theorem le_thresholdMinBudget_of_forall
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (n : ℕ) (ε : ℝ)
    (hne : ∃ budget : ℕ, iidOperationalError n budget ρ ≤ ε)
    (c : ℝ) (h : ∀ budget : ℕ, iidOperationalError n budget ρ ≤ ε → c ≤ (budget : ℝ)) :
    c ≤ thresholdMinBudget ρ n ε := by
  unfold thresholdMinBudget
  apply le_csInf
  · rcases hne with ⟨budget, hb⟩
    exact ⟨(budget : ℝ), ⟨budget, hb, rfl⟩⟩
  · rintro x ⟨budget, hb, rfl⟩
    exact h budget hb

/-- From `2^{-C x} ≤ ε` and `ε > 0`, `log₂(1/ε) ≤ C x`. -/
private lemma logb_two_le_of_rpow_le {C x ε : ℝ} (hεpos : 0 < ε)
    (h : (2 : ℝ) ^ (-(C * x)) ≤ ε) :
    Real.logb 2 (1 / ε) ≤ C * x := by
  rw [Real.logb_le_iff_le_rpow (b := 2) (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < 1 / ε)]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (C * x) :=
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hmul := mul_le_mul_of_nonneg_right h hpow_pos.le
  have hprod : (2 : ℝ) ^ (-(C * x)) * (2 : ℝ) ^ (C * x) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp : -(C * x) + C * x = 0 := by ring
    rw [hexp, Real.rpow_zero]
  rw [hprod] at hmul
  rw [div_le_iff₀ hεpos]
  have hmul' : (1 : ℝ) ≤ (2 : ℝ) ^ (C * x) * ε := by
    simpa [mul_comm] using hmul
  exact hmul'

private lemma rpow_neg_logb_two_inv {ε : ℝ} (hε : 0 < ε) :
    (2 : ℝ) ^ (-(Real.logb 2 (1 / ε))) = ε := by
  have h := Real.rpow_logb (b := 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≠ 1) (x := 1 / ε) (by positivity : (0 : ℝ) < 1 / ε)
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), h]
  field_simp [hε.ne']

/-- If `ε n → 0+`, then `log₂(1/ε n) → ∞`: eventually it exceeds any fixed
constant `A`. -/
private lemma eventually_logb_two_one_div_eps_ge
    (ε : ℕ → ℝ) (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A ≤ Real.logb 2 (1 / ε n) := by
  let C : ℝ := max A 0 + 1
  have hδpos : (0 : ℝ) < (2 : ℝ) ^ (-C) :=
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hev := hε.eventually_lt_const hδpos
  filter_upwards [hev] with n hn
  have hεnpos := hεpos n
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ C :=
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have htwoC_pos : (0 : ℝ) < (2 : ℝ) ^ C := hpow_pos
  have hinv_gt : (2 : ℝ) ^ C < 1 / ε n := by
    have hprod : (2 : ℝ) ^ C * (2 : ℝ) ^ (-C) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hexp : C + -C = 0 := by ring
      rw [hexp, Real.rpow_zero]
    have hmul : (2 : ℝ) ^ C * ε n < (2 : ℝ) ^ C * (2 : ℝ) ^ (-C) :=
      mul_lt_mul_of_pos_left hn hpow_pos
    rw [hprod] at hmul
    rw [lt_div_iff₀ hεnpos]
    linarith
  have hlog : Real.logb 2 ((2 : ℝ) ^ C) < Real.logb 2 (1 / ε n) :=
    Real.logb_lt_logb (b := 2) (by norm_num : (1 : ℝ) < 2) hpow_pos hinv_gt
  rw [Real.logb_rpow (b := 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≠ 1)] at hlog
  have hCA : A ≤ C := by
    dsimp [C]
    linarith [le_max_left A 0]
  linarith

/-- Eq. `eq:moderate`: for `0 < ε_n → 0`, the minimum budget for error at
most `ε_n` is `Θ_ρ(min{n, √(n log₂(1/ε_n))})`:
`c₁ · min{n, √(n log₂(1/ε_n))} ≤ M(n, ε_n) ≤ c₂ · min{n, √(n log₂(1/ε_n))}`
with constants `c₁, c₂ > 0` depending only on `ρ` and the hypotheses (they
are quantified before the error sequence `ε`, so they are uniform in `ε`);
only `n₀` depends on `ε`.

Conditional on `CentreHypothesis` and `GainHypothesis` (Theorem `th:threshold`),
and on `BudgetUpperHypothesis` (Eq. `eq:budget-upper`) and
`LinearZeroErrorBudgetHypothesis` (the `h = n` zero-error case) for the upper
end of the range. -/
theorem threshold_minBudget_theta
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hCentre : CentreHypothesis ρ)
    (hGain : GainHypothesis ρ)
    (hprod : ThresholdSupportContainsProductVector ρ)
    (hUpper : BudgetUpperHypothesis ρ)
    (hZero : LinearZeroErrorBudgetHypothesis ρ) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (ε : ℕ → ℝ), (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) → ∃ (n₀ : ℕ),
        ∀ n : ℕ, n₀ ≤ n →
          c₁ * min (n : ℝ) (Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε n))) ≤
            thresholdMinBudget ρ n (ε n) ∧
          thresholdMinBudget ρ n (ε n) ≤
            c₂ * min (n : ℝ) (Real.sqrt ((n : ℝ) * Real.logb 2 (1 / ε n))) := by
  obtain ⟨C, δ, hCpos, hδpos, n₁, hlower⟩ :=
    threshold_lower_bound ρ hCentre hGain hprod
  obtain ⟨C', c', hC'pos, hc'pos, hupper⟩ := hUpper
  obtain ⟨K, hKzero⟩ := hZero
  let NC : ℝ := (Nat.ceil C' : ℝ)
  have hNC1 : (1 : ℝ) ≤ NC := by
    have hceilpos : 0 < Nat.ceil C' := Nat.ceil_pos.mpr hC'pos
    have : (1 : ℝ) ≤ (Nat.ceil C' : ℝ) := by exact_mod_cast hceilpos
    exact this
  have hNCpos : 0 < NC := lt_of_lt_of_le zero_lt_one hNC1
  let B : ℝ := Real.sqrt (2 * NC / c') + 1
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by
    dsimp [B]
    have := Real.sqrt_nonneg (2 * NC / c')
    linarith
  have hB_sq : NC ≤ (c' / 2) * B ^ 2 := by
    have harg_pos : 0 < 2 * NC / c' := by positivity
    have hsqrt_lt : Real.sqrt (2 * NC / c') < B := by dsimp [B]; linarith
    have hsq_lt : 2 * NC / c' < B ^ 2 := by
      have h1 : (Real.sqrt (2 * NC / c')) ^ 2 < B ^ 2 :=
        pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)
      rw [Real.sq_sqrt harg_pos.le] at h1
      exact h1
    have h2 : 2 * NC < B ^ 2 * c' := (div_lt_iff₀ hc'pos).mp hsq_lt
    nlinarith
  have hcoef_ge1 : (1 : ℝ) ≤ (c' / 2) * B ^ 2 := le_trans hNC1 hB_sq
  let c₁ : ℝ := min (Real.sqrt (1 / (2 * C))) δ
  have hc1pos : 0 < c₁ := lt_min (by positivity) hδpos
  let c₂ : ℝ := max (B + 1) (K : ℝ)
  have hc2pos : 0 < c₂ := lt_of_lt_of_le (by linarith : (0 : ℝ) < B + 1) (le_max_left _ _)
  refine ⟨c₁, c₂, hc1pos, hc2pos, ?_⟩
  intro ε hεpos hε
  have hL_event := eventually_logb_two_one_div_eps_ge ε hεpos hε (max 2 (2 * C))
  rw [eventually_atTop] at hL_event
  obtain ⟨N_L, hN_L⟩ := hL_event
  refine ⟨max (max n₁ 1) N_L, ?_⟩
  intro n hn
  have hn0 : max n₁ 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn₁ : n₁ ≤ n := le_trans (le_max_left _ _) hn0
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn0
  have hnL : N_L ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  let L : ℝ := Real.logb 2 (1 / ε n)
  have hL2 : (2 : ℝ) ≤ L := le_trans (le_max_left _ _) (hN_L n hnL)
  have hL2C : 2 * C ≤ L := le_trans (le_max_right _ _) (hN_L n hnL)
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL2
  have hT_nonneg : 0 ≤ min (n : ℝ) (Real.sqrt ((n : ℝ) * L)) := by
    apply le_min
    · positivity
    · positivity
  constructor
  · apply le_thresholdMinBudget_of_forall
    · refine ⟨K * n, ?_⟩
      rw [hKzero n hn1]
      exact le_of_lt (hεpos n)
    · intro budget hbudget
      by_cases hbδ : (budget : ℝ) ≤ δ * (n : ℝ)
      · have hl := hlower n budget hn₁ hbδ
        have hlog := logb_two_le_of_rpow_le (C := C) (hεpos n) (hl.trans hbudget)
        have hlog' : L ≤ C * (1 + (budget : ℝ) ^ 2 / (n : ℝ)) := by
          simpa [L] using hlog
        have hdivC : L / C ≤ 1 + (budget : ℝ) ^ 2 / (n : ℝ) := by
          rw [div_le_iff₀ hCpos]
          simpa [mul_comm] using hlog'
        have hhalf : 1 ≤ L / (2 * C) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)]
          linarith [hL2C]
        have hratio : L / (2 * C) ≤ (budget : ℝ) ^ 2 / (n : ℝ) := by
          have hdouble : 2 * (L / (2 * C)) = L / C := by
            field_simp [hCpos.ne']
          have : L / (2 * C) + 1 ≤ L / C := by linarith [hhalf, hdouble]
          linarith
        have hsq : (n : ℝ) * (L / (2 * C)) ≤ (budget : ℝ) ^ 2 := by
          simpa [mul_comm] using (le_div_iff₀ hnR).mp hratio
        have hsqrt_le : Real.sqrt ((n : ℝ) * (L / (2 * C))) ≤ (budget : ℝ) := by
          have h1 : Real.sqrt ((n : ℝ) * (L / (2 * C))) ≤
              Real.sqrt ((budget : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (Nat.cast_nonneg budget)] at h1
        have hfact : Real.sqrt ((n : ℝ) * (L / (2 * C))) =
            Real.sqrt (1 / (2 * C)) * Real.sqrt ((n : ℝ) * L) := by
          rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / (2 * C))]
          congr 1
          ring
        have h1 : Real.sqrt (1 / (2 * C)) * Real.sqrt ((n : ℝ) * L) ≤ (budget : ℝ) := by
          rw [← hfact]
          exact hsqrt_le
        have h2 : min (n : ℝ) (Real.sqrt ((n : ℝ) * L)) ≤ Real.sqrt ((n : ℝ) * L) :=
          min_le_right _ _
        have hc1_le : c₁ ≤ Real.sqrt (1 / (2 * C)) := min_le_left _ _
        have h3 : c₁ * min (n : ℝ) (Real.sqrt ((n : ℝ) * L)) ≤
            Real.sqrt (1 / (2 * C)) * Real.sqrt ((n : ℝ) * L) :=
          mul_le_mul hc1_le h2 hT_nonneg (Real.sqrt_nonneg _)
        linarith
      · have hgt : δ * (n : ℝ) < (budget : ℝ) := lt_of_not_ge hbδ
        have hT_le_n : min (n : ℝ) (Real.sqrt ((n : ℝ) * L)) ≤ (n : ℝ) := min_le_left _ _
        have hc1_le_δ : c₁ ≤ δ := min_le_right _ _
        have h3 : c₁ * min (n : ℝ) (Real.sqrt ((n : ℝ) * L)) ≤ δ * (n : ℝ) :=
          mul_le_mul hc1_le_δ hT_le_n hT_nonneg hδpos.le
        linarith
  · by_cases hcase : Real.sqrt ((n : ℝ) * L) ≤ (n : ℝ)
    · have hT_eq : min (n : ℝ) (Real.sqrt ((n : ℝ) * L)) = Real.sqrt ((n : ℝ) * L) :=
        min_eq_right hcase
      let budget : ℕ := Nat.ceil (B * Real.sqrt ((n : ℝ) * L))
      have hbudget_ge : B * Real.sqrt ((n : ℝ) * L) ≤ (budget : ℝ) := Nat.le_ceil _
      have hceil_lt : (budget : ℝ) < B * Real.sqrt ((n : ℝ) * L) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * L) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) * L := by nlinarith
        have h2 : Real.sqrt 1 ≤ Real.sqrt ((n : ℝ) * L) := Real.sqrt_le_sqrt h1
        simpa using h2
      have hbudget_le : (budget : ℝ) ≤ c₂ * Real.sqrt ((n : ℝ) * L) := by
        have hc2_ge : B + 1 ≤ c₂ := le_max_left _ _
        have h1 : (budget : ℝ) ≤ (B + 1) * Real.sqrt ((n : ℝ) * L) := by
          nlinarith [hceil_lt, hsqrt_ge1]
        exact h1.trans (mul_le_mul_of_nonneg_right hc2_ge (Real.sqrt_nonneg _))
      have hqual : iidOperationalError n budget ρ ≤ ε n := by
        have hupp := hupper n budget hn1
        have hsq : B ^ 2 * L ≤ (budget : ℝ) ^ 2 / (n : ℝ) := by
          have h1 : (B * Real.sqrt ((n : ℝ) * L)) ^ 2 ≤ (budget : ℝ) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hBpos.le (Real.sqrt_nonneg _)) hbudget_ge 2
          have h2 : (B * Real.sqrt ((n : ℝ) * L)) ^ 2 = B ^ 2 * ((n : ℝ) * L) := by
            rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) * L)]
          rw [h2] at h1
          rw [le_div_iff₀ hnR]
          simpa [mul_assoc, mul_comm, mul_left_comm] using h1
        have hxu : NC ≤ (c' / 2) * ((budget : ℝ) ^ 2 / (n : ℝ)) := by
          have hL1 : (1 : ℝ) ≤ L := by linarith [hL2]
          have hB2_le : B ^ 2 ≤ (budget : ℝ) ^ 2 / (n : ℝ) := by
            have h := mul_le_mul_of_nonneg_left hL1 (sq_nonneg B)
            linarith [hsq]
          have h := mul_le_mul_of_nonneg_left hB2_le (by positivity : (0 : ℝ) ≤ c' / 2)
          linarith [hB_sq, h]
        have hM := mul_rpow_two_neg_le (C := C') (c := c') hC'pos hc'pos
          (by positivity : (0 : ℝ) ≤ (budget : ℝ) ^ 2 / (n : ℝ)) hxu
        have hupp' : iidOperationalError n budget ρ ≤
            C' * (2 : ℝ) ^ (-(c' * ((budget : ℝ) ^ 2 / (n : ℝ)))) := by
          simpa [mul_div_assoc] using hupp
        have hstep : iidOperationalError n budget ρ ≤
            (2 : ℝ) ^ (-((c' / 2) * ((budget : ℝ) ^ 2 / (n : ℝ)))) :=
          hupp'.trans hM
        have harg : L ≤ (c' / 2) * ((budget : ℝ) ^ 2 / (n : ℝ)) := by
          have hL_le : L ≤ (c' / 2) * (B ^ 2 * L) := by
            have h := mul_le_mul_of_nonneg_right hcoef_ge1 hLpos.le
            simpa [mul_assoc] using h
          have h := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ c' / 2)
          have h' : (c' / 2) * (B ^ 2 * L) ≤ (c' / 2) * ((budget : ℝ) ^ 2 / (n : ℝ)) := by
            simpa [mul_assoc] using h
          linarith
        have hpow_le := Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2)
          (show -((c' / 2) * ((budget : ℝ) ^ 2 / (n : ℝ))) ≤ -L by linarith)
        have hε_eq : (2 : ℝ) ^ (-L) = ε n := rpow_neg_logb_two_inv (hεpos n)
        calc iidOperationalError n budget ρ
            ≤ (2 : ℝ) ^ (-((c' / 2) * ((budget : ℝ) ^ 2 / (n : ℝ)))) := hstep
          _ ≤ (2 : ℝ) ^ (-L) := hpow_le
          _ = ε n := hε_eq
      calc thresholdMinBudget ρ n (ε n)
          ≤ (budget : ℝ) := thresholdMinBudget_le_of_error_le ρ n budget (ε n) hqual
        _ ≤ c₂ * Real.sqrt ((n : ℝ) * L) := hbudget_le
        _ = c₂ * min (n : ℝ) (Real.sqrt ((n : ℝ) * L)) := by rw [hT_eq]
    · have hT_eq : min (n : ℝ) (Real.sqrt ((n : ℝ) * L)) = (n : ℝ) :=
        min_eq_left (le_of_lt (lt_of_not_ge hcase))
      have hqual : iidOperationalError n (K * n) ρ ≤ ε n := by
        rw [hKzero n hn1]
        exact le_of_lt (hεpos n)
      have hle := thresholdMinBudget_le_of_error_le ρ n (K * n) (ε n) hqual
      have hKle : (K : ℝ) ≤ c₂ := le_max_right (B + 1) (K : ℝ)
      have hbudget_le : ((K * n : ℕ) : ℝ) ≤ c₂ * (n : ℝ) := by
        push_cast
        exact mul_le_mul_of_nonneg_right hKle (Nat.cast_nonneg n)
      calc thresholdMinBudget ρ n (ε n)
          ≤ ((K * n : ℕ) : ℝ) := hle
        _ ≤ c₂ * (n : ℝ) := hbudget_le
        _ = c₂ * min (n : ℝ) (Real.sqrt ((n : ℝ) * L)) := by rw [hT_eq]

/-! ## The one-bit remark of line 179 -/

/-- The worst-case error over classical one-bit extensions of a fixed
protocol `P` on `n` copies: `sSup (oneBitExtensionErrorSet R_n α_n)`.  The
bit may depend on `P`. -/
noncomputable def thresholdOneBitProtocolError
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (n budget : ℕ)
    (P : MultiRoundLOCC (Prod (TensorPower a n) (BellHalf budget))
      (Prod (TensorPower b n) (BellHalf budget)) (TensorPower a n) (TensorPower b n)) : ℝ :=
  sSup (oneBitExtensionErrorSet (effectiveChannel budget P)
    (ρ.tensorPowerBipartite n))

/-- Per-protocol one-bit lower bound, analogous to
`threshold_error_lower_of_gain`: using `reweighting_inequality_oneBit` and
`exists_oneBitExtension_error_ge` from `Reweighting.lean`, the supremum over
classical one-bit extensions is bounded below by the same expression. -/
private lemma threshold_oneBit_lower_of_gain
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (ψA : PureVector a) (ψB : PureVector b)
    (ω : State (Prod a b)) (w : ℝ)
    (hw0 : 0 < w) (hw1 : w < 1)
    (hdecomp : ρ.matrix = w • (ψA.state.prod ψB.state).matrix + (1 - w) • ω.matrix)
    (u C₀ : ℝ) (hGainCore : GainHypothesisCore ρ u C₀)
    (m k budget : ℕ) (hk1 : 1 ≤ k)
    (hcontra : (budget : ℝ) < (k : ℝ) * u - C₀ * Real.sqrt ((m + k : ℕ) : ℝ))
    (P : MultiRoundLOCC
        (Prod (TensorPower a (m + k)) (BellHalf budget))
        (Prod (TensorPower b (m + k)) (BellHalf budget))
        (TensorPower a (m + k)) (TensorPower b (m + k))) :
    (1 / 32 : ℝ) * Real.exp (-((w⁻¹ - 1) * (k : ℝ) ^ 2 / ((m + k : ℕ) : ℝ))) ≤
      sSup (oneBitExtensionErrorSet (effectiveChannel budget P)
        (ρ.tensorPowerBipartite (m + k))) := by
  let n : ℕ := m + k
  have hkn : k ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  let χ : State (Prod a b) := ψA.state.prod ψB.state
  let E := reindexedBernoulliEnsemble χ ω w hw0.le hw1.le n
  have hE : E.averageState = ρ.tensorPowerBipartite n :=
    reindexedBernoulliEnsemble_averageState χ ω ρ w hw0.le hw1.le hdecomp n
  let W : (Fin n → Bool) → ℝ := forcedWeight w n k
  have hW : ∀ z, 0 ≤ W z := forcedWeight_nonneg hw0.le n k
  have hWsum : ∑ z : Fin n → Bool, (E.probs z : ℝ) * W z = 1 := by
    have h := reindexedBernoulliEnsemble_bitMixtureWeight_sum_one χ ω w hw0 hw1
      (n := n) (k := k) hkn
    simpa [E, W] using h
  let β : State (Prod (TensorPower a n) (TensorPower b n)) :=
    reweightedState E W hW hWsum
  have hβ : (insertionShuffleProtocol ψA ψB m k).realization.applyState
      (ρ.tensorPowerBipartite m) = β := by
    have h := insertionShuffleProtocol_applyState_eq_reweightedState ρ ψA ψB ω w hw0 hw1
      hdecomp m k
    simpa [E, W, β, n, χ] using h
  have hVeq : reweightSecondMoment E W = forcedSecondMoment w n k := by
    simpa [E, W] using
      (reweightSecondMoment_reindexedBernoulli (χ := χ) (ω := ω) w hw0.le hw1.le n k)
  have hdist : (1 / 4 : ℝ) <
      traceNorm (((effectiveChannel budget P).applyState β).matrix -
        (ρ.tensorPowerBipartite n).matrix) := by
    by_contra hnot
    have hle : traceNorm (((effectiveChannel budget P).applyState β).matrix -
        (ρ.tensorPowerBipartite n).matrix) ≤ 1 / 4 := le_of_not_gt hnot
    let Q : MultiRoundLOCC (TensorPower a m) (TensorPower b m)
        (TensorPower a n) (TensorPower b n) :=
      insertionShuffleProtocol ψA ψB m k
    let Pcomp : MultiRoundLOCC
        (Prod (TensorPower a m) (BellHalf budget))
        (Prod (TensorPower b m) (BellHalf budget))
        (TensorPower a n) (TensorPower b n) :=
      MultiRoundLOCC.seq (Q.liftSpectator (BellHalf budget) (BellHalf budget)) P
    have hcomp := thresholdEffectiveChannel_seq_liftSpectator_eq (budget := budget)
      (Q := Q) (P := P) (σ := ρ.tensorPowerBipartite m)
    have hout_eq : (thresholdEffectiveChannel budget Pcomp).applyState
        (ρ.tensorPowerBipartite m) = (effectiveChannel budget P).applyState β := by
      have hQ : Q.realization.applyState (ρ.tensorPowerBipartite m) = β := hβ
      simpa [Pcomp, Q, hQ] using hcomp
    have hsmall : traceNorm (((thresholdEffectiveChannel budget Pcomp).applyState
          (ρ.tensorPowerBipartite m)).matrix -
        (ρ.tensorPowerBipartite n).matrix) ≤ (1 / 4 : ℝ) := by
      rw [hout_eq]
      exact hle
    have hgain := hGainCore m k budget hk1 Pcomp hsmall
    linarith
  have hrew := reweighting_inequality_oneBit E W hW hWsum (effectiveChannel budget P)
  rw [hE] at hrew
  have hsq_gt : (1 / 4 : ℝ) ^ 2 <
      (traceNorm (((effectiveChannel budget P).applyState β).matrix -
        (ρ.tensorPowerBipartite n).matrix)) ^ 2 :=
    pow_lt_pow_left₀ hdist (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)
  have hrew' : (1 / 16 : ℝ) < 2 * reweightSecondMoment E W *
      sSup (oneBitExtensionErrorSet (effectiveChannel budget P)
        (ρ.tensorPowerBipartite n)) := by
    have hrewβ : (traceNorm (((effectiveChannel budget P).applyState β).matrix -
        (ρ.tensorPowerBipartite n).matrix)) ^ 2 ≤
        2 * reweightSecondMoment E W *
          sSup (oneBitExtensionErrorSet (effectiveChannel budget P)
            (ρ.tensorPowerBipartite n)) := by
      simpa [β] using hrew
    linarith
  have hVpos : 0 < reweightSecondMoment E W :=
    lt_of_lt_of_le zero_lt_one (one_le_reweightSecondMoment E W hW hWsum)
  have h2Vpos : 0 < 2 * reweightSecondMoment E W := by linarith
  have hdiv : (1 / 16 : ℝ) / (2 * reweightSecondMoment E W) ≤
      sSup (oneBitExtensionErrorSet (effectiveChannel budget P)
        (ρ.tensorPowerBipartite n)) := by
    apply le_of_lt
    rw [div_lt_iff₀ h2Vpos]
    linarith [hrew']
  have h32 : (1 / 16 : ℝ) / (2 * reweightSecondMoment E W) =
      (1 / 32 : ℝ) * (reweightSecondMoment E W)⁻¹ := by
    field_simp [hVpos.ne']
    norm_num
  rw [h32] at hdiv
  have hVexp : reweightSecondMoment E W ≤
      Real.exp ((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ)) := by
    rw [hVeq]
    exact forcedSecondMoment_le_exp hw0 hw1 hkn hnpos
  have hexp_pos : 0 < Real.exp ((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ)) := Real.exp_pos _
  have hinv : Real.exp (-((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ))) ≤
      (reweightSecondMoment E W)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ hexp_pos hVpos).mpr hVexp
  have hfinal : (1 / 32 : ℝ) * Real.exp (-((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ))) ≤
      (1 / 32 : ℝ) * (reweightSecondMoment E W)⁻¹ :=
    mul_le_mul_of_nonneg_left hinv (by norm_num)
  exact hfinal.trans hdiv

/-- Transporting a protocol across an equality of copy counts commutes with
forming its effective channel. -/
private lemma cast_effectiveChannel {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (budget : ℕ) {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (P : MultiRoundLOCC (Prod (TensorPower X n₁) (BellHalf budget))
        (Prod (TensorPower Y n₁) (BellHalf budget))
        (TensorPower X n₁) (TensorPower Y n₁)) :
    effectiveChannel budget (h ▸ P) = h ▸ (effectiveChannel budget P) := by
  cases h
  rfl

private lemma cast_channel_symm_cast {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (C : Channel (Prod (TensorPower X n₁) (TensorPower Y n₁))
        (Prod (TensorPower X n₁) (TensorPower Y n₁))) :
    h.symm ▸ (h ▸ C) = C := by
  cases h
  rfl

private lemma cast_tensorPowerBipartite {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (ρ : State (Prod X Y)) {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    h ▸ (ρ.tensorPowerBipartite n₁) = ρ.tensorPowerBipartite n₂ := by
  cases h
  rfl

private lemma cast_oneBitExtensionErrorSet {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (C : Channel (Prod (TensorPower X n₁) (TensorPower Y n₁))
        (Prod (TensorPower X n₁) (TensorPower Y n₁)))
    (σ : State (Prod (TensorPower X n₁) (TensorPower Y n₁))) :
    oneBitExtensionErrorSet (h ▸ C) (h ▸ σ) = oneBitExtensionErrorSet C σ := by
  cases h
  rfl

/-- One-bit remark of line 179, in the paper's per-protocol form: the lower
bound of Theorem `th:threshold` already holds when the worst-case reference
extension in `ε_n(R_n;ρ)` is restricted to classical one-bit extensions
(equivalently, when `R_n(β_k)` is tested against one-bit extensions).  The bit
may depend on the protocol `P` being tested, matching
`exists_oneBitExtension_error_ge` / `reweighting_inequality_oneBit`.
Conditional on `CentreHypothesis` and `GainHypothesis` as in Theorem
`th:threshold`. -/
theorem threshold_oneBit_protocol_lower_bound
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (_hCentre : CentreHypothesis ρ)
    (hGain : GainHypothesis ρ)
    (hprod : ThresholdSupportContainsProductVector ρ) :
    ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧ ∃ (n₀ : ℕ),
      ∀ (n budget : ℕ), n₀ ≤ n → (budget : ℝ) ≤ δ * (n : ℝ) →
        ∀ P : MultiRoundLOCC
            (Prod (TensorPower a n) (BellHalf budget))
            (Prod (TensorPower b n) (BellHalf budget))
            (TensorPower a n) (TensorPower b n),
          (2 : ℝ) ^ (-(C * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) ≤
            thresholdOneBitProtocolError ρ n budget P := by
  obtain ⟨_hent, u, C₀, hu, hC₀, hGainCore⟩ := hGain
  obtain ⟨ψA, ψB, hsupp⟩ := hprod
  obtain ⟨w, ω, hw0, hw1, _hw_spec, hdecomp0⟩ :=
    exists_state_decomposition_of_support ρ (ψA.prod ψB) hsupp
  have hdecomp : ρ.matrix = w • (ψA.state.prod ψB.state).matrix + (1 - w) • ω.matrix := by
    rw [PureVector.prod_state] at hdecomp0
    exact hdecomp0
  obtain ⟨n₀, hn₀pos, hprops⟩ := threshold_k_bounds (u := u) (C₀ := C₀) hu hC₀
  have hw_inv_gt : 0 < w⁻¹ - 1 := by
    have hinv : 1 < w⁻¹ := (one_lt_inv₀ hw0).mpr hw1
    linarith
  let K : ℝ := 3 / u ^ 2 + 3 * (C₀ + 1) ^ 2 / u ^ 2 + 3
  have hKpos : 0 < K := by dsimp [K]; positivity
  let D : ℝ := (w⁻¹ - 1) * K
  have hDpos : 0 < D := mul_pos hw_inv_gt hKpos
  let C : ℝ := D / Real.log 2 + 5
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, u / 4, hCpos, by positivity, n₀, ?_⟩
  intro n budget hn hbudget P
  obtain ⟨hk1, hkn, _h2k, hgain_ineq, hk_bound⟩ := hprops n budget hn hbudget
  let k : ℕ := thresholdK u C₀ n budget
  have hk1' : 1 ≤ k := hk1
  have hkn' : k ≤ n := hkn
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hmk : n - k + k = n := Nat.sub_add_cancel hkn
  have hcontra : (budget : ℝ) <
      (k : ℝ) * u - C₀ * Real.sqrt (((n - k) + k : ℕ) : ℝ) := by
    rw [hmk]
    have hgain_ineq' : (k : ℝ) * u - C₀ * Real.sqrt (n : ℝ) ≥
        (budget : ℝ) + Real.sqrt (n : ℝ) := by simpa [k] using hgain_ineq
    linarith
  let P' : MultiRoundLOCC
      (Prod (TensorPower a ((n - k) + k)) (BellHalf budget))
      (Prod (TensorPower b ((n - k) + k)) (BellHalf budget))
      (TensorPower a ((n - k) + k)) (TensorPower b ((n - k) + k)) :=
    hmk.symm ▸ P
  have hcore := threshold_oneBit_lower_of_gain ρ ψA ψB ω w hw0 hw1 hdecomp
    u C₀ hGainCore (n - k) k budget hk1' hcontra P'
  have hC' : hmk ▸ (effectiveChannel budget P') = effectiveChannel budget P := by
    dsimp [P']
    rw [cast_effectiveChannel (X := a) (Y := b) budget hmk.symm P]
    exact cast_channel_symm_cast (X := a) (Y := b) hmk.symm (effectiveChannel budget P)
  have hρ' : hmk ▸ (ρ.tensorPowerBipartite ((n - k) + k)) =
      ρ.tensorPowerBipartite n := cast_tensorPowerBipartite ρ hmk
  have hset : oneBitExtensionErrorSet (effectiveChannel budget P')
        (ρ.tensorPowerBipartite ((n - k) + k)) =
      oneBitExtensionErrorSet (effectiveChannel budget P) (ρ.tensorPowerBipartite n) := by
    rw [← cast_oneBitExtensionErrorSet (X := a) (Y := b) hmk
      (effectiveChannel budget P') (ρ.tensorPowerBipartite ((n - k) + k)), hC', hρ']
  have hcore' : (1 / 32 : ℝ) * Real.exp (-((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ))) ≤
      thresholdOneBitProtocolError ρ n budget P := by
    have h1 : (1 / 32 : ℝ) * Real.exp (-((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ))) ≤
        sSup (oneBitExtensionErrorSet (effectiveChannel budget P')
          (ρ.tensorPowerBipartite ((n - k) + k))) := by
      simpa [hmk] using hcore
    rw [hset] at h1
    simpa [thresholdOneBitProtocolError] using h1
  have hk_le_K : ((k : ℝ) ^ 2) / (n : ℝ) ≤ K * (1 + (budget : ℝ) ^ 2 / (n : ℝ)) := by
    simpa [k, K] using hk_bound
  have hX : (1 : ℝ) ≤ 1 + (budget : ℝ) ^ 2 / (n : ℝ) := by
    have hb2 : 0 ≤ (budget : ℝ) ^ 2 / (n : ℝ) := by positivity
    linarith
  have hkinv : (w⁻¹ - 1) * ((k : ℝ) ^ 2 / (n : ℝ)) ≤
      D * (1 + (budget : ℝ) ^ 2 / (n : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hk_le_K (le_of_lt hw_inv_gt)
    calc (w⁻¹ - 1) * ((k : ℝ) ^ 2 / (n : ℝ))
        ≤ (w⁻¹ - 1) * (K * (1 + (budget : ℝ) ^ 2 / (n : ℝ))) := h
      _ = D * (1 + (budget : ℝ) ^ 2 / (n : ℝ)) := by
        dsimp [D]
        ring
  have harg : -((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ)) ≥
      -(D * (1 + (budget : ℝ) ^ 2 / (n : ℝ))) := by
    have hrew : (w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ) =
        (w⁻¹ - 1) * ((k : ℝ) ^ 2 / (n : ℝ)) := by ring
    rw [hrew]
    linarith
  have hexp_ge : Real.exp (-((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ))) ≥
      (2 : ℝ) ^ (-((D / Real.log 2) * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) := by
    have h1 : Real.exp (-((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ))) ≥
        Real.exp (-(D * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) :=
      Real.exp_le_exp.mpr harg
    have hrpow : Real.exp (-(D * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) =
        (2 : ℝ) ^ (-((D / Real.log 2) * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) := by
      rw [exp_neg_eq_rpow_two]
      congr 1
      field_simp [hlog2pos.ne']
    rwa [hrpow] at h1
  have hmul_exp : (1 / 32 : ℝ) *
        (2 : ℝ) ^ (-((D / Real.log 2) * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) ≤
      (1 / 32 : ℝ) * Real.exp (-((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ))) :=
    mul_le_mul_of_nonneg_left hexp_ge (by norm_num)
  have hC_ineq : -(5 + (D / Real.log 2) * (1 + (budget : ℝ) ^ 2 / (n : ℝ))) ≥
      -(C * (1 + (budget : ℝ) ^ 2 / (n : ℝ))) := by
    dsimp [C]
    have : (5 : ℝ) ≤ 5 * (1 + (budget : ℝ) ^ 2 / (n : ℝ)) := by nlinarith [hX]
    linarith
  have hpow_le : (2 : ℝ) ^ (-(C * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) ≤
      (2 : ℝ) ^ (-(5 + (D / Real.log 2) * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hC_ineq
  calc (2 : ℝ) ^ (-(C * (1 + (budget : ℝ) ^ 2 / (n : ℝ))))
      ≤ (2 : ℝ) ^ (-(5 + (D / Real.log 2) * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) := hpow_le
    _ = (1 / 32 : ℝ) *
          (2 : ℝ) ^ (-((D / Real.log 2) * (1 + (budget : ℝ) ^ 2 / (n : ℝ)))) :=
        (one_div_32_mul_rpow_two _).symm
    _ ≤ (1 / 32 : ℝ) * Real.exp (-((w⁻¹ - 1) * (k : ℝ) ^ 2 / (n : ℝ))) := hmul_exp
    _ ≤ thresholdOneBitProtocolError ρ n budget P := hcore'

end

end Decoupling.Converse
