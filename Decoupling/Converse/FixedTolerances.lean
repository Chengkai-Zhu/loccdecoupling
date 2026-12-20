/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Log.Base
import QIT.Classical.Ensemble
import QIT.Entanglement.Separable
import QIT.States.Geometry.FuchsVdG
import QIT.States.Topology
import QIT.States.TraceNorm.Variational
import QIT.States.SubnormalizedTopology
import QIT.Information.Renyi.Renyi
import QIT.OneShot.Smooth
import QIT.Util.TensorPower

/-!
# Fixed tolerances for the separable testing divergence (Lemma `sm:lem:centre`)

This file formalizes Supplement S6, Lemma `sm:lem:centre` (lines 945–948 of
`decoupling.tex`, proof lines 949–987): for every fixed bipartite state `ρ`
there is a constant `C_ρ` with

`H_j(1/2) - H_j(1/4) ≤ C_ρ √j` for all `j ≥ 1`,

where `H_j(a)` is the separable hypothesis-testing exponent of Eq.
`sm:eq:testing` (lines 936–940).

## What is defined here

* `separableSet a b j` — `S_j = SEP(A^j : B^j)` (line 935), using QIT's
  universe-polymorphic `QIT.IsSeparable` finite-convex-mixture predicate.
* `feasibleEffects`, `payoff`, `separableMax`, `testingValue`, `testingExponent`
  — Eq. `sm:eq:testing`.
* `dualTestingValue` — the value `max_{τ ∈ S_j} min_T Tr(τT)` of the minimax
  identification (lines 957–960).
* `smoothingExponent` — `M_j(q)` (lines 950–954).
* `dimAB`, `etaOf`, `smoothingThreshold` — the constants of line 962.

## Inputs to this module

* `GLSmoothingEstimate d` — the Grinko–Lami smoothing estimate, Eq.
  `sm:eq:smoothing-gap` (lines 963–973).  Constructed in `IIDBlurring`.
* `MinimaxIdentification a b ρ` — the minimax identification of `H_j(a)` with
  the hypothesis-testing divergence to `S_j` (lines 957–960).  Proved in `Minimax`.

The generalized quantum Stein lemma is not used and not formalized here.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open QIT Matrix

namespace Decoupling.Converse

noncomputable section

/-- The operator-norm metric is used only for compactness of matrix effect sets. -/
noncomputable local instance instCMatrixCStarAlgebraForEffects (X : Type) [Fintype X]
    [DecidableEq X] : CStarAlgebra (CMatrix X) := {}

/-! ### Separable states and the set `S_j` -/

/-- The `Type 0` specialization of QIT's separability predicate used by this
module. Pinning the ensemble universe avoids universe metavariables in the
infimum definitions; the predicate and constructors are QIT's, not a mirror. -/
abbrev IsSeparable {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] : State (Prod a b) → Prop :=
  QIT.IsSeparable.{0, 0, 0}

/-- A tensor product of local states is separable. -/
theorem isSeparable_prod {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (rho : State a) (sigma : State b) : IsSeparable (rho.prod sigma) :=
  QIT.IsSeparable.product rho sigma

/-- Reorder `((A,B),(C,D))` as `((A,C),(B,D))`. -/
private def pairProdEquiv (a b c d : Type) :
    Prod (Prod a b) (Prod c d) ≃ Prod (Prod a c) (Prod b d) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem reindex_prod_prod {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (ρ : State a) (σ : State b) (ξ : State c) (τ : State d) :
    ((ρ.prod σ).prod (ξ.prod τ)).reindex (pairProdEquiv a b c d) =
      (ρ.prod ξ).prod (σ.prod τ) := by
  apply State.ext
  ext x y
  simp [State.reindex_matrix, State.prod, Matrix.kronecker, Matrix.kroneckerMap_apply,
    pairProdEquiv]
  ring

private theorem reindex_prodCongr_prod {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (ρ : State a) (σ : State b) (e : a ≃ c) (f : b ≃ d) :
    (ρ.prod σ).reindex (e.prodCongr f) = (ρ.reindex e).prod (σ.reindex f) := by
  apply State.ext
  ext x y
  rfl

private theorem isSeparable_reindex_prodCongr {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {ρ : State (Prod a b)} (hρ : IsSeparable ρ) (e : a ≃ c) (f : b ≃ d) :
    IsSeparable (ρ.reindex (e.prodCongr f)) := by
  induction hρ with
  | product ρA ρB =>
      rw [reindex_prodCongr_prod]
      exact IsSeparable.product _ _
  | averageState E hE ih =>
      let E' : Ensemble _ (Prod c d) :=
        { probs := E.probs
          weights_sum := E.weights_sum
          states := fun i => (E.states i).reindex (e.prodCongr f) }
      have havg : E'.averageState = E.averageState.reindex (e.prodCongr f) := by
        apply State.ext
        ext x y
        simp [E', Ensemble.averageState_matrix, State.reindex_matrix,
          Matrix.sum_apply, Matrix.smul_apply]
      rw [← havg]
      exact IsSeparable.averageState E' (fun i => ih i)

private theorem reindex_trans {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] (ρ : State a) (e : a ≃ b) (f : b ≃ c) :
    (ρ.reindex e).reindex f = ρ.reindex (e.trans f) := by
  apply State.ext
  ext x y
  rfl

/-- Tensor products of pairs of separable states are separable. -/
private theorem isSeparable_prod_pairs {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {ρ : State (Prod a b)} (hρ : IsSeparable ρ) {σ : State (Prod c d)}
    (hσ : IsSeparable σ) :
    IsSeparable ((ρ.prod σ).reindex (pairProdEquiv a b c d)) := by
  induction hρ generalizing σ with
  | product ρA ρB =>
      induction hσ with
      | product σC σD =>
          rw [reindex_prod_prod]
          exact IsSeparable.product _ _
      | averageState F hF ih =>
          let F' : Ensemble _ (Prod (Prod a c) (Prod b d)) :=
            { probs := F.probs
              weights_sum := F.weights_sum
              states := fun i => ((ρA.prod ρB).prod (F.states i)).reindex
                (pairProdEquiv a b c d) }
          have havg : F'.averageState =
              ((ρA.prod ρB).prod F.averageState).reindex (pairProdEquiv a b c d) := by
            apply State.ext
            ext x y
            simp [F', Ensemble.averageState_matrix, State.reindex_matrix, State.prod,
              Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
              pairProdEquiv, Finset.mul_sum]
          rw [← havg]
          exact IsSeparable.averageState F' (fun i => ih i)
  | averageState E hE ih =>
      let E' : Ensemble _ (Prod (Prod a c) (Prod b d)) :=
        { probs := E.probs
          weights_sum := E.weights_sum
          states := fun i => ((E.states i).prod σ).reindex (pairProdEquiv a b c d) }
      have havg : E'.averageState =
          (E.averageState.prod σ).reindex (pairProdEquiv a b c d) := by
        apply State.ext
        ext x y
        simp [E', Ensemble.averageState_matrix, State.reindex_matrix, State.prod,
          Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
          pairProdEquiv, Finset.sum_mul]
      rw [← havg]
      exact IsSeparable.averageState E' (fun i => ih i hσ)

/-- Move the first pair to the right so that it can be discarded by a marginal. -/
private def discardFirstEquiv (a b c d : Type) :
    Prod (Prod a c) (Prod b d) ≃ Prod (Prod c d) (Prod a b) where
  toFun x := ((x.1.2, x.2.2), (x.1.1, x.2.1))
  invFun x := ((x.2.1, x.1.1), (x.2.2, x.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem discardFirst_prod_marginals {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (ρ : State (Prod a c)) (σ : State (Prod b d)) :
    ((ρ.prod σ).reindex (discardFirstEquiv a b c d)).marginalA =
      ρ.marginalB.prod σ.marginalB := by
  apply State.ext
  ext x y
  simp [State.marginalA, State.marginalB, State.reindex_matrix, State.prod,
    partialTraceA, partialTraceB, Matrix.kronecker, Matrix.kroneckerMap_apply,
    discardFirstEquiv, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
/-- Discarding a product pair preserves separability. -/
private theorem isSeparable_discardFirst {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {ρ : State (Prod (Prod a c) (Prod b d))} (hρ : IsSeparable ρ) :
    IsSeparable (ρ.reindex (discardFirstEquiv a b c d)).marginalA := by
  induction hρ with
  | product ρAC ρBD =>
      rw [discardFirst_prod_marginals]
      exact IsSeparable.product _ _
  | averageState E hE ih =>
      let E' : Ensemble _ (Prod c d) :=
        { probs := E.probs
          weights_sum := E.weights_sum
          states := fun i => (E.states i).reindex (discardFirstEquiv a b c d) |>.marginalA }
      have havg : E'.averageState =
          (E.averageState.reindex (discardFirstEquiv a b c d)).marginalA := by
        apply State.ext
        ext x y
        simp [E', Ensemble.averageState_matrix, State.reindex_matrix, State.marginalA,
          partialTraceB, Matrix.sum_apply, Matrix.smul_apply]
        simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm]
      rw [← havg]
      exact IsSeparable.averageState E' (fun i => ih i)

/-- `S_j = SEP(A^j : B^j)` (line 935): the separable states across the two
laboratories on `j` pairs. -/
def separableSet (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (j : ℕ) :
    Set (State (Prod (TensorPower a j) (TensorPower b j))) :=
  {σ | IsSeparable σ}

/-- The maximally mixed state on a product system is the product of the two
maximally mixed states. -/
theorem maximallyMixed_prod (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] :
    State.maximallyMixed (Prod X Y) =
      (State.maximallyMixed X).prod (State.maximallyMixed Y) := by
  apply State.ext
  ext x y
  have hcard : ((Fintype.card (Prod X Y) : ℝ))⁻¹ =
      (Fintype.card X : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ := by
    rw [Fintype.card_prod, Nat.cast_mul, mul_inv]
  by_cases hxy : x = y
  · subst hxy
    simp only [State.maximallyMixed_matrix, State.prod, Matrix.kronecker,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      smul_eq_mul, mul_one]
    have hcardC : (((Fintype.card (Prod X Y) : ℝ)⁻¹ : ℝ) : ℂ) =
        (((Fintype.card X : ℝ)⁻¹ : ℝ) : ℂ) * (((Fintype.card Y : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [hcard, Complex.ofReal_mul]
    exact hcardC
  · have h1 : (1 : CMatrix (Prod X Y)) x y = 0 := Matrix.one_apply_ne hxy
    simp only [State.maximallyMixed_matrix, State.prod, Matrix.kronecker,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, h1, smul_eq_mul, mul_zero]
    by_cases hx : x.1 = y.1
    · have hy : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext hx h2)
      simp [Matrix.one_apply_ne hy]
    · simp [Matrix.one_apply_ne hx]

/-- The set `S_j` contains the maximally mixed state `I/d^j` (lines 955–957). -/
theorem maximallyMixed_mem_separableSet (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (j : ℕ) [Nonempty (TensorPower a j)] [Nonempty (TensorPower b j)] :
    State.maximallyMixed (Prod (TensorPower a j) (TensorPower b j)) ∈ separableSet a b j := by
  rw [separableSet, Set.mem_ofPred_eq, maximallyMixed_prod]
  exact isSeparable_prod _ _

/-- Tensor powers of nonempty systems are nonempty. -/
private instance instNonemptyTensorPower {a : Type} [Nonempty a] (j : ℕ) :
    Nonempty (TensorPower a j) :=
  tensorPower_nonempty_of_nonempty j

/-- The separable set is nonempty. -/
theorem separableSet_nonempty (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (j : ℕ) : (separableSet a b j).Nonempty :=
  ⟨_, maximallyMixed_mem_separableSet a b j⟩

/-- Concatenate tensor-power labels through the canonical `Fin` representation. -/
def tensorPowerAddEquiv (a : Type) [DecidableEq a] (j k : ℕ) :
    Prod (TensorPower a j) (TensorPower a k) ≃ TensorPower a (j + k) :=
  ((tensorPowerEquiv (a := a) j).prodCongr (tensorPowerEquiv (a := a) k)).trans
    ((Fin.appendEquiv j k).trans (tensorPowerEquiv (a := a) (j + k)).symm)

/-- The joint equivalence used to tensor `j` pairs with `k` pairs. -/
def tensorPairAddEquiv (a b : Type) [DecidableEq a] [DecidableEq b] (j k : ℕ) :
    Prod (Prod (TensorPower a j) (TensorPower b j))
      (Prod (TensorPower a k) (TensorPower b k)) ≃
    Prod (TensorPower a (j + k)) (TensorPower b (j + k)) :=
  (pairProdEquiv _ _ _ _).trans
    ((tensorPowerAddEquiv a j k).prodCongr (tensorPowerAddEquiv b j k))

/-- Separability is closed under tensoring families of pairs (lines 955–957). -/
theorem separableSet_tensor (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {j k : ℕ} {ρ : State (Prod (TensorPower a j) (TensorPower b j))}
    {σ : State (Prod (TensorPower a k) (TensorPower b k))}
    (hρ : ρ ∈ separableSet a b j) (hσ : σ ∈ separableSet a b k) :
    (ρ.prod σ).reindex (tensorPairAddEquiv a b j k) ∈ separableSet a b (j + k) := by
  have h := isSeparable_prod_pairs hρ hσ
  have h' := isSeparable_reindex_prodCongr h (tensorPowerAddEquiv a j k)
    (tensorPowerAddEquiv b j k)
  rw [reindex_trans] at h'
  exact h'

/-- Permute the tensor factors of a tensor-power label type. -/
def permuteTensorPower (a : Type) [DecidableEq a] {j : ℕ} (π : Fin j ≃ Fin j) :
    TensorPower a j ≃ TensorPower a j :=
  (tensorPowerEquiv (a := a) j).trans
    ((Equiv.piCongrLeft (fun _ : Fin j => a) π).trans (tensorPowerEquiv (a := a) j).symm)

/-- Separability is closed under permuting pairs, with the same permutation on
both laboratories (lines 955–957). -/
theorem separableSet_permute (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {j : ℕ} {ρ : State (Prod (TensorPower a j) (TensorPower b j))}
    (hρ : ρ ∈ separableSet a b j) (π : Fin j ≃ Fin j) :
    ρ.reindex ((permuteTensorPower a π).prodCongr (permuteTensorPower b π)) ∈
      separableSet a b j :=
  isSeparable_reindex_prodCongr hρ _ _

/-- Discard the first pair of a `j+1`-pair bipartite state. -/
def discardFirstPair (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (j : ℕ) (ρ : State (Prod (TensorPower a (j + 1)) (TensorPower b (j + 1)))) :
    State (Prod (TensorPower a j) (TensorPower b j)) :=
  (ρ.reindex (discardFirstEquiv a b (TensorPower a j) (TensorPower b j))).marginalA

/-- Separability is closed under discarding a pair (lines 955–957).  Together
with `separableSet_permute`, this discards any chosen pair. -/
theorem separableSet_discardFirst (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {j : ℕ} {ρ : State (Prod (TensorPower a (j + 1)) (TensorPower b (j + 1)))}
    (hρ : ρ ∈ separableSet a b (j + 1)) : discardFirstPair a b j ρ ∈ separableSet a b j :=
  isSeparable_discardFirst hρ

/-! ### Effects, the bilinear payoff, and Eq. `sm:eq:testing` -/

/-- The bilinear payoff `Tr(τ T)` of Eq. `sm:eq:testing`. -/
def payoff {X : Type} [Fintype X] [DecidableEq X] (τ : State X) (T : CMatrix X) : ℝ :=
  (τ.matrix * T).trace.re

/-- The effects `0 ≤ T ≤ I`; `T` may act jointly across the laboratories
(line 941). -/
def effectSet (X : Type) [Fintype X] [DecidableEq X] : Set (CMatrix X) :=
  {T | 0 ≤ T ∧ T ≤ 1}

/-- The feasible effects of Eq. `sm:eq:testing`: `0 ≤ T ≤ I` with
`Tr(α T) ≥ 1 - a`. -/
def feasibleEffects {X : Type} [Fintype X] [DecidableEq X] (α : State X) (ε : ℝ) :
    Set (CMatrix X) :=
  {T | 0 ≤ T ∧ T ≤ 1 ∧ 1 - ε ≤ (α.matrix * T).trace.re}

/-- The inner maximum `max_{τ ∈ S_j} Tr(τ T)` of Eq. `sm:eq:testing`. -/
def separableMax (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (j : ℕ)
    (T : CMatrix (Prod (TensorPower a j) (TensorPower b j))) : ℝ :=
  sSup ((fun τ => payoff τ T) '' separableSet a b j)

/-- The value `min_{0 ≤ T ≤ I, Tr(α_j T) ≥ 1-a} max_{τ ∈ S_j} Tr(τ T)` of
Eq. `sm:eq:testing`, with `α_j = ρ^{⊗j}`. -/
def testingValue (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (j : ℕ) (ε : ℝ) : ℝ :=
  sInf (separableMax a b j '' feasibleEffects (ρ.tensorPowerBipartite j) ε)

/-- `H_j(a) = -log min_{0 ≤ T ≤ I, Tr(α_j T) ≥ 1-a} max_{τ ∈ S_j} Tr(τ T)`,
Eq. `sm:eq:testing` (lines 936–940); logarithms are base two. -/
def testingExponent (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (j : ℕ) (ε : ℝ) : ℝ :=
  -Real.logb 2 (testingValue a b ρ j ε)

/-- The value `max_{τ ∈ S_j} min_T Tr(τ T)` over the same two sets, i.e. the
quantity `-log` of which is the hypothesis-testing divergence to `S_j`
(lines 957–960).  The minimax identification says that this equals
`testingValue`. -/
def dualTestingValue (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (j : ℕ) (ε : ℝ) : ℝ :=
  sSup ((fun τ => sInf ((fun T => payoff τ T) ''
    feasibleEffects (ρ.tensorPowerBipartite j) ε)) '' separableSet a b j)

/-- `M_j(q) = min{λ : ξ ≤ 2^λ τ, τ ∈ S_j, P(ξ,α_j) ≤ q, Tr ξ = 1, ξ ≥ 0}`
(lines 950–954).  The conditions `Tr ξ = 1` and `ξ ≥ 0` are carried by `ξ`
being a `State`. -/
def smoothingExponent (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (j : ℕ) (q : ℝ) : ℝ :=
  sInf {l : ℝ | ∃ (ξ τ : State (Prod (TensorPower a j) (TensorPower b j))),
    IsSeparable τ ∧ ξ.matrix ≤ (2 ^ l : ℝ) • τ.matrix ∧
      ξ.purifiedDistance (ρ.tensorPowerBipartite j) ≤ q}

/-! ### Convexity, closedness and compactness of the separable set -/

/-- The matrices of product states across `A^j : B^j`. -/
def productMatrixSet (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (j : ℕ) : Set (CMatrix (Prod (TensorPower a j) (TensorPower b j))) :=
  {M | ∃ (ρ : State (TensorPower a j)) (σ : State (TensorPower b j)), M = (ρ.prod σ).matrix}

/-- The matrices of the separable states of `A^j : B^j`.  This is the form in
which convexity and compactness of `S_j` are stated, since `State` is not a
vector space. -/
def separableMatrixSet (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (j : ℕ) : Set (CMatrix (Prod (TensorPower a j) (TensorPower b j))) :=
  (fun τ : State (Prod (TensorPower a j) (TensorPower b j)) => τ.matrix) '' separableSet a b j

theorem productMatrixSet_eq_image (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (j : ℕ) :
    productMatrixSet a b j =
      (fun p : State (TensorPower a j) × State (TensorPower b j) => (p.1.prod p.2).matrix) ''
        Set.univ := by
  ext M
  simp only [productMatrixSet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨ρ, σ, rfl⟩
    exact ⟨(ρ, σ), rfl⟩
  · rintro ⟨⟨ρ, σ⟩, rfl⟩
    exact ⟨ρ, σ, rfl⟩

private theorem continuous_prod_matrix {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] :
    Continuous (fun p : State X × State Y => (p.1.prod p.2).matrix) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h1 : Continuous (fun p : State X × State Y => p.1.matrix i.1 j.1) :=
    ((continuous_apply j.1).comp ((continuous_apply i.1).comp State.continuous_matrix)).comp
      continuous_fst
  have h2 : Continuous (fun p : State X × State Y => p.2.matrix i.2 j.2) :=
    ((continuous_apply j.2).comp ((continuous_apply i.2).comp State.continuous_matrix)).comp
      continuous_snd
  exact h1.mul h2

/-- The product states form a compact set of matrices. -/
theorem isCompact_productMatrixSet (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (j : ℕ) : IsCompact (productMatrixSet a b j) := by
  rw [productMatrixSet_eq_image]
  have hprod : IsCompact ((Set.univ : Set (State (TensorPower a j))) ×ˢ
      (Set.univ : Set (State (TensorPower b j)))) :=
    (State.isCompact_univ (a := TensorPower a j)).prod
      (State.isCompact_univ (a := TensorPower b j))
  have hcont : Continuous
      (fun p : State (TensorPower a j) × State (TensorPower b j) => (p.1.prod p.2).matrix) :=
    continuous_prod_matrix
  have himg := hprod.image hcont
  rwa [Set.univ_prod_univ] at himg

/-- The separable matrices form a convex set (lines 955–957). -/
theorem convex_separableMatrixSet (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (j : ℕ) : Convex ℝ (separableMatrixSet a b j) := by
  rintro M₁ ⟨σ₁, hσ₁, rfl⟩ M₂ ⟨σ₂, hσ₂, rfl⟩ x y hx hy hxy
  let E : Ensemble Bool (Prod (TensorPower a j) (TensorPower b j)) :=
    { probs := fun i => if i then Real.toNNReal x else Real.toNNReal y
      weights_sum := by
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
          ← Real.toNNReal_add hx hy, hxy, Real.toNNReal_one]
      states := fun i => if i then σ₁ else σ₂ }
  have hmat : E.averageState.matrix = x • σ₁.matrix + y • σ₂.matrix := by
    rw [Ensemble.averageState_matrix, Fintype.sum_bool]
    dsimp only [E]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal x hx, Real.coe_toNNReal y hy]
  refine ⟨E.averageState, IsSeparable.averageState E (fun i => by
    cases i
    · show IsSeparable σ₂
      exact hσ₂
    · show IsSeparable σ₁
      exact hσ₁), ?_⟩
  exact hmat

theorem separableMatrixSet_subset_convexHull (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (j : ℕ) :
    separableMatrixSet a b j ⊆ convexHull ℝ (productMatrixSet a b j) := by
  rintro M ⟨τ, hτ, rfl⟩
  induction hτ with
  | product ρ σ =>
    exact subset_convexHull ℝ (productMatrixSet a b j) ⟨ρ, σ, rfl⟩
  | averageState E hE ih =>
    change E.averageState.matrix ∈ convexHull ℝ (productMatrixSet a b j)
    rw [Ensemble.averageState_matrix]
    refine Convex.sum_mem (convex_convexHull ℝ (productMatrixSet a b j))
      (fun i _ => NNReal.coe_nonneg (E.probs i)) ?_ (fun i _ => ih i)
    have hw : (∑ i, (E.probs i : ℝ)) = 1 := by
      have h := congrArg NNReal.toReal E.weights_sum
      simpa only [NNReal.coe_sum, NNReal.coe_one] using h
    exact hw

theorem convexHull_subset_separableMatrixSet (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (j : ℕ) :
    convexHull ℝ (productMatrixSet a b j) ⊆ separableMatrixSet a b j := by
  refine convexHull_min ?_ (convex_separableMatrixSet a b j)
  rintro M ⟨ρ, σ, rfl⟩
  exact ⟨ρ.prod σ, isSeparable_prod ρ σ, rfl⟩

/-- The separable matrices are exactly the convex hull of the product
matrices. -/
theorem separableMatrixSet_eq_convexHull (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (j : ℕ) :
    separableMatrixSet a b j = convexHull ℝ (productMatrixSet a b j) :=
  Set.Subset.antisymm (separableMatrixSet_subset_convexHull a b j)
    (convexHull_subset_separableMatrixSet a b j)

/-- Convex combinations of `m` product states across `A^j : B^j`. -/
def mixtureSet (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (j m : ℕ) : Set (CMatrix (Prod (TensorPower a j) (TensorPower b j))) :=
  {M | ∃ (w : Fin m → ℝ)
    (z : Fin m → CMatrix (Prod (TensorPower a j) (TensorPower b j))),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, z i ∈ productMatrixSet a b j) ∧
      M = ∑ i, w i • z i}

/-- The standard simplex of `Fin m → ℝ`. -/
private def simplexSet (m : ℕ) : Set (Fin m → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private theorem isCompact_simplexSet (m : ℕ) : IsCompact (simplexSet m) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hclosed1 : IsClosed {w : Fin m → ℝ | ∀ i, 0 ≤ w i} := by
      have hset : {w : Fin m → ℝ | ∀ i, 0 ≤ w i} = ⋂ i, {w : Fin m → ℝ | 0 ≤ w i} := by
        ext w
        simp
      rw [hset]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hclosed2 : IsClosed {w : Fin m → ℝ | ∑ i, w i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact hclosed1.inter hclosed2
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun w hw => ?_⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hw.1 i)]
    have hle : w i ≤ ∑ j, w j :=
      Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    linarith [hw.2]

/-- Every fixed-length mixture set is compact. -/
theorem isCompact_mixtureSet (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (j m : ℕ) : IsCompact (mixtureSet a b j m) := by
  let X := Prod (TensorPower a j) (TensorPower b j)
  let D : Set ((Fin m → ℝ) × (Fin m → CMatrix X)) :=
    simplexSet m ×ˢ Set.univ.pi (fun _ : Fin m => productMatrixSet a b j)
  have hD : IsCompact D := (isCompact_simplexSet m).prod
    (isCompact_univ_pi fun _ => isCompact_productMatrixSet a b j)
  have hcont : Continuous (fun p : (Fin m → ℝ) × (Fin m → CMatrix X) => ∑ i, p.1 i • p.2 i) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_fst).smul
      ((continuous_apply i).comp continuous_snd)
  have heq : mixtureSet a b j m =
      (fun p : (Fin m → ℝ) × (Fin m → CMatrix X) => ∑ i, p.1 i • p.2 i) '' D := by
    ext M
    simp only [mixtureSet, Set.mem_ofPred_eq, Set.mem_image, D, Set.mem_prod, simplexSet,
      Set.mem_univ_pi]
    constructor
    · rintro ⟨w, z, hw, hsum, hz, rfl⟩
      exact ⟨(w, z), ⟨⟨hw, hsum⟩, fun i => hz i⟩, rfl⟩
    · rintro ⟨⟨w, z⟩, ⟨⟨hw, hsum⟩, hz⟩, rfl⟩
      exact ⟨w, z, hw, hsum, fun i => hz i, rfl⟩
  rw [heq]
  exact hD.image hcont

/-- Carathéodory: every point of the convex hull of the product states is a
convex combination of at most `finrank + 1` product states. -/
theorem convexHull_productMatrixSet_subset_iUnion_mixtureSet (a b : Type) [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] (j : ℕ) :
    convexHull ℝ (productMatrixSet a b j) ⊆
      ⋃ m ∈ Finset.range
        (Module.finrank ℝ (CMatrix (Prod (TensorPower a j) (TensorPower b j))) + 2),
        mixtureSet a b j m := by
  intro M hM
  obtain ⟨ι, _, z, w, hz, haff, hw, hsum, hMeq⟩ := eq_pos_convex_span_of_mem_convexHull hM
  let m := Fintype.card ι
  have hcard : m ≤ Module.finrank ℝ (CMatrix (Prod (TensorPower a j) (TensorPower b j))) + 1 := by
    calc m ≤ Module.finrank ℝ ↥(vectorSpan ℝ (Set.range z)) + 1 :=
          AffineIndependent.card_le_finrank_succ haff
      _ ≤ Module.finrank ℝ (CMatrix (Prod (TensorPower a j) (TensorPower b j))) + 1 :=
          Nat.add_le_add_right (Submodule.finrank_le _) 1
  refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
  let e : ι ≃ Fin m := Fintype.equivFin ι
  refine ⟨w ∘ e.symm, z ∘ e.symm, fun i => (hw (e.symm i)).le, ?_,
    fun i => hz ⟨e.symm i, rfl⟩, ?_⟩
  · rw [← hsum]
    exact Fintype.sum_equiv e.symm (fun i : Fin m => w (e.symm i)) w (fun _ => rfl)
  · rw [← hMeq]
    exact (Fintype.sum_equiv e.symm (fun i : Fin m => w (e.symm i) • z (e.symm i))
      (fun i : ι => w i • z i) (fun _ => rfl)).symm

/-- The convex hull of the product states is compact: it is a finite union of
the compact mixture sets, by Carathéodory. -/
theorem isCompact_convexHull_productMatrixSet (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (j : ℕ) :
    IsCompact (convexHull ℝ (productMatrixSet a b j)) := by
  let k := Module.finrank ℝ (CMatrix (Prod (TensorPower a j) (TensorPower b j))) + 2
  have hsub := convexHull_productMatrixSet_subset_iUnion_mixtureSet a b j
  have hsup : (⋃ m ∈ Finset.range k, mixtureSet a b j m) ⊆
      convexHull ℝ (productMatrixSet a b j) := by
    intro M hM
    simp only [Set.mem_iUnion, Finset.mem_range] at hM
    rcases hM with ⟨m, _, hM'⟩
    rw [mixtureSet, Set.mem_ofPred_eq] at hM'
    rcases hM' with ⟨w, z, hw, hsum, hz, rfl⟩
    exact Convex.sum_mem (convex_convexHull ℝ (productMatrixSet a b j)) (fun i _ => hw i) hsum
      (fun i _ => subset_convexHull ℝ (productMatrixSet a b j) (hz i))
  have heq : convexHull ℝ (productMatrixSet a b j) = ⋃ m ∈ Finset.range k, mixtureSet a b j m :=
    Set.Subset.antisymm hsub hsup
  rw [heq]
  exact Set.Finite.isCompact_biUnion (Finset.finite_toSet _)
    (fun m _ => isCompact_mixtureSet a b j m)

/-- The separable matrices form a compact set. -/
theorem isCompact_separableMatrixSet (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (j : ℕ) : IsCompact (separableMatrixSet a b j) := by
  rw [separableMatrixSet_eq_convexHull]
  exact isCompact_convexHull_productMatrixSet a b j

/-- The separable matrices form a closed set. -/
theorem isClosed_separableMatrixSet (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (j : ℕ) : IsClosed (separableMatrixSet a b j) :=
  (isCompact_separableMatrixSet a b j).isClosed

/-- `S_j` is compact in the state topology (work item 2). -/
theorem isCompact_separableSet (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (j : ℕ) : IsCompact (separableSet a b j) := by
  rw [State.isEmbedding_matrix.isCompact_iff]
  exact isCompact_separableMatrixSet a b j

/-- `S_j` is closed in the state topology (work item 2). -/
theorem isClosed_separableSet (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (j : ℕ) : IsClosed (separableSet a b j) := by
  have : T2Space (State (Prod (TensorPower a j) (TensorPower b j))) :=
    State.isEmbedding_matrix.t2Space
  exact (isCompact_separableSet a b j).isClosed

/-! ### Attainment of the inner maximum -/

theorem continuous_payoff_left {X : Type} [Fintype X] [DecidableEq X] (T : CMatrix X) :
    Continuous (fun τ : State X => payoff τ T) := by
  unfold payoff
  exact Complex.continuous_re.comp
    (Continuous.matrix_trace (State.continuous_matrix.matrix_mul continuous_const))

/-- Joint continuity of the bilinear payoff. -/
theorem continuous_payoff_uncurried {X : Type} [Fintype X] [DecidableEq X] :
    Continuous (fun p : CMatrix X × State X => payoff p.2 p.1) := by
  unfold payoff
  exact Complex.continuous_re.comp (Continuous.matrix_trace
    ((State.continuous_matrix.comp continuous_snd).matrix_mul continuous_fst))

/-- The set of feasible effects is compact. -/
theorem isCompact_feasibleEffects {X : Type} [Fintype X] [DecidableEq X] (α : State X) (ε : ℝ) :
    IsCompact (feasibleEffects α ε) := by
  refine Metric.isCompact_of_isClosed_isBounded (s := feasibleEffects α ε) ?_ ?_
  · have h0 : IsClosed {T : CMatrix X | 0 ≤ T} := by
      rw [show {T : CMatrix X | 0 ≤ T} = {T | T.PosSemidef} by
        ext T
        exact Matrix.nonneg_iff_posSemidef]
      exact (psdCone X).isClosed
    have h1 : IsClosed {T : CMatrix X | T ≤ 1} := by
      have hc : Continuous (fun T : CMatrix X => 1 - T) := continuous_const.sub continuous_id
      have hclosed : IsClosed {T : CMatrix X | (1 - T).PosSemidef} :=
        (psdCone X).isClosed.preimage hc
      rw [show {T : CMatrix X | T ≤ 1} = {T | (1 - T).PosSemidef} by
        ext T
        exact Matrix.le_iff]
      exact hclosed
    have hα : IsClosed {T : CMatrix X | 1 - ε ≤ (α.matrix * T).trace.re} :=
      isClosed_le continuous_const (Complex.continuous_re.comp
        (Continuous.matrix_trace (continuous_const.matrix_mul continuous_id)))
    unfold feasibleEffects
    exact h0.inter (h1.inter hα)
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨‖(1 : CMatrix X)‖, fun T hT => ?_⟩
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hT.2.1 hT.1

/-- `T ↦ max_{τ ∈ S_j} Tr(τ T)` is continuous. -/
theorem continuous_separableMax (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (j : ℕ) : Continuous (separableMax a b j) := by
  exact (isCompact_separableSet a b j).continuous_sSup continuous_payoff_uncurried

/-- The maximum `max_{τ ∈ S_j} Tr(τ T)` is attained (work item 4). -/
theorem exists_separableMax_eq (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Nonempty a] [Nonempty b] (j : ℕ)
    {T : CMatrix (Prod (TensorPower a j) (TensorPower b j))} :
    ∃ τ ∈ separableSet a b j, separableMax a b j T = payoff τ T := by
  obtain ⟨τ, hτ, hmax⟩ := (isCompact_separableSet a b j).exists_isMaxOn
    (separableSet_nonempty a b j) (continuous_payoff_left T).continuousOn
  have hbdd : BddAbove ((fun σ => payoff σ T) '' separableSet a b j) := ⟨payoff τ T, by
    intro x hx
    rcases hx with ⟨τ', hτ', rfl⟩
    exact hmax hτ'⟩
  refine ⟨τ, hτ, le_antisymm ?_ (le_csSup hbdd ⟨τ, hτ, rfl⟩)⟩
  refine csSup_le ⟨payoff τ T, ⟨τ, hτ, rfl⟩⟩ ?_
  intro x hx
  rcases hx with ⟨τ', hτ', rfl⟩
  exact hmax hτ'

/-! ### Constants of the proof (line 962) -/

/-- The dimension `d = dim(AB)`. -/
def dimAB (a b : Type) [Fintype a] [Fintype b] : ℕ := Fintype.card a * Fintype.card b

/-- `η = 2^{-(d²+2)²}` (line 962). -/
def etaOf (d : ℕ) : ℝ := ((2 : ℝ) ^ ((d ^ 2 + 2) ^ 2 : ℕ))⁻¹

/-- The threshold `j ≥ 240 log(1/η) = 240 (d²+2)²` (line 962), with base-two
logarithm. -/
def smoothingThreshold (d : ℕ) : ℕ := 240 * (d ^ 2 + 2) ^ 2

/-! ### Basic properties of the payoff -/

/-- For a state `τ` and a positive semidefinite `T`, `Tr(τ T) ≥ 0`. -/
theorem payoff_nonneg {X : Type} [Fintype X] [DecidableEq X] (τ : State X) {T : CMatrix X}
    (hT : 0 ≤ T) : 0 ≤ payoff τ T :=
  trace_mul_posSemidef_re_nonneg τ.pos (Matrix.nonneg_iff_posSemidef.mp hT)

/-- For a state `τ` and an effect `T`, `Tr(τ T) ≤ 1`. -/
theorem payoff_le_one {X : Type} [Fintype X] [DecidableEq X] (τ : State X) {T : CMatrix X}
    (hT : T ≤ 1) : payoff τ T ≤ 1 := by
  have h : 0 ≤ (τ.matrix * (1 - T)).trace.re :=
    trace_mul_posSemidef_re_nonneg τ.pos (Matrix.le_iff.mp hT)
  have htr : (τ.matrix * (1 - T)).trace = 1 - (τ.matrix * T).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, τ.trace_eq_one]
  rw [htr] at h
  simp only [Complex.sub_re, Complex.one_re] at h
  simp only [payoff]
  linarith

/-- The payoff of the maximally mixed state is the normalized trace. -/
theorem payoff_maximallyMixed {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (T : CMatrix X) :
    payoff (State.maximallyMixed X) T = T.trace.re / (Fintype.card X : ℝ) := by
  unfold payoff
  rw [State.maximallyMixed_matrix, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ### Density states are bounded by the identity -/

/-- Every density state is bounded by the identity in the matrix order. -/
theorem state_le_one {X : Type} [Fintype X] [DecidableEq X] (α : State X) : α.matrix ≤ 1 := by
  rw [Matrix.le_iff]
  have hspec : ∃ (U : Matrix.unitaryGroup X ℂ) (e : X → ℝ),
      α.matrix = (U : CMatrix X) * Matrix.diagonal (fun i => ((e i : ℝ) : ℂ)) * (U : CMatrix X)ᴴ ∧
      (∀ i, 0 ≤ e i) ∧ (∑ i, e i = 1) := by
    refine ⟨α.pos.isHermitian.eigenvectorUnitary, α.pos.isHermitian.eigenvalues, ?_, ?_, ?_⟩
    · have hs := α.pos.isHermitian.spectral_theorem
      rw [show (RCLike.ofReal ∘ α.pos.isHermitian.eigenvalues) =
        (fun i => ((α.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) from rfl] at hs
      simpa [Matrix.star_eq_conjTranspose] using hs
    · intro i
      exact α.pos.eigenvalues_nonneg i
    · have hc : (∑ i, ((α.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) = 1 :=
        α.pos.isHermitian.trace_eq_sum_eigenvalues.symm.trans α.trace_eq_one
      exact Complex.ofReal_injective (by simpa using hc)
  rcases hspec with ⟨U, e, hα, he0, he1⟩
  have he1' : ∀ i : X, e i ≤ 1 := by
    intro i
    calc e i ≤ e i + ∑ j ∈ Finset.univ.erase i, e j :=
          le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => he0 j))
      _ = ∑ j : X, e j := by
          rw [add_comm]
          exact Finset.sum_erase_add (s := Finset.univ) (f := e) (Finset.mem_univ i)
      _ = 1 := he1
  have hdiag : (Matrix.diagonal (fun i : X => ((1 - e i : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    simp only [Complex.zero_le_real]
    linarith [he0 i, he1' i]
  have hconj : ((U : CMatrix X) *
      Matrix.diagonal (fun i : X => ((1 - e i : ℝ) : ℂ)) * (U : CMatrix X)ᴴ).PosSemidef :=
    hdiag.mul_mul_conjTranspose_same (U : CMatrix X)
  have hD : (1 : CMatrix X) - Matrix.diagonal (fun i : X => ((e i : ℝ) : ℂ)) =
      Matrix.diagonal (fun i : X => ((1 - e i : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.diagonal, hij]
  have hdiff : 1 - α.matrix = (U : CMatrix X) *
      Matrix.diagonal (fun i : X => ((1 - e i : ℝ) : ℂ)) * (U : CMatrix X)ᴴ := by
    have h1 : (1 : CMatrix X) = (U : CMatrix X) * 1 * (U : CMatrix X)ᴴ := by
      rw [Matrix.mul_one, ← Matrix.star_eq_conjTranspose]
      exact (Matrix.mem_unitaryGroup_iff.mp U.2).symm
    rw [hα, h1]
    calc (U : CMatrix X) * 1 * (U : CMatrix X)ᴴ -
          ((U : CMatrix X) * Matrix.diagonal (fun i : X => ((e i : ℝ) : ℂ)) * (U : CMatrix X)ᴴ)
        = ((U : CMatrix X) * 1 - (U : CMatrix X) *
            Matrix.diagonal (fun i : X => ((e i : ℝ) : ℂ))) * (U : CMatrix X)ᴴ := by
            rw [← Matrix.sub_mul]
      _ = (U : CMatrix X) * ((1 : CMatrix X) -
            Matrix.diagonal (fun i : X => ((e i : ℝ) : ℂ))) * (U : CMatrix X)ᴴ := by
            rw [← Matrix.mul_sub]
      _ = (U : CMatrix X) * Matrix.diagonal (fun i : X => ((1 - e i : ℝ) : ℂ)) *
            (U : CMatrix X)ᴴ := by
            rw [hD]
  rw [hdiff]
  exact hconj

/-- For a state `α` and a positive semidefinite `T`, `Tr(α T) ≤ Tr(T)`. -/
theorem trace_le_trace_of_effect {X : Type} [Fintype X] [DecidableEq X] (α : State X)
    {T : CMatrix X} (hT : 0 ≤ T) : (α.matrix * T).trace.re ≤ T.trace.re := by
  have h : 0 ≤ ((1 - α.matrix) * T).trace.re :=
    trace_mul_posSemidef_re_nonneg (Matrix.le_iff.mp (state_le_one α))
      (Matrix.nonneg_iff_posSemidef.mp hT)
  have htr : ((1 - α.matrix) * T).trace = T.trace - (α.matrix * T).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  rw [htr] at h
  simp only [Complex.sub_re] at h
  linarith

/-! ### The inner maximum and the testing value -/

theorem bddAbove_payoff_image (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (j : ℕ) {T : CMatrix (Prod (TensorPower a j) (TensorPower b j))} (hT1 : T ≤ 1) :
    BddAbove ((fun τ => payoff τ T) '' separableSet a b j) :=
  ⟨1, by
    intro x hx
    rcases hx with ⟨τ, _, rfl⟩
    exact payoff_le_one τ hT1⟩

theorem separableMax_le_one (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (j : ℕ)
    {T : CMatrix (Prod (TensorPower a j) (TensorPower b j))} (hT1 : T ≤ 1) :
    separableMax a b j T ≤ 1 :=
  by
    obtain ⟨τ, hτ⟩ := separableSet_nonempty a b j
    refine csSup_le ⟨payoff τ T, ⟨τ, hτ, rfl⟩⟩ ?_
    intro x hx
    rcases hx with ⟨τ', _, rfl⟩
    exact payoff_le_one τ' hT1

/-- Every element of the inner maximum is bounded by it. -/
theorem payoff_le_separableMax (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (j : ℕ) {T : CMatrix (Prod (TensorPower a j) (TensorPower b j))} (hT1 : T ≤ 1)
    {τ : State (Prod (TensorPower a j) (TensorPower b j))} (hτ : τ ∈ separableSet a b j) :
    payoff τ T ≤ separableMax a b j T :=
  le_csSup (bddAbove_payoff_image a b j hT1) ⟨τ, hτ, rfl⟩

theorem separableMax_nonneg (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (j : ℕ)
    {T : CMatrix (Prod (TensorPower a j) (TensorPower b j))} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    0 ≤ separableMax a b j T := by
  obtain ⟨τ, hτ⟩ := separableSet_nonempty a b j
  exact (payoff_nonneg τ hT0).trans (payoff_le_separableMax a b j hT1 hτ)

theorem bddBelow_separableMax_image (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Nonempty a] [Nonempty b] (j : ℕ) (α : State (Prod (TensorPower a j)
    (TensorPower b j))) (ε : ℝ) :
    BddBelow (separableMax a b j '' feasibleEffects α ε) :=
  ⟨0, by
    intro x hx
    rcases hx with ⟨T, hT, rfl⟩
    exact separableMax_nonneg a b j hT.1 hT.2.1⟩

/-- For `ε ≥ 0` the identity is a feasible effect. -/
theorem one_mem_feasibleEffects {X : Type} [Fintype X] [DecidableEq X] (α : State X) {ε : ℝ}
    (hε : 0 ≤ ε) : (1 : CMatrix X) ∈ feasibleEffects α ε := by
  refine ⟨zero_le_one, le_refl (1 : CMatrix X), ?_⟩
  rw [Matrix.mul_one, α.trace_re_eq_one]
  linarith

theorem feasibleEffects_nonempty {X : Type} [Fintype X] [DecidableEq X] (α : State X) {ε : ℝ}
    (hε : 0 ≤ ε) : (feasibleEffects α ε).Nonempty :=
  ⟨1, one_mem_feasibleEffects α hε⟩

/-- The outer minimum in Eq. `sm:eq:testing` is attained (work item 4). -/
theorem exists_testingValue_eq (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Nonempty a] [Nonempty b] (ρ : State (Prod a b)) (j : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) : ∃ T ∈ feasibleEffects (ρ.tensorPowerBipartite j) ε,
      testingValue a b ρ j ε = separableMax a b j T :=
  (isCompact_feasibleEffects (ρ.tensorPowerBipartite j) ε).exists_sInf_image_eq
    (feasibleEffects_nonempty (ρ.tensorPowerBipartite j) hε)
    (continuous_separableMax a b j).continuousOn

theorem testingValue_le (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (ρ : State (Prod a b)) (j : ℕ) (ε : ℝ)
    {T : CMatrix (Prod (TensorPower a j) (TensorPower b j))}
    (hT : T ∈ feasibleEffects (ρ.tensorPowerBipartite j) ε) :
    testingValue a b ρ j ε ≤ separableMax a b j T :=
  csInf_le (bddBelow_separableMax_image a b j (ρ.tensorPowerBipartite j) ε) ⟨T, hT, rfl⟩

theorem le_testingValue (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (ρ : State (Prod a b)) (j : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {c : ℝ}
    (hc : ∀ T ∈ feasibleEffects (ρ.tensorPowerBipartite j) ε, c ≤ separableMax a b j T) :
    c ≤ testingValue a b ρ j ε := by
  refine le_csInf ((feasibleEffects_nonempty (ρ.tensorPowerBipartite j) hε).image _) ?_
  intro x hx
  rcases hx with ⟨T, hT, rfl⟩
  exact hc T hT

theorem testingValue_le_one (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (ρ : State (Prod a b)) (j : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    testingValue a b ρ j ε ≤ 1 :=
  (testingValue_le a b ρ j ε (one_mem_feasibleEffects (ρ.tensorPowerBipartite j) hε)).trans
    (separableMax_le_one a b j (le_refl 1))

/-- The lower bound `testingValue ≥ (1 - ε)/d^j` obtained by testing against the
maximally mixed state (lines 984–986). -/
theorem testingValue_ge (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (ρ : State (Prod a b)) (j : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (1 - ε) / ((dimAB a b : ℝ) ^ j) ≤ testingValue a b ρ j ε := by
  apply le_testingValue a b ρ j hε
  intro T hT
  rcases hT with ⟨hT0, hT1, hαT⟩
  have hmem := maximallyMixed_mem_separableSet a b j
  have hmax : payoff (State.maximallyMixed (Prod (TensorPower a j) (TensorPower b j))) T ≤
      separableMax a b j T := payoff_le_separableMax a b j hT1 hmem
  have hpay : payoff (State.maximallyMixed (Prod (TensorPower a j) (TensorPower b j))) T =
      T.trace.re / (Fintype.card (Prod (TensorPower a j) (TensorPower b j)) : ℝ) :=
    payoff_maximallyMixed T
  have hcard : (Fintype.card (Prod (TensorPower a j) (TensorPower b j)) : ℝ) =
      (dimAB a b : ℝ) ^ j := by
    simp only [Fintype.card_prod, tensorPower_card, dimAB, Nat.cast_mul, Nat.cast_pow]
    ring
  have hle : payoff (ρ.tensorPowerBipartite j) T ≤ T.trace.re :=
    trace_le_trace_of_effect (ρ.tensorPowerBipartite j) hT0
  have hαT' : 1 - ε ≤ payoff (ρ.tensorPowerBipartite j) T := hαT
  have h1 : 1 - ε ≤ T.trace.re := hαT'.trans hle
  have hcardpos : (0 : ℝ) < (dimAB a b : ℝ) ^ j := by
    have hd : 0 < dimAB a b := Nat.mul_pos (Fintype.card_pos_iff.mpr inferInstance)
      (Fintype.card_pos_iff.mpr inferInstance)
    positivity
  rw [hpay, hcard] at hmax
  exact (div_le_div_of_nonneg_right h1 hcardpos.le).trans hmax

/-- `H_j(ε) ≥ 0` (work item 3). -/
theorem testingExponent_nonneg (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (ρ : State (Prod a b)) (j : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ testingExponent a b ρ j ε := by
  unfold testingExponent
  have h1 : testingValue a b ρ j ε ≤ 1 := testingValue_le_one a b ρ j hε
  have h0 : 0 ≤ testingValue a b ρ j ε := by
    refine le_csInf ((feasibleEffects_nonempty (ρ.tensorPowerBipartite j) hε).image _) ?_
    intro x hx
    rcases hx with ⟨T, hT, rfl⟩
    exact separableMax_nonneg a b j hT.1 hT.2.1
  by_cases hpos : 0 < testingValue a b ρ j ε
  · have hlog : Real.logb 2 (testingValue a b ρ j ε) ≤ 0 :=
      (Real.logb_nonpos_iff (by norm_num : (1 : ℝ) < 2) hpos).mpr h1
    linarith
  · have hzero : testingValue a b ρ j ε = 0 := le_antisymm (not_lt.mp hpos) h0
    rw [hzero, Real.logb_zero]
    linarith

/-- Monotonicity of `H_j` in the tolerance (work item 3; line 983). -/
theorem testingExponent_mono (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (ρ : State (Prod a b)) (j : ℕ) {ε ε' : ℝ} (hεε' : ε ≤ ε')
    (hε0 : 0 ≤ ε) (hε'1 : ε' < 1) :
    testingExponent a b ρ j ε ≤ testingExponent a b ρ j ε' := by
  have hε'0 : 0 ≤ ε' := by linarith
  have hsub : feasibleEffects (ρ.tensorPowerBipartite j) ε ⊆
      feasibleEffects (ρ.tensorPowerBipartite j) ε' := by
    intro T hT
    rcases hT with ⟨hT0, hT1, hT⟩
    exact ⟨hT0, hT1, by linarith [hεε', hT]⟩
  have hne : (feasibleEffects (ρ.tensorPowerBipartite j) ε).Nonempty :=
    feasibleEffects_nonempty _ hε0
  have hbd : BddBelow (separableMax a b j '' feasibleEffects (ρ.tensorPowerBipartite j) ε') :=
    bddBelow_separableMax_image a b j (ρ.tensorPowerBipartite j) ε'
  have hval : testingValue a b ρ j ε' ≤ testingValue a b ρ j ε := by
    refine csInf_le_csInf hbd (hne.image _) ?_
    intro x hx
    rcases hx with ⟨T, hT, rfl⟩
    exact ⟨T, hsub hT, rfl⟩
  have hpos' : 0 < testingValue a b ρ j ε' := by
    have hge := testingValue_ge a b ρ j hε'0
    have hd : 0 < (dimAB a b : ℝ) ^ j := by
      have hd' : 0 < dimAB a b := Nat.mul_pos (Fintype.card_pos_iff.mpr inferInstance)
        (Fintype.card_pos_iff.mpr inferInstance)
      positivity
    have hnum : 0 < 1 - ε' := by linarith
    exact lt_of_lt_of_le (div_pos hnum hd) hge
  have hlog : Real.logb 2 (testingValue a b ρ j ε') ≤
      Real.logb 2 (testingValue a b ρ j ε) := log2_mono_of_pos hpos' hval
  unfold testingExponent
  linarith

/-- The finite-`j` bound `H_j(1/2) ≤ j log d + 1` (lines 984–986). -/
theorem testingExponent_half_le (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Nonempty a] [Nonempty b] (ρ : State (Prod a b)) (j : ℕ) :
    testingExponent a b ρ j (1 / 2) ≤ (j : ℝ) * Real.logb 2 (dimAB a b) + 1 := by
  have hge := testingValue_ge a b ρ j (ε := 1 / 2) (by norm_num)
  have hd : 0 < (dimAB a b : ℝ) ^ j := by
    have hd' : 0 < dimAB a b := Nat.mul_pos (Fintype.card_pos_iff.mpr inferInstance)
      (Fintype.card_pos_iff.mpr inferInstance)
    positivity
  have hpos : 0 < testingValue a b ρ j (1 / 2) :=
    lt_of_lt_of_le (div_pos (by norm_num) hd) hge
  have hlog : Real.logb 2 ((1 - 1 / 2) / ((dimAB a b : ℝ) ^ j)) ≤
      Real.logb 2 (testingValue a b ρ j (1 / 2)) := log2_mono_of_pos (div_pos (by norm_num) hd) hge
  have hval : Real.logb 2 ((1 - 1 / 2) / ((dimAB a b : ℝ) ^ j)) =
      -((j : ℝ) * Real.logb 2 (dimAB a b) + 1) := by
    have hdiv : Real.logb 2 ((1 - 1 / 2) / ((dimAB a b : ℝ) ^ j)) =
        Real.logb 2 (1 / 2) - Real.logb 2 ((dimAB a b : ℝ) ^ j) := by
      have h1 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [h1]
      exact Real.logb_div (by norm_num) (by positivity)
    rw [hdiv]
    have hpow : Real.logb 2 ((dimAB a b : ℝ) ^ j) = (j : ℝ) * Real.logb 2 (dimAB a b) := by
      unfold Real.logb
      rw [Real.log_pow]
      ring
    have hhalf : Real.logb 2 (1 / 2 : ℝ) = -1 := by
      have h1 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      rw [h1]
      exact log2_two_rpow (-1 : ℝ)
    rw [hpow, hhalf]
    ring
  rw [hval] at hlog
  unfold testingExponent
  linarith

/-! ### The chain of lines 977–982 -/

/-- The variational bound `|Tr(ξ T) - Tr(α T)| ≤ ½ ‖ξ - α‖₁` for effects `T`. -/
theorem abs_payoff_sub_le_traceNorm {X : Type} [Fintype X] [DecidableEq X] (ξ α : State X)
    {T : CMatrix X} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    |payoff ξ T - payoff α T| ≤ (1 / 2) * traceNorm (ξ.matrix - α.matrix) := by
  let B : CMatrix X := psdSqrt T
  have hTpsd : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hT0
  have hBB : B * B = T := by simpa [B] using psdSqrt_mul_self_of_posSemidef hTpsd
  have hBh : B.IsHermitian := psdSqrt_isHermitian T
  have hTT : (T - T * T).PosSemidef := by
    have hEq : T - T * T = B * (1 - T) * B := by
      calc T - T * T = B * B - (B * B) * (B * B) := by rw [hBB]
        _ = B * B - B * (B * (B * B)) := by simp only [Matrix.mul_assoc]
        _ = B * (1 - B * B) * B := by
            simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
        _ = B * (1 - T) * B := by rw [hBB]
    rw [hEq]
    have h1T : (1 - T).PosSemidef := Matrix.le_iff.mp hT1
    have h := h1T.mul_mul_conjTranspose_same B
    rwa [hBh.eq] at h
  let K : CMatrix X := (2 : ℝ) • T - 1
  have hKh : Kᴴ = K := by
    simp only [K, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hTpsd.isHermitian.eq, star_ofNat]
  have hK : Kᴴ * K ≤ 1 := by
    rw [Matrix.le_iff]
    have hKK : Kᴴ * K = 1 - (4 : ℝ) • (T - T * T) := by
      rw [hKh]
      simp only [K, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul]
      module
    rw [hKK]
    have h4 : ((4 : ℝ) • (T - T * T)).PosSemidef := hTT.smul (by norm_num)
    simpa using h4
  have hvar := traceNorm_variational_contraction_abs_trace_le (ξ.matrix - α.matrix) K hK
  have htr : ((ξ.matrix - α.matrix) * K).trace =
      (2 : ℂ) * ((ξ.matrix * T).trace - (α.matrix * T).trace) := by
    simp only [K, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, ξ.trace_eq_one, α.trace_eq_one,
      Complex.real_smul, Complex.ofReal_ofNat]
    ring
  rw [htr] at hvar
  have hnorm : ‖(2 : ℂ) * ((ξ.matrix * T).trace - (α.matrix * T).trace)‖ =
      2 * |payoff ξ T - payoff α T| := by
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [norm_mul, h2]
    have him : ((ξ.matrix * T).trace).im = 0 := trace_mul_posSemidef_im_eq_zero ξ.pos hTpsd
    have him' : ((α.matrix * T).trace).im = 0 := trace_mul_posSemidef_im_eq_zero α.pos hTpsd
    have hre : ‖(ξ.matrix * T).trace - (α.matrix * T).trace‖ = |payoff ξ T - payoff α T| := by
      have hz : (ξ.matrix * T).trace - (α.matrix * T).trace =
          ((payoff ξ T - payoff α T : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [payoff]
        · simp [payoff, him, him']
      rw [hz, Complex.norm_real, Real.norm_eq_abs]
    rw [hre]
  linarith

/-- Fuchs–van de Graaf in the form used at lines 979–980:
`‖ξ - α‖₁ ≤ 2 P(ξ, α)`. -/
theorem traceNorm_sub_le_two_mul_purifiedDistance {X : Type} [Fintype X] [DecidableEq X]
    (ξ α : State X) : traceNorm (ξ.matrix - α.matrix) ≤ 2 * ξ.purifiedDistance α := by
  have h := State.fuchs_van_de_graaf_upper ξ α
  have hdef : ξ.normalizedTraceDistance α = (1 / 2) * traceNorm (ξ.matrix - α.matrix) := rfl
  rw [hdef] at h
  have hp : ξ.purifiedDistance α = Real.sqrt (1 - ξ.squaredFidelity α) := rfl
  rw [hp]
  linarith

/-- The estimate `Tr(ξ T) ≥ Tr(α T) - q` when `P(ξ, α) ≤ q` (lines 977–981). -/
theorem payoff_ge_of_purifiedDistance_le {X : Type} [Fintype X] [DecidableEq X] (ξ α : State X)
    {T : CMatrix X} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) {q : ℝ} (hq : ξ.purifiedDistance α ≤ q) :
    payoff α T - q ≤ payoff ξ T := by
  have h1 := abs_payoff_sub_le_traceNorm ξ α hT0 hT1
  have h2 := traceNorm_sub_le_two_mul_purifiedDistance ξ α
  have hpd0 : 0 ≤ ξ.purifiedDistance α := Real.sqrt_nonneg _
  have h3 : |payoff ξ T - payoff α T| ≤ q := by linarith
  have h4 := neg_abs_le (payoff ξ T - payoff α T)
  linarith

/-- `Tr(ξ T) ≤ 2^λ Tr(τ T)` when `ξ ≤ 2^λ τ` and `0 ≤ T` (line 977). -/
theorem payoff_le_smul_payoff {X : Type} [Fintype X] [DecidableEq X] {ξ τ : State X} {l : ℝ}
    (h : ξ.matrix ≤ (2 ^ l : ℝ) • τ.matrix) {T : CMatrix X} (hT0 : 0 ≤ T) :
    payoff ξ T ≤ (2 ^ l) * payoff τ T := by
  have hpsd : ((2 ^ l : ℝ) • τ.matrix - ξ.matrix).PosSemidef := Matrix.le_iff.mp h
  have h0 : 0 ≤ (((2 ^ l : ℝ) • τ.matrix - ξ.matrix) * T).trace.re :=
    trace_mul_posSemidef_re_nonneg hpsd (Matrix.nonneg_iff_posSemidef.mp hT0)
  have htr : (((2 ^ l : ℝ) • τ.matrix - ξ.matrix) * T).trace =
      ((2 ^ l : ℝ) : ℂ) * (τ.matrix * T).trace - (ξ.matrix * T).trace := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, Complex.real_smul]
  rw [htr] at h0
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at h0
  simp only [payoff]
  linarith

/-- The exponent `λ` in `ξ ≤ 2^λ τ` is nonnegative for states `ξ, τ`. -/
theorem nonneg_of_le_rpow_smul {X : Type} [Fintype X] [DecidableEq X] {ξ τ : State X} {l : ℝ}
    (h : ξ.matrix ≤ (2 ^ l : ℝ) • τ.matrix) : 0 ≤ l := by
  have hpsd : ((2 ^ l : ℝ) • τ.matrix - ξ.matrix).PosSemidef := Matrix.le_iff.mp h
  have h0 : 0 ≤ ((2 ^ l : ℝ) • τ.matrix - ξ.matrix).trace.re :=
    (Matrix.PosSemidef.trace_nonneg hpsd).1
  have htr : ((2 ^ l : ℝ) • τ.matrix - ξ.matrix).trace = ((2 ^ l : ℝ) : ℂ) - 1 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, τ.trace_eq_one, ξ.trace_eq_one, Complex.real_smul]
    ring
  rw [htr] at h0
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re] at h0
  have h1 : 1 ≤ (2 : ℝ) ^ l := by linarith
  have hlog : 0 ≤ Real.logb 2 ((2 : ℝ) ^ l) := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1
  have hlog' : Real.logb 2 ((2 : ℝ) ^ l) = l := log2_two_rpow l
  linarith

/-- The smoothing optimization is feasible for every nonnegative radius: use
`ξ = α_j`, the maximally mixed separable state, and `2^λ = dim(A^jB^j)`. -/
theorem smoothingExponent_feasible (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Nonempty a] [Nonempty b] (ρ : State (Prod a b)) (j : ℕ) {q : ℝ}
    (hq : 0 ≤ q) : ∃ (ξ τ : State (Prod (TensorPower a j) (TensorPower b j))) (l : ℝ),
      IsSeparable τ ∧ ξ.matrix ≤ (2 ^ l : ℝ) • τ.matrix ∧
        ξ.purifiedDistance (ρ.tensorPowerBipartite j) ≤ q := by
  let X := Prod (TensorPower a j) (TensorPower b j)
  let l := Real.logb 2 (Fintype.card X : ℝ)
  have hcard : 0 < (Fintype.card X : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance)
  have hpow : (2 : ℝ) ^ l = (Fintype.card X : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hcard
  let τ := State.maximallyMixed X
  have hτ : IsSeparable τ := maximallyMixed_mem_separableSet a b j
  have hscale : (2 ^ l : ℝ) • τ.matrix = 1 := by
    rw [hpow]
    ext x y
    simp [τ, State.maximallyMixed_matrix, Matrix.smul_apply, Complex.real_smul]
  refine ⟨ρ.tensorPowerBipartite j, τ, l, hτ, ?_, ?_⟩
  · rw [hscale]
    exact state_le_one _
  · rw [State.purifiedDistance_self]
    exact hq

/-- Smoothing data with a fixed upper bound on the exponent. -/
private def smoothingDataBelow (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ : State (Prod a b)) (j : ℕ) (q u : ℝ) :
    Set (State (Prod (TensorPower a j) (TensorPower b j)) ×
      State (Prod (TensorPower a j) (TensorPower b j)) × ℝ) :=
  {p | p.2.2 ∈ Set.Icc 0 u ∧ IsSeparable p.2.1 ∧
    p.1.matrix ≤ (2 ^ p.2.2 : ℝ) • p.2.1.matrix ∧
      p.1.purifiedDistance (ρ.tensorPowerBipartite j) ≤ q}

private theorem isCompact_smoothingDataBelow (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (j : ℕ) (q u : ℝ) :
    IsCompact (smoothingDataBelow a b ρ j q u) := by
  let X := Prod (TensorPower a j) (TensorPower b j)
  let B : Set (State X × State X × ℝ) :=
    Set.univ ×ˢ (Set.univ ×ˢ Set.Icc 0 u)
  have hB : IsCompact B :=
    (State.isCompact_univ (a := X)).prod ((State.isCompact_univ (a := X)).prod isCompact_Icc)
  have hτcont : Continuous (fun p : State X × State X × ℝ => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hτ : IsClosed {p : State X × State X × ℝ | IsSeparable p.2.1} :=
    (isClosed_separableSet a b j).preimage hτcont
  have hlcont : Continuous (fun p : State X × State X × ℝ => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hξcont : Continuous (fun p : State X × State X × ℝ => p.1.matrix) :=
    State.continuous_matrix.comp continuous_fst
  have hτmatcont : Continuous (fun p : State X × State X × ℝ => p.2.1.matrix) :=
    State.continuous_matrix.comp hτcont
  have hdiff : Continuous (fun p : State X × State X × ℝ =>
      (2 ^ p.2.2 : ℝ) • p.2.1.matrix - p.1.matrix) :=
    (((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp hlcont).smul
      hτmatcont).sub hξcont
  have horder : IsClosed {p : State X × State X × ℝ |
      p.1.matrix ≤ (2 ^ p.2.2 : ℝ) • p.2.1.matrix} := by
    rw [show {p : State X × State X × ℝ |
        p.1.matrix ≤ (2 ^ p.2.2 : ℝ) • p.2.1.matrix} =
      {p | ((2 ^ p.2.2 : ℝ) • p.2.1.matrix - p.1.matrix).PosSemidef} by
        ext p
        exact Matrix.le_iff]
    exact (psdCone X).isClosed.preimage hdiff
  have hPbase : IsClosed {ξ : State X |
      ξ.purifiedDistance (ρ.tensorPowerBipartite j) ≤ q} := by
    rw [show {ξ : State X | ξ.purifiedDistance (ρ.tensorPowerBipartite j) ≤ q} =
      {ξ | (ρ.tensorPowerBipartite j).purifiedDistance ξ ≤ q} by
        ext ξ
        change ξ.purifiedDistance (ρ.tensorPowerBipartite j) ≤ q ↔
          (ρ.tensorPowerBipartite j).purifiedDistance ξ ≤ q
        rw [State.purifiedDistance_comm]]
    exact State.purifiedBall_isClosed (ρ.tensorPowerBipartite j) q
  have hP : IsClosed {p : State X × State X × ℝ |
      p.1.purifiedDistance (ρ.tensorPowerBipartite j) ≤ q} := hPbase.preimage continuous_fst
  have heq : smoothingDataBelow a b ρ j q u = B ∩ {p : State X × State X × ℝ |
      IsSeparable p.2.1 ∧ p.1.matrix ≤ (2 ^ p.2.2 : ℝ) • p.2.1.matrix ∧
        p.1.purifiedDistance (ρ.tensorPowerBipartite j) ≤ q} := by
    ext p
    simp only [smoothingDataBelow, B, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      Set.mem_ofPred_eq, true_and]
    rfl
  rw [heq]
  exact hB.inter_right (hτ.inter (horder.inter hP))

/-- The minimum defining `M_j(q)` is attained (work item 4). -/
theorem exists_smoothingExponent_eq (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Nonempty a] [Nonempty b] (ρ : State (Prod a b)) (j : ℕ) {q : ℝ}
    (hq : 0 ≤ q) : ∃ (ξ τ : State (Prod (TensorPower a j) (TensorPower b j))) (l : ℝ),
      IsSeparable τ ∧ ξ.matrix ≤ (2 ^ l : ℝ) • τ.matrix ∧
        ξ.purifiedDistance (ρ.tensorPowerBipartite j) ≤ q ∧
          smoothingExponent a b ρ j q = l := by
  let S : Set ℝ := {l : ℝ | ∃ (ξ τ : State (Prod (TensorPower a j) (TensorPower b j))),
    IsSeparable τ ∧ ξ.matrix ≤ (2 ^ l : ℝ) • τ.matrix ∧
      ξ.purifiedDistance (ρ.tensorPowerBipartite j) ≤ q}
  have hSne : S.Nonempty := by
    obtain ⟨ξ, τ, l, hτ, hξτ, hP⟩ := smoothingExponent_feasible a b ρ j hq
    exact ⟨l, ξ, τ, hτ, hξτ, hP⟩
  have hSbdd : BddBelow S := ⟨0, by
    intro l hl
    rcases hl with ⟨ξ, τ, _, hξτ, _⟩
    exact nonneg_of_le_rpow_smul hξτ⟩
  obtain ⟨ξ₀, τ₀, u, hτ₀, hξτ₀, hP₀⟩ := smoothingExponent_feasible a b ρ j hq
  have hu0 : 0 ≤ u := nonneg_of_le_rpow_smul hξτ₀
  have hKne : (smoothingDataBelow a b ρ j q u).Nonempty :=
    ⟨(ξ₀, τ₀, u), ⟨hu0, le_rfl⟩, hτ₀, hξτ₀, hP₀⟩
  obtain ⟨p, hpK, hpmin⟩ := (isCompact_smoothingDataBelow a b ρ j q u).exists_isMinOn
    hKne (continuous_snd.comp continuous_snd).continuousOn
  rcases p with ⟨ξ, τ, l⟩
  have hlS : l ∈ S := ⟨ξ, τ, hpK.2.1, hpK.2.2.1, hpK.2.2.2⟩
  have hmin : ∀ r ∈ S, l ≤ r := by
    intro r hr
    rcases hr with ⟨ξ', τ', hτ', hξτ', hP'⟩
    by_cases hru : r ≤ u
    · exact hpmin (show (ξ', τ', r) ∈ smoothingDataBelow a b ρ j q u from
        ⟨⟨nonneg_of_le_rpow_smul hξτ', hru⟩, hτ', hξτ', hP'⟩)
    · exact hpK.1.2.trans (le_of_lt (lt_of_not_ge hru))
  have hMl : smoothingExponent a b ρ j q ≤ l := csInf_le hSbdd hlS
  have hlM : l ≤ smoothingExponent a b ρ j q := le_csInf hSne hmin
  exact ⟨ξ, τ, l, hpK.2.1, hpK.2.2.1, hpK.2.2.2, le_antisymm hMl hlM⟩

/-- `H_j(1/2) ≤ M_j(√(2η)) + 2` (lines 975–982). -/
theorem testingExponent_half_le_smoothingExponent_add_two (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b] (ρ : State (Prod a b)) (j : ℕ) {η : ℝ}
    (hη0 : 0 ≤ η) (hη32 : η ≤ 1 / 32)
    (hfeas : ∃ (ξ τ : State (Prod (TensorPower a j) (TensorPower b j))) (l : ℝ),
      IsSeparable τ ∧ ξ.matrix ≤ (2 ^ l : ℝ) • τ.matrix ∧
        ξ.purifiedDistance (ρ.tensorPowerBipartite j) ≤ Real.sqrt (2 * η)) :
    testingExponent a b ρ j (1 / 2) ≤ smoothingExponent a b ρ j (Real.sqrt (2 * η)) + 2 := by
  let S : Set ℝ := {l : ℝ | ∃ (ξ τ : State (Prod (TensorPower a j) (TensorPower b j))),
    IsSeparable τ ∧ ξ.matrix ≤ (2 ^ l : ℝ) • τ.matrix ∧
      ξ.purifiedDistance (ρ.tensorPowerBipartite j) ≤ Real.sqrt (2 * η)}
  have hM : smoothingExponent a b ρ j (Real.sqrt (2 * η)) = sInf S := rfl
  have h2η : 0 ≤ 2 * η := by linarith
  have hSne : S.Nonempty := by
    rcases hfeas with ⟨ξ, τ, l, h⟩
    exact ⟨l, ξ, τ, h⟩
  have hSbdd : BddBelow S := ⟨0, by
    intro l hl
    rcases hl with ⟨ξ, τ, _, hξτ, _⟩
    exact nonneg_of_le_rpow_smul hξτ⟩
  have hsqrt : Real.sqrt (2 * η) ≤ 1 / 4 := by
    have h2 : 2 * η ≤ (1 / 4 : ℝ) ^ 2 := by linarith [h2η]
    calc Real.sqrt (2 * η) ≤ Real.sqrt ((1 / 4 : ℝ) ^ 2) := Real.sqrt_le_sqrt h2
      _ = 1 / 4 := Real.sqrt_sq (by norm_num)
  have hmain : ∀ δ : ℝ, 0 < δ →
      testingExponent a b ρ j (1 / 2) ≤
        smoothingExponent a b ρ j (Real.sqrt (2 * η)) + δ + 2 := by
    intro δ hδ
    obtain ⟨l, hlS, hl⟩ := exists_lt_of_csInf_lt hSne (by linarith : sInf S < sInf S + δ)
    rcases hlS with ⟨ξ, τ, hτ, hξτ, hP⟩
    have hval : (2 : ℝ) ^ (-(l + 2)) ≤ testingValue a b ρ j (1 / 2) := by
      apply le_testingValue a b ρ j (by norm_num)
      intro T hT
      rcases hT with ⟨hT0, hT1, hαT⟩
      have hpay : 1 / 4 ≤ payoff ξ T := by
        have hq := payoff_ge_of_purifiedDistance_le ξ (ρ.tensorPowerBipartite j) hT0 hT1 hP
        have hT' : 1 / 2 ≤ payoff (ρ.tensorPowerBipartite j) T := by
          unfold payoff
          linarith [hαT]
        linarith [hsqrt]
      have hle : payoff ξ T ≤ (2 ^ l) * payoff τ T := payoff_le_smul_payoff hξτ hT0
      have hτpay : (2 : ℝ) ^ (-(l + 2)) ≤ payoff τ T := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
        have hle' : ((2 : ℝ) ^ l)⁻¹ * payoff ξ T ≤ payoff τ T := by
          have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
          have hcancel : ((2 : ℝ) ^ l)⁻¹ * ((2 : ℝ) ^ l * payoff τ T) = payoff τ T := by
            rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
          rwa [hcancel] at hm
        have hmul := mul_le_mul_of_nonneg_left hpay (inv_nonneg.mpr hpos.le)
        have hsplit : (2 : ℝ) ^ (-(l + 2)) = ((2 : ℝ) ^ l)⁻¹ * (1 / 4) := by
          have hneg : -(l + 2) = -l + (-2 : ℝ) := by ring
          rw [hneg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num)]
          norm_num
        rw [hsplit]
        exact hmul.trans hle'
      have hmax : payoff τ T ≤ separableMax a b j T := payoff_le_separableMax a b j hT1 hτ
      exact hτpay.trans hmax
    have hlog : Real.logb 2 ((2 : ℝ) ^ (-(l + 2))) ≤
        Real.logb 2 (testingValue a b ρ j (1 / 2)) :=
      log2_mono_of_pos (by positivity) hval
    have hlog' : Real.logb 2 ((2 : ℝ) ^ (-(l + 2))) = -(l + 2) := log2_two_rpow (-(l + 2))
    unfold testingExponent
    linarith [hlog, hlog', hl, hM]
  by_contra hlt
  have hlt' : smoothingExponent a b ρ j (Real.sqrt (2 * η)) + 2 <
      testingExponent a b ρ j (1 / 2) := lt_of_not_ge hlt
  have hδ : 0 < (testingExponent a b ρ j (1 / 2) -
      smoothingExponent a b ρ j (Real.sqrt (2 * η)) - 2) / 2 := by linarith
  have h := hmain _ hδ
  linarith

/-! ### Constants of the proof (line 962) -/

theorem etaOf_pos (d : ℕ) : 0 < etaOf d := by
  unfold etaOf
  positivity

/-- For `d ≥ 2` the constant `η` of line 962 satisfies `η ≤ 1/32`, so that
`√(2η) ≤ 1/4` (line 981). -/
theorem etaOf_le_inv32 {d : ℕ} (hd : 2 ≤ d) : etaOf d ≤ 1 / 32 := by
  unfold etaOf
  have hN : 5 ≤ (d ^ 2 + 2) ^ 2 := by nlinarith
  have h2 : (2 : ℝ) ^ 5 ≤ (2 : ℝ) ^ ((d ^ 2 + 2) ^ 2 : ℕ) :=
    pow_le_pow_right₀ (by norm_num) hN
  have h32 : (32 : ℝ) ≤ (2 : ℝ) ^ ((d ^ 2 + 2) ^ 2 : ℕ) := by
    calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
      _ ≤ (2 : ℝ) ^ ((d ^ 2 + 2) ^ 2 : ℕ) := h2
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((d ^ 2 + 2) ^ 2 : ℕ) := by positivity
  have hinv : ((2 : ℝ) ^ ((d ^ 2 + 2) ^ 2 : ℕ))⁻¹ ≤ (32 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) h32
  simpa [one_div] using hinv

/-- `log(1/η) = (d²+2)²` (base two). -/
theorem logb_one_div_etaOf (d : ℕ) :
    Real.logb 2 (1 / etaOf d) = (((d ^ 2 + 2) ^ 2 : ℕ) : ℝ) := by
  have h : 1 / etaOf d = (2 : ℝ) ^ ((d ^ 2 + 2) ^ 2 : ℕ) := by
    simp [etaOf]
  rw [h]
  unfold Real.logb
  rw [Real.log_pow]
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  exact mul_div_cancel_right₀ _ hlog2

/-! ### The two intermediate estimates -/

/-- **Fixed-tolerance smoothing estimates** (Eq. `sm:eq:smoothing-gap`,
lines 963–973, from D. Grinko and L. Lami, *Sample complexity of quantum
resource testing via one-shot quantum blurring*, Theorem S1, Eqs. (S31)–(S34)).

The structure is indexed by the dimension `d = dim(AB)`: the constants `K`
(`K_d`) and `Cd` (the constant hidden in `O_d(√j)`) depend only on `d`, and the
statements quantify over every bipartite system of that dimension. -/
structure GLSmoothingEstimate (d : ℕ) where
  /-- A dimension-dependent constant at the fixed tolerance `etaOf d`. -/
  K : ℝ
  hK_nonneg : 0 ≤ K
  /-- A permissible loss in the comparison with hypothesis testing. -/
  Cd : ℝ
  hCd_nonneg : 0 ≤ Cd
  /-- Grinko–Lami Eq. (S34) with the maximally mixed free state (line 972):
  the first inequality of Eq. `sm:eq:smoothing-gap`. -/
  eqS34 : ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)), dimAB a b = d → ∀ j : ℕ, smoothingThreshold d ≤ j →
      smoothingExponent a b ρ j (Real.sqrt (2 * etaOf d)) ≤
        smoothingExponent a b ρ j (Real.sqrt (1 - etaOf d)) +
          K * Real.sqrt ((j : ℝ) * Real.logb 2 (1 / etaOf d)) +
          Real.logb 2 (1 / (1 - 2 * etaOf d))
  /-- The consequence of (S33) used in `sm:eq:smoothing-gap`. This drops the
  nonnegative logarithmic term from the left of the original inequality. -/
  eqS33 : ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)), dimAB a b = d → ∀ j : ℕ, smoothingThreshold d ≤ j →
      smoothingExponent a b ρ j (Real.sqrt (1 - etaOf d)) ≤
        -Real.logb 2 (dualTestingValue a b ρ j (etaOf d)) + Cd * Real.sqrt (j : ℝ)

/-- **Minimax identification** (lines 957–960): the minimax theorem for the
bilinear payoff `Tr(τ T)` on the two compact convex sets of Eq. `sm:eq:testing`
identifies `H_j(a)` with the hypothesis-testing divergence to `S_j`. -/
structure MinimaxIdentification (a b : Type) [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ : State (Prod a b)) : Prop where
  eq : ∀ (j : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
    testingValue a b ρ j ε = dualTestingValue a b ρ j ε

/-! ### The exported theorem -/

/-- **Lemma `sm:lem:centre` (Fixed tolerances), lines 945–948.**

For every fixed bipartite state `ρ` there is a constant `C_ρ` such that
`H_j(1/2) - H_j(1/4) ≤ C_ρ √j` for all `j ≥ 1`.

`fixedTolerances_unconditional` in `ThresholdConverse` supplies
the two estimates proved in `IIDBlurring` and `Minimax`. -/
theorem fixedTolerances (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hGL : GLSmoothingEstimate (dimAB a b))
    (hMM : MinimaxIdentification a b ρ) :
    ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
      testingExponent a b ρ j (1 / 2) - testingExponent a b ρ j (1 / 4) ≤
        C * Real.sqrt (j : ℝ) := by
  have ha : Nonempty a := Nonempty.map Prod.fst (State.nonempty ρ)
  have hb : Nonempty b := Nonempty.map Prod.snd (State.nonempty ρ)
  let d := dimAB a b
  by_cases hd1 : d = 1
  · -- `d = 1`: the finite-`j` bound covers every `j` (lines 984–986)
    refine ⟨1, fun j hj => ?_⟩
    have hhalf := testingExponent_half_le a b ρ j
    have hdlog : Real.logb 2 (dimAB a b : ℝ) = 0 := by
      change Real.logb 2 (d : ℝ) = 0
      rw [hd1, Nat.cast_one, Real.logb_one]
    have hnonneg := testingExponent_nonneg a b ρ j (ε := 1 / 4) (by norm_num)
    have hsqrt : 1 ≤ Real.sqrt (j : ℝ) := by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      calc (1 : ℝ) = Real.sqrt 1 := by norm_num
        _ ≤ Real.sqrt (j : ℝ) := Real.sqrt_le_sqrt hj1
    change testingExponent a b ρ j (1 / 2) - testingExponent a b ρ j (1 / 4) ≤
      1 * Real.sqrt (j : ℝ)
    rw [hdlog] at hhalf
    linarith [hhalf, hnonneg, hsqrt]
  · have hd_pos : 0 < d := Nat.mul_pos (Fintype.card_pos_iff.mpr ha) (Fintype.card_pos_iff.mpr hb)
    have hd2 : 2 ≤ d := by omega
    let η : ℝ := etaOf d
    have hη0 : 0 ≤ η := (etaOf_pos d).le
    have hη32 : η ≤ 1 / 32 := etaOf_le_inv32 hd2
    have hηpos : 0 < η := etaOf_pos d
    have hη1 : η < 1 := by linarith
    let L : ℝ := (((d ^ 2 + 2) ^ 2 : ℕ) : ℝ)
    have hL : Real.logb 2 (1 / η) = L := logb_one_div_etaOf d
    have hlog0 : 0 ≤ Real.logb 2 (1 / (1 - 2 * η)) := by
      have h1 : 0 < 1 - 2 * η := by linarith
      have h2 : 1 ≤ 1 / (1 - 2 * η) := one_le_one_div h1 (by linarith)
      exact Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h2
    have hdlog0 : 0 ≤ Real.logb 2 (d : ℝ) := by
      refine Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) ?_
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      exact this
    let Cbig : ℝ := hGL.K * Real.sqrt L + hGL.Cd + Real.logb 2 (1 / (1 - 2 * η)) + 2
    let Csmall : ℝ := (smoothingThreshold d : ℝ) * Real.logb 2 (d : ℝ) + 1
    have hCsmall : 0 ≤ Csmall :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) hdlog0) zero_le_one
    refine ⟨max Cbig Csmall, fun j hj => ?_⟩
    have hsqrt : 1 ≤ Real.sqrt (j : ℝ) := by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      calc (1 : ℝ) = Real.sqrt 1 := by norm_num
        _ ≤ Real.sqrt (j : ℝ) := Real.sqrt_le_sqrt hj1
    by_cases hj0 : smoothingThreshold d ≤ j
    · -- the range `j ≥ 240 log(1/η)` covered by Eq. `sm:eq:smoothing-gap`
      have hfeas := smoothingExponent_feasible a b ρ j (Real.sqrt_nonneg (2 * η))
      have hchain := testingExponent_half_le_smoothingExponent_add_two a b ρ j hη0 hη32 hfeas
      have hS34 := hGL.eqS34 a b ρ rfl j hj0
      have hS33 := hGL.eqS33 a b ρ rfl j hj0
      have hMMeq := hMM.eq j η hηpos hη1
      have hmono : testingExponent a b ρ j η ≤ testingExponent a b ρ j (1 / 4) :=
        testingExponent_mono a b ρ j (by linarith) hη0 (by norm_num)
      have hdual : -Real.logb 2 (dualTestingValue a b ρ j η) = testingExponent a b ρ j η := by
        unfold testingExponent
        rw [hMMeq]
      have hKsqrt : hGL.K * Real.sqrt ((j : ℝ) * Real.logb 2 (1 / η)) =
          (hGL.K * Real.sqrt L) * Real.sqrt (j : ℝ) := by
        rw [hL, Real.sqrt_mul (Nat.cast_nonneg j) L]
        ring
      have hstep : testingExponent a b ρ j (1 / 2) ≤
          testingExponent a b ρ j η + hGL.Cd * Real.sqrt (j : ℝ) +
            (hGL.K * Real.sqrt L) * Real.sqrt (j : ℝ) +
            Real.logb 2 (1 / (1 - 2 * η)) + 2 := by
        linarith [hchain, hS34, hS33, hdual, hKsqrt]
      have hconst : Real.logb 2 (1 / (1 - 2 * η)) + 2 ≤
          (Real.logb 2 (1 / (1 - 2 * η)) + 2) * Real.sqrt (j : ℝ) := by
        have hnn : 0 ≤ Real.logb 2 (1 / (1 - 2 * η)) + 2 := by linarith
        nlinarith [hsqrt]
      have hCbig : Cbig * Real.sqrt (j : ℝ) =
          (hGL.K * Real.sqrt L) * Real.sqrt (j : ℝ) + hGL.Cd * Real.sqrt (j : ℝ) +
            (Real.logb 2 (1 / (1 - 2 * η)) + 2) * Real.sqrt (j : ℝ) := by
        dsimp only [Cbig]
        ring
      have hH : testingExponent a b ρ j (1 / 2) - testingExponent a b ρ j (1 / 4) ≤
          Cbig * Real.sqrt (j : ℝ) := by
        linarith [hstep, hmono, hconst, hCbig]
      have hmax : Cbig ≤ max Cbig Csmall := le_max_left Cbig Csmall
      have hmul : Cbig * Real.sqrt (j : ℝ) ≤ max Cbig Csmall * Real.sqrt (j : ℝ) :=
        mul_le_mul_of_nonneg_right hmax (Real.sqrt_nonneg _)
      linarith
    · -- the finitely many smaller `j`, covered by `H_j(1/2) ≤ j log d + 1`
      have hjlt : j < smoothingThreshold d := by omega
      have hhalf := testingExponent_half_le a b ρ j
      have hnonneg := testingExponent_nonneg a b ρ j (ε := 1 / 4) (by norm_num)
      have hle : (j : ℝ) * Real.logb 2 (d : ℝ) ≤
          (smoothingThreshold d : ℝ) * Real.logb 2 (d : ℝ) := by
        have hj' : (j : ℝ) ≤ (smoothingThreshold d : ℝ) := by exact_mod_cast hjlt.le
        exact mul_le_mul_of_nonneg_right hj' hdlog0
      have hconst : Csmall ≤ Csmall * Real.sqrt (j : ℝ) := by nlinarith [hCsmall, hsqrt]
      have hsmall : testingExponent a b ρ j (1 / 2) - testingExponent a b ρ j (1 / 4) ≤
          Csmall * Real.sqrt (j : ℝ) := by
        linarith [hhalf, hnonneg, hle, hconst]
      have hmax : Csmall ≤ max Cbig Csmall := le_max_right Cbig Csmall
      have hmul : Csmall * Real.sqrt (j : ℝ) ≤ max Cbig Csmall * Real.sqrt (j : ℝ) :=
        mul_le_mul_of_nonneg_right hmax (Real.sqrt_nonneg _)
      linarith

end

end Decoupling.Converse
