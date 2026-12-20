import Decoupling.LOCC.Operational
import Decoupling.LOCC.Preparation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.Real

/-!
# Operational entanglement cost of bipartite states

This module defines state preparation by adaptive multi-round LOCC with a
deterministic physical qubit Bell-pair cap, using the same protocol semantics
as `Decoupling.LOCC.Operational`.  A protocol with budget `b` has type
`MultiRoundLOCC (a × BellHalf b) (b × BellHalf b) a b`; the budget is enforced
by the physical input resource appended by `effectiveChannel`, not by a
numerical path label or by postselection.

There is no reference system in state preparation.  For a target state `ρ` on
`a × b`, the error of a protocol `P` at an input state `σ` is the full
trace-norm distance `‖(effectiveChannel b P)(σ) - ρ‖₁`.  Since a preparation
protocol receives an arbitrary input register in this semantics, we take the
worst case over all input states:
`preparationError b P ρ = sSup_σ preparationErrorAt b P ρ σ`.
This is reference-free: it never uses `canonicalPurificationError` or an
extension error set.  The infimum over protocols gives
`operationalPreparationError`.

The IID preparation error on `A^n B^n` is `iidOperationalPreparationError`.
Asymptotic entanglement cost is the infimum over achievable Bell-pair rates
with vanishing preparation error.  The rate condition is the usual eventual
bound `b n ≤ r n`; the infimum over such `r` equals the infimum over
`limsup_n b n / n`.  The rate set is a subset of `ℝ≥0∞`, so an empty rate set
(or the absence of any finite achievable rate) yields `⊤`.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology

open Filter QIT

namespace Decoupling.LOCC

noncomputable section

/-! ## Preparation error at a fixed budget -/

/-- Full trace-norm preparation error of one adaptive LOCC protocol at one
input state.  There is no reference extension. -/
def preparationErrorAt {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ σ : State (Prod a b)) : ℝ :=
  traceNorm (((effectiveChannel budget P).applyState σ).matrix - ρ.matrix)

/-- The set of preparation errors of a fixed protocol as the input varies. -/
def preparationErrorSetAt {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) : Set ℝ :=
  {e | ∃ σ : State (Prod a b), e = preparationErrorAt budget P ρ σ}

/-- Worst-case reference-free preparation error of a fixed protocol. -/
def preparationError {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) : ℝ :=
  sSup (preparationErrorSetAt budget P ρ)

/-- The preparation error at a fixed input is nonnegative. -/
theorem preparationErrorAt_nonneg {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ σ : State (Prod a b)) : 0 ≤ preparationErrorAt budget P ρ σ := by
  unfold preparationErrorAt
  exact traceNorm_nonneg _

/-- The full trace-norm preparation error at a fixed input is at most two. -/
theorem preparationErrorAt_le_two {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ σ : State (Prod a b)) : preparationErrorAt budget P ρ σ ≤ 2 := by
  have h := State.traceNormDistance_le_two ((effectiveChannel budget P).applyState σ) ρ
  simpa [preparationErrorAt, State.traceNormDistance, QIT.traceNormDistance] using h

theorem preparationErrorSetAt_bddAbove {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) :
    BddAbove (preparationErrorSetAt budget P ρ) := by
  refine ⟨2, ?_⟩
  rintro e ⟨σ, rfl⟩
  exact preparationErrorAt_le_two budget P ρ σ

/-- Every fixed-input error is bounded by the worst-case preparation error. -/
theorem preparationErrorAt_le_preparationError {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ σ : State (Prod a b)) :
    preparationErrorAt budget P ρ σ ≤ preparationError budget P ρ := by
  unfold preparationError
  exact le_csSup (preparationErrorSetAt_bddAbove budget P ρ) ⟨σ, rfl⟩

/-- The worst-case preparation error is nonnegative. -/
theorem preparationError_nonneg {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) : 0 ≤ preparationError budget P ρ := by
  unfold preparationError
  by_cases h : (preparationErrorSetAt budget P ρ).Nonempty
  · obtain ⟨e, he⟩ := h
    rcases he with ⟨σ, rfl⟩
    exact (preparationErrorAt_nonneg budget P ρ σ).trans
      (le_csSup (preparationErrorSetAt_bddAbove budget P ρ) ⟨σ, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]

/-- A uniform upper bound on all fixed-input errors bounds the worst case. -/
theorem preparationError_le_of_forall {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ σ : State (Prod a b), preparationErrorAt budget P ρ σ ≤ e) :
    preparationError budget P ρ ≤ e := by
  unfold preparationError
  by_cases hne : (preparationErrorSetAt budget P ρ).Nonempty
  · apply csSup_le hne
    rintro x ⟨σ, rfl⟩
    exact h σ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact he

/-- The worst-case preparation error is at most two. -/
theorem preparationError_le_two {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) : preparationError budget P ρ ≤ 2 := by
  exact preparationError_le_of_forall (e := 2) budget P ρ (by norm_num)
    (fun σ => preparationErrorAt_le_two budget P ρ σ)

/-- If all input states produce the same error value, the worst case equals it. -/
theorem preparationError_eq_of_forall_eq {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) (σ₀ : State (Prod a b)) {e : ℝ}
    (h : ∀ σ : State (Prod a b), preparationErrorAt budget P ρ σ = e) :
    preparationError budget P ρ = e := by
  have he0 : 0 ≤ e := by
    rw [← h σ₀]
    exact preparationErrorAt_nonneg budget P ρ σ₀
  apply le_antisymm
  · apply preparationError_le_of_forall budget P ρ he0
    intro σ
    exact le_of_eq (h σ)
  · rw [← h σ₀]
    exact preparationErrorAt_le_preparationError budget P ρ σ₀

/-- An effective replacer channel has zero worst-case preparation error for
its target state. -/
theorem preparationError_eq_zero_of_effectiveChannel_eq_replacer
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) (hP : effectiveChannel budget P = Channel.replacer ρ) :
    preparationError budget P ρ = 0 := by
  apply le_antisymm
  · apply preparationError_le_of_forall (e := 0) budget P ρ (by norm_num)
    intro σ
    unfold preparationErrorAt
    rw [hP, Channel.replacer_applyState]
    simp
  · exact preparationError_nonneg budget P ρ

/-! ## Operational optimal preparation error -/

/-- Errors of all adaptive multi-round LOCC preparation protocols with the
given deterministic physical Bell-pair cap. -/
def preparationErrorSet {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (ρ : State (Prod a b)) : Set ℝ :=
  {e | ∃ P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b,
    e = preparationError budget P ρ}

theorem preparationErrorSet_nonempty {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (ρ : State (Prod a b)) :
    (preparationErrorSet (a := a) (b := b) budget ρ).Nonempty := by
  exact ⟨preparationError budget (identityProtocol budget) ρ,
    ⟨identityProtocol budget, rfl⟩⟩

theorem preparationErrorSet_bddBelow {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (ρ : State (Prod a b)) :
    BddBelow (preparationErrorSet (a := a) (b := b) budget ρ) := by
  refine ⟨0, ?_⟩
  intro e he
  rcases he with ⟨P, rfl⟩
  exact preparationError_nonneg budget P ρ

/-- Optimal reference-free preparation error at a fixed deterministic Bell cap. -/
def operationalPreparationError {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (ρ : State (Prod a b)) : ℝ :=
  sInf (preparationErrorSet budget ρ)

theorem operationalPreparationError_nonneg {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (ρ : State (Prod a b)) :
    0 ≤ operationalPreparationError budget ρ := by
  apply le_csInf (preparationErrorSet_nonempty budget ρ)
  intro e he
  rcases he with ⟨P, rfl⟩
  exact preparationError_nonneg budget P ρ

theorem operationalPreparationError_le_preparationError
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) :
    operationalPreparationError budget ρ ≤ preparationError budget P ρ := by
  exact csInf_le (preparationErrorSet_bddBelow budget ρ) ⟨P, rfl⟩

theorem le_operationalPreparationError {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (ρ : State (Prod a b)) {e : ℝ}
    (h : ∀ P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b,
      e ≤ preparationError budget P ρ) :
    e ≤ operationalPreparationError budget ρ := by
  apply le_csInf (preparationErrorSet_nonempty budget ρ)
  intro x hx
  rcases hx with ⟨P, rfl⟩
  exact h P

theorem operationalPreparationError_le_two {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (ρ : State (Prod a b)) :
    operationalPreparationError budget ρ ≤ 2 := by
  exact (operationalPreparationError_le_preparationError budget (identityProtocol budget) ρ).trans
    (preparationError_le_two budget (identityProtocol budget) ρ)

/-- An exact product preparation protocol has zero optimal preparation error
with zero Bell budget. -/
theorem operationalPreparationError_product_zero {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (σ : State a) (ξ : State b) :
    operationalPreparationError 0 (σ.prod ξ) = 0 := by
  apply le_antisymm
  · have hzero : preparationError 0
        (productPreparationProtocol 0 σ ξ) (σ.prod ξ) = 0 :=
      preparationError_eq_zero_of_effectiveChannel_eq_replacer 0
        (productPreparationProtocol 0 σ ξ) (σ.prod ξ)
        (productPreparationProtocol_effectiveChannel 0 σ ξ)
    rw [← hzero]
    exact operationalPreparationError_le_preparationError 0
      (productPreparationProtocol 0 σ ξ) (σ.prod ξ)
  · exact operationalPreparationError_nonneg 0 (σ.prod ξ)

/-! ## IID preparation error -/

/-- The preparation error on `A^n B^n` for the IID target `ρ^⊗n`. -/
def iidPreparationErrorAt {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n budget : ℕ) (ρ : State (Prod a b))
    (P : MultiRoundLOCC
      (Prod (TensorPower a n) (BellHalf budget))
      (Prod (TensorPower b n) (BellHalf budget))
      (TensorPower a n) (TensorPower b n))
    (σ : State (Prod (TensorPower a n) (TensorPower b n))) : ℝ :=
  preparationErrorAt budget P (ρ.tensorPowerBipartite n) σ

/-- The optimal IID preparation error with a deterministic Bell-pair cap. -/
def iidOperationalPreparationError {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n budget : ℕ) (ρ : State (Prod a b)) : ℝ :=
  operationalPreparationError (a := TensorPower a n) (b := TensorPower b n)
    budget (ρ.tensorPowerBipartite n)

theorem iidOperationalPreparationError_nonneg {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n budget : ℕ) (ρ : State (Prod a b)) :
    0 ≤ iidOperationalPreparationError n budget ρ :=
  operationalPreparationError_nonneg budget (ρ.tensorPowerBipartite n)

theorem iidOperationalPreparationError_le_two {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n budget : ℕ) (ρ : State (Prod a b)) :
    iidOperationalPreparationError n budget ρ ≤ 2 :=
  operationalPreparationError_le_two budget (ρ.tensorPowerBipartite n)

/-! ## Asymptotic entanglement cost -/

/-- A rate `r` is achievable if some sequence of adaptive multi-round LOCC
protocols prepares `ρ^⊗n` with error tending to zero, with Bell budgets
eventually bounded by `r * n`. -/
def achievablePrepRate {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (r : ℝ≥0∞) : Prop :=
  ∃ (budget : ℕ → ℕ)
    (P : ∀ n : ℕ, MultiRoundLOCC
      (Prod (TensorPower a n) (BellHalf (budget n)))
      (Prod (TensorPower b n) (BellHalf (budget n)))
      (TensorPower a n) (TensorPower b n)),
    Tendsto (fun n : ℕ =>
        preparationError (budget n) (P n) (ρ.tensorPowerBipartite n))
      atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, (budget n : ℝ≥0∞) ≤ r * (n : ℝ≥0∞)

/-- The asymptotic entanglement cost: infimum of achievable rates.  The empty
rate set has infimum `⊤` in `ℝ≥0∞`. -/
def entanglementCost {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | achievablePrepRate ρ r}

/-- Unfolding lemma for the entanglement cost. -/
theorem entanglementCost_eq_sInf {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) :
    entanglementCost ρ = sInf {r : ℝ≥0∞ | achievablePrepRate ρ r} := rfl

/-- Increasing an achievable rate preserves achievability. -/
theorem achievablePrepRate_mono {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {r r' : ℝ≥0∞}
    (hrr' : r ≤ r') (h : achievablePrepRate ρ r) : achievablePrepRate ρ r' := by
  rcases h with ⟨budget, P, herr, hrate⟩
  refine ⟨budget, P, herr, ?_⟩
  filter_upwards [hrate] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_right hrr' zero_le)

/-- Any achievable rate is an upper bound on the entanglement cost. -/
theorem entanglementCost_le_of_achievablePrepRate {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {r : ℝ≥0∞}
    (h : achievablePrepRate ρ r) : entanglementCost ρ ≤ r := by
  unfold entanglementCost
  exact sInf_le (show r ∈ {r : ℝ≥0∞ | achievablePrepRate ρ r} from h)

/-- The entanglement cost is the least achievable rate. -/
theorem le_entanglementCost {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {q : ℝ≥0∞}
    (h : ∀ r : ℝ≥0∞, achievablePrepRate ρ r → q ≤ r) :
    q ≤ entanglementCost ρ := by
  unfold entanglementCost
  exact le_sInf (fun r hr => h r hr)

/-- A concrete protocol sequence with a rate bound witnesses an upper bound on
the entanglement cost. -/
theorem entanglementCost_le_of_protocols {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {budget : ℕ → ℕ}
    {P : ∀ n : ℕ, MultiRoundLOCC
      (Prod (TensorPower a n) (BellHalf (budget n)))
      (Prod (TensorPower b n) (BellHalf (budget n)))
      (TensorPower a n) (TensorPower b n)}
    (herr : Tendsto (fun n : ℕ =>
      preparationError (budget n) (P n) (ρ.tensorPowerBipartite n)) atTop (𝓝 0))
    {r : ℝ≥0∞}
    (hrate : ∀ᶠ n : ℕ in atTop, (budget n : ℝ≥0∞) ≤ r * (n : ℝ≥0∞)) :
    entanglementCost ρ ≤ r :=
  entanglementCost_le_of_achievablePrepRate ⟨budget, P, herr, hrate⟩

/-- Real-valued budget bound version: eventual `budget n ≤ r n` with `r ≥ 0`
gives cost at most `ofReal r`. -/
theorem entanglementCost_le_of_protocols_ofReal {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {budget : ℕ → ℕ}
    {P : ∀ n : ℕ, MultiRoundLOCC
      (Prod (TensorPower a n) (BellHalf (budget n)))
      (Prod (TensorPower b n) (BellHalf (budget n)))
      (TensorPower a n) (TensorPower b n)}
    (herr : Tendsto (fun n : ℕ =>
      preparationError (budget n) (P n) (ρ.tensorPowerBipartite n)) atTop (𝓝 0))
    {r : ℝ} (hr0 : 0 ≤ r)
    (hrate : ∀ᶠ n : ℕ in atTop, (budget n : ℝ) ≤ r * (n : ℝ)) :
    entanglementCost ρ ≤ ENNReal.ofReal r := by
  apply entanglementCost_le_of_protocols herr
  filter_upwards [hrate] with n hn
  have hle : ENNReal.ofReal (budget n : ℝ) ≤ ENNReal.ofReal (r * (n : ℝ)) :=
    ENNReal.ofReal_le_ofReal hn
  have hleft : ENNReal.ofReal (budget n : ℝ) = (budget n : ℝ≥0∞) :=
    ENNReal.ofReal_natCast (budget n)
  have hright : ENNReal.ofReal (r * (n : ℝ)) = ENNReal.ofReal r * (n : ℝ≥0∞) := by
    rw [ENNReal.ofReal_mul hr0, ENNReal.ofReal_natCast]
  rwa [hleft, hright] at hle

/-- The entanglement cost is nonnegative. -/
theorem entanglementCost_nonneg {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) :
    0 ≤ entanglementCost ρ := zero_le

/-- The entanglement cost is at most infinity. -/
theorem entanglementCost_le_top {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) :
    entanglementCost ρ ≤ ⊤ := le_top

/-- If no finite rate is achievable, the cost is infinite. -/
theorem entanglementCost_eq_top_of_forall_not_achievable {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)}
    (h : ∀ r : ℝ≥0∞, r ≠ ⊤ → ¬ achievablePrepRate ρ r) :
    entanglementCost ρ = ⊤ := by
  have hsub : {r : ℝ≥0∞ | achievablePrepRate ρ r} ⊆ {⊤} := by
    intro r hr
    by_cases hrt : r = ⊤
    · exact Set.mem_singleton_iff.mpr hrt
    · exact absurd hr (h r hrt)
  apply le_antisymm le_top
  unfold entanglementCost
  apply le_sInf
  intro r hr
  have hr_top : r = ⊤ := (Set.mem_singleton_iff).mp (hsub hr)
  rw [hr_top]

/-- A zero-cost achievable sequence forces zero entanglement cost. -/
theorem entanglementCost_eq_zero_of_achievablePrepRate_zero {a b : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] {ρ : State (Prod a b)}
    (h : achievablePrepRate ρ 0) : entanglementCost ρ = 0 := by
  apply le_antisymm
  · exact entanglementCost_le_of_achievablePrepRate h
  · exact entanglementCost_nonneg ρ

end

end Decoupling.LOCC
