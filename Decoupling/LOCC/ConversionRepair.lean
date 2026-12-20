import Decoupling.LOCC.ConversionRates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

/-!
# The repair lemma interface and its cost arithmetic

This module records the fixed-length conversion guarantee of Schmitt–Sutter
(Lemma 2.1, Eqs. (9)–(11), arXiv:2610.35722) as the explicit named hypothesis
`SchmittSutterLemma21`, specialized to the parameters of Lemma
`sm:lem:repair`.  It proves the purely analytic pieces of the repair lemma
that do not depend on the internal construction of the Schmitt–Sutter
channels:

* the block size `a_M = ⌈M^{2/3}⌉` satisfies `a_M / M → 0`;
* the added teleportation cost `(2 a_M + 1) L` with fixed `L` is `o(M)`, so
  that a cost `k_M = M κ + o(M)` remains `M κ + o(M)` after adding it;
* the error-propagation inequality: for any family of channels `𝒜_M`, an
  `o(1)` conversion guarantee on the product input `μ^{⊗M}` implies
  `‖𝒜_M(ν) − σ^{⊗M}‖₁ ≤ ‖ν − μ^{⊗M}‖₁ + o(1)` uniformly in `ν`.

The construction of the appended/removed copies and the exact
`(2 a_M + 1) ⌈log d⌉` teleportation protocol are not carried out here.
In particular, the interface predicate `SmLemRepairStatement` below is only a
channel-level weakening: it does not impose the LOCC/budget coupling of the
channels `A_M` to the scalar sequence `k_M`, so as a proposition it is
trivially satisfiable and is not a formalization of Lemma `sm:lem:repair`
itself. The uniform input error bound is supplied separately by
`repair_error_bound_of_channels` / `repair_error_eventually_le`.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology

open Filter QIT

namespace Decoupling.LOCC

noncomputable section

/-- The block size `a_M = ⌈M^{2/3}⌉` of Lemma `sm:lem:repair`. -/
def repairBlockSize (M : ℕ) : ℕ :=
  Nat.ceil ((M : ℝ) ^ ((2 : ℝ) / 3))

/-- The Schmitt–Sutter fixed-length conversion guarantee (Lemma 2.1,
Eqs. (9)–(11)), specialized to fixed `μ, σ` and cost slope `κ`.  It asserts
the existence of LOCC protocols `𝒫_M` converting
`μ^{⊗(M + a_M + 1)} ⊗ Φ₂^{⊗k_M}` to `σ^{⊗(M − a_M)}` up to error `o(1)`,
where `a_M = ⌈M^{2/3}⌉` and `k_M = M κ + o(M)`. -/
def SchmittSutterLemma21 {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (μ σ : State (Prod c d)) (κ : ℝ) : Prop :=
  ∃ (k : ℕ → ℕ)
    (P : ∀ M : ℕ, MultiRoundLOCC
      (Prod (TensorPower c (M + repairBlockSize M + 1)) (BellHalf (k M)))
      (Prod (TensorPower d (M + repairBlockSize M + 1)) (BellHalf (k M)))
      (TensorPower c (M - repairBlockSize M))
      (TensorPower d (M - repairBlockSize M))),
    Tendsto (fun M : ℕ => ((k M : ℝ) - (M : ℝ) * κ) / (M : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun M : ℕ =>
      traceNorm
        (((protocolEffectiveChannel (k M) (P M)).applyState
            (μ.tensorPowerBipartite (M + repairBlockSize M + 1))).matrix -
          (σ.tensorPowerBipartite (M - repairBlockSize M)).matrix))
      atTop (𝓝 0)

/-- The scalar rate arithmetic of Eq. `sm:eq:repair`: adding a fixed multiple
of `a_M` to a cost `k_M = M κ + o(M)` preserves the slope `κ`. -/
theorem repair_cost_remainder
    {k a : ℕ → ℕ} {κ c : ℝ}
    (hk : Tendsto (fun M : ℕ => ((k M : ℝ) - (M : ℝ) * κ) / (M : ℝ))
      atTop (𝓝 0))
    (ha : Tendsto (fun M : ℕ => (a M : ℝ) / (M : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ =>
      (((k M : ℝ) + (2 * (a M : ℝ) + 1) * c - (M : ℝ) * κ) / (M : ℝ)))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun M : ℕ => ((M : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlin : Tendsto (fun M : ℕ =>
      ((k M : ℝ) - (M : ℝ) * κ) / (M : ℝ) +
        2 * c * ((a M : ℝ) / (M : ℝ)) + c * ((M : ℝ))⁻¹)
      atTop (𝓝 0) := by
    have h1 := hk.add (ha.const_mul (2 * c))
    have h2 := h1.add (hinv.const_mul c)
    simpa [zero_add] using h2
  apply hlin.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
  have hM0 : (M : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : M ≠ 0)
  field_simp [hM0]
  ring

/-- The block size `a_M / M → 0`. -/
theorem repairBlockSize_ratio_tendsto_zero :
    Tendsto (fun M : ℕ => (repairBlockSize M : ℝ) / (M : ℝ)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun M : ℕ => (M : ℝ) ^ ((-1 : ℝ) / 3))
      atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (y := (1 : ℝ) / 3) (by norm_num)
    have hexp : (-((1 : ℝ) / 3)) = ((-1 : ℝ) / 3) := by norm_num
    simp only [hexp] at h
    have h2 := h.comp tendsto_natCast_atTop_atTop
    convert h2 using 1
    ext M
    rfl
  have hinv : Tendsto (fun M : ℕ => ((M : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hupper := hpow.add hinv
  have hupper' : Tendsto (fun M : ℕ =>
      (M : ℝ) ^ ((-1 : ℝ) / 3) + ((M : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa [zero_add] using hupper
  refine squeeze_zero' ?_ ?_ hupper'
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    have hx : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hceil : (repairBlockSize M : ℝ) <
        (M : ℝ) ^ ((2 : ℝ) / 3) + 1 := by
      unfold repairBlockSize
      have hmem : (0 : ℝ) ≤ (M : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_nonneg hx.le _
      exact Nat.ceil_lt_add_one hmem
    have hle : (repairBlockSize M : ℝ) ≤
        (M : ℝ) ^ ((2 : ℝ) / 3) + 1 := hceil.le
    have hdiv : (repairBlockSize M : ℝ) / (M : ℝ) ≤
        (((M : ℝ) ^ ((2 : ℝ) / 3) + 1) / (M : ℝ)) := by
      exact div_le_div_of_nonneg_right hle hx.le
    refine hdiv.trans ?_
    have hterm : (M : ℝ) ^ ((2 : ℝ) / 3) / (M : ℝ) =
        (M : ℝ) ^ ((-1 : ℝ) / 3) := by
      calc
        (M : ℝ) ^ ((2 : ℝ) / 3) / (M : ℝ)
            = (M : ℝ) ^ ((2 : ℝ) / 3) / (M : ℝ) ^ (1 : ℝ) := by
                rw [Real.rpow_one]
        _ = (M : ℝ) ^ ((2 : ℝ) / 3 - 1) := (Real.rpow_sub hx _ _).symm
        _ = (M : ℝ) ^ ((-1 : ℝ) / 3) := by norm_num
    rw [add_div, hterm, one_div]

/-- The cost arithmetic of Eq. `sm:eq:repair` specialized to `a_M = ⌈M^{2/3}⌉`. -/
theorem repair_cost_rem_ceiling
    {k : ℕ → ℕ} {κ c : ℝ}
    (hk : Tendsto (fun M : ℕ => ((k M : ℝ) - (M : ℝ) * κ) / (M : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun M : ℕ =>
      (((k M : ℝ) + (2 * (repairBlockSize M : ℝ) + 1) * c -
        (M : ℝ) * κ) / (M : ℝ)))
      atTop (𝓝 0) :=
  repair_cost_remainder hk repairBlockSize_ratio_tendsto_zero

/-- A channel contracts the trace-norm distance of states. -/
private lemma repair_state_traceNormDistance_applyState_le
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Φ : Channel α β) (ρ σ : State α) :
    (Φ.applyState ρ).traceNormDistance (Φ.applyState σ) ≤ ρ.traceNormDistance σ := by
  have h := Channel.normalizedTraceDistance_applyState_le Φ ρ σ
  have h1 : (Φ.applyState ρ).normalizedTraceDistance (Φ.applyState σ) =
      (1 / 2 : ℝ) * (Φ.applyState ρ).traceNormDistance (Φ.applyState σ) := rfl
  have h2 : ρ.normalizedTraceDistance σ = (1 / 2 : ℝ) * ρ.traceNormDistance σ := rfl
  linarith

/-- Error propagation for the repair step: if a channel family maps the ideal
product input `μ^{⊗M}` to within `o(1)` of `σ^{⊗M}`, then its output on any
`ν` is within `‖ν − μ^{⊗M}‖₁ + o(1)` of `σ^{⊗M}`, independently of `ν`. -/
theorem repair_error_bound_of_channels
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : ℕ → Channel α β) (μ ν : ℕ → State α) (target : ℕ → State β) :
    ∀ M : ℕ,
      ((A M).applyState (ν M)).traceNormDistance (target M) ≤
        (ν M).traceNormDistance (μ M) +
          ((A M).applyState (μ M)).traceNormDistance (target M) := by
  intro M
  have htri : ((A M).applyState (ν M)).traceNormDistance (target M) ≤
      ((A M).applyState (ν M)).traceNormDistance ((A M).applyState (μ M)) +
        ((A M).applyState (μ M)).traceNormDistance (target M) := by
    have heq :
        ((A M).applyState (ν M)).matrix - (target M).matrix =
          (((A M).applyState (ν M)).matrix - ((A M).applyState (μ M)).matrix) +
            (((A M).applyState (μ M)).matrix - (target M).matrix) := by
      abel
    have h := traceNorm_add_le
      (((A M).applyState (ν M)).matrix - ((A M).applyState (μ M)).matrix)
      (((A M).applyState (μ M)).matrix - (target M).matrix)
    change traceNorm (((A M).applyState (ν M)).matrix - (target M).matrix) ≤
      traceNorm (((A M).applyState (ν M)).matrix - ((A M).applyState (μ M)).matrix) +
        traceNorm (((A M).applyState (μ M)).matrix - (target M).matrix)
    rw [heq]
    exact h
  have hcontr := repair_state_traceNormDistance_applyState_le (A M) (ν M) (μ M)
  exact htri.trans (add_le_add hcontr le_rfl)

/-- The uniform `o(1)` repair error guarantee: if the ideal-input error tends
to zero, then for every `ε > 0`, eventually every input `ν` satisfies
`‖𝒜_M(ν) − σ^{⊗M}‖₁ ≤ ‖ν − μ^{⊗M}‖₁ + ε`. -/
theorem repair_error_eventually_le
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : ℕ → Channel α β) (μ ν : ℕ → State α) (target : ℕ → State β)
    (hS : Tendsto (fun M : ℕ =>
      ((A M).applyState (μ M)).traceNormDistance (target M)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop,
      ((A M).applyState (ν M)).traceNormDistance (target M) ≤
        (ν M).traceNormDistance (μ M) + ε := by
  filter_upwards [hS.eventually (Iio_mem_nhds hε)] with M hM
  have hle := repair_error_bound_of_channels A μ ν target M
  linarith [le_of_lt hM]

/-- Channel-level weakening of the conclusion of Lemma `sm:lem:repair`,
recorded as an interface predicate (not proved in this module): for fixed
`μ, σ` there are scalars `k_M = M κ + o(M)` and channels `A_M` whose error on
the ideal product input `μ^{⊗M}` vanishes.  It deliberately omits the
LOCC/budget coupling of `A_M` to `k_M` (the open LOCC realization of the
appended copies, issue #30); consequently the predicate is trivially
satisfiable (e.g. by a channel preparing `σ^{⊗M}` and `k_M = ⌈Mκ⌉`) and must
not be read as a formalization of Lemma `sm:lem:repair` itself.  The uniform
input bound `‖A_M(ν) − σ^{⊗M}‖₁ ≤ ‖ν − μ^{⊗M}‖₁ + o(1)` is proved separately
from ideal-input convergence in `repair_error_bound_of_channels` /
`repair_error_eventually_le`. -/
def SmLemRepairStatement {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (μ σ : State (Prod c d)) (κ : ℝ) : Prop :=
  ∃ (k : ℕ → ℕ)
    (A : ∀ M : ℕ, Channel (Prod (TensorPower c M) (TensorPower d M))
      (Prod (TensorPower c M) (TensorPower d M))),
    Tendsto (fun M : ℕ => ((k M : ℝ) - (M : ℝ) * κ) / (M : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun M : ℕ =>
      ((A M).applyState (μ.tensorPowerBipartite M)).traceNormDistance
        (σ.tensorPowerBipartite M)) atTop (𝓝 0)

/-! ## From Schmitt–Sutter to the channel-level repair statement -/

/-- Reassociate `M` pairs followed by `s` extra pairs into `M + s` pairs. -/
def pairAppendEquiv (c d : Type) [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (M s : ℕ) :
    Prod (Prod (TensorPower c M) (TensorPower d M))
         (Prod (TensorPower c s) (TensorPower d s)) ≃
      Prod (TensorPower c (M + s)) (TensorPower d (M + s)) :=
  (catalystInputEquiv (TensorPower c M) (TensorPower d M)
      (TensorPower c s) (TensorPower d s)).trans
    (Equiv.prodCongr (TensorPower.takeDropEquiv c M s).symm
      (TensorPower.takeDropEquiv d M s).symm)

@[simp] theorem pairAppendEquiv_symm_apply
    (c d : Type) [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (M s : ℕ)
    (x : Prod (TensorPower c (M + s)) (TensorPower d (M + s))) :
    (pairAppendEquiv c d M s).symm x =
      (((TensorPower.takeDropEquiv c M s x.1).1,
          (TensorPower.takeDropEquiv d M s x.2).1),
        ((TensorPower.takeDropEquiv c M s x.1).2,
          (TensorPower.takeDropEquiv d M s x.2).2)) := by
  simp [pairAppendEquiv, catalystInputEquiv, Equiv.trans_apply, Equiv.prodCongr]

/-- Append a fixed `s`-pair state to an `M`-pair input (channel form). -/
def appendPairStateChannel {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (M s : ℕ)
    (ξ : State (Prod (TensorPower c s) (TensorPower d s))) :
    Channel (Prod (TensorPower c M) (TensorPower d M))
      (Prod (TensorPower c (M + s)) (TensorPower d (M + s))) :=
  (Channel.reindex (pairAppendEquiv c d M s)).comp
    (fqswAppendStateRight (α := Prod (TensorPower c M) (TensorPower d M)) ξ)

theorem appendPairStateChannel_applyState {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (M s : ℕ)
    (ξ : State (Prod (TensorPower c s) (TensorPower d s)))
    (ρ : State (Prod (TensorPower c M) (TensorPower d M))) :
    (appendPairStateChannel (c := c) (d := d) M s ξ).applyState ρ =
      (ρ.prod ξ).reindex (pairAppendEquiv c d M s) := by
  unfold appendPairStateChannel
  rw [Channel.applyState_comp, Channel.reindex_applyState,
    fqswAppendStateRight_applyState]

/-- The `(M + s)`-fold IID tensor power splits along `takeDropEquiv` into the
product of the first `M` copies and the last `s` copies. -/
theorem tensorPowerBipartite_prod_reindex_pairAppend
    {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (σ : State (Prod c d)) (M s : ℕ) :
    ((σ.tensorPowerBipartite M).prod (σ.tensorPowerBipartite s)).reindex
        (pairAppendEquiv c d M s) = σ.tensorPowerBipartite (M + s) := by
  apply State.ext
  ext x y
  have hx := Decoupling.Converse.tensorPowerBipartite_matrix_apply σ (M + s) x y
  rw [hx]
  unfold State.reindex State.prod
  simp only [Matrix.submatrix_apply, Matrix.kronecker, Matrix.kronecker_apply,
    pairAppendEquiv_symm_apply]
  rw [Decoupling.Converse.tensorPowerBipartite_matrix_apply σ M,
    Decoupling.Converse.tensorPowerBipartite_matrix_apply σ s]
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    have hf := Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_fst
      (α := c) M s x.1 j
    have hf' := Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_fst
      (α := c) M s y.1 j
    have hg := Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_fst
      (α := d) M s x.2 j
    have hg' := Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_fst
      (α := d) M s y.2 j
    rw [hf, hf', hg, hg']
  · apply Finset.prod_congr rfl
    intro j _
    have hf := Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_snd
      (α := c) M s x.1 j
    have hf' := Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_snd
      (α := c) M s y.1 j
    have hg := Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_snd
      (α := d) M s x.2 j
    have hg' := Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_snd
      (α := d) M s y.2 j
    rw [hf, hf', hg, hg']

/-- Reindex a pair state along an equality of copy counts. -/
def pairCastEquiv (c d : Type) [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {m n : ℕ} (h : m = n) :
    Prod (TensorPower c m) (TensorPower d m) ≃
      Prod (TensorPower c n) (TensorPower d n) := by
  subst h
  exact Equiv.refl _

/-- Reindexing a pair state along `pairCastEquiv` does not change its
interpretation as the same IID tensor power. -/
theorem tensorPowerBipartite_reindex_pairCastEquiv
    {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (σ : State (Prod c d)) {m n : ℕ} (h : m = n) :
    (σ.tensorPowerBipartite m).reindex (pairCastEquiv c d h) =
      σ.tensorPowerBipartite n := by
  subst h
  apply State.ext
  ext x y
  simp [pairCastEquiv, State.reindex]

/-- The block size `a_M = ⌈M^{2/3}⌉` never exceeds `M`. -/
theorem repairBlockSize_le_self (M : ℕ) : repairBlockSize M ≤ M := by
  unfold repairBlockSize
  rw [Nat.ceil_le]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hle : (M : ℝ) ^ ((2 : ℝ) / 3) ≤ (M : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    simpa [Real.rpow_one] using hle

/-- The fixed teleportation-cost bound `⌈log₂ d⌉` of Eq. `sm:eq:repair`,
where `d` is the smaller local dimension. -/
def repairTeleportationCost (c d : Type) [Fintype c] [Fintype d] : ℕ :=
  Nat.ceil (Real.logb 2 ((Nat.min (Fintype.card c) (Fintype.card d) : ℕ) : ℝ))

/-- Pre-processing channel of the repair construction: append `a_M + 1` fresh
copies of `μ` to the `M`-pair input. -/
private def repairPre {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (μ : State (Prod c d)) (M : ℕ) :
    Channel (Prod (TensorPower c M) (TensorPower d M))
      (Prod (TensorPower c (M + repairBlockSize M + 1))
        (TensorPower d (M + repairBlockSize M + 1))) :=
  appendPairStateChannel (c := c) (d := d) M (repairBlockSize M + 1)
    (μ.tensorPowerBipartite (repairBlockSize M + 1))

/-- Post-processing channel of the repair construction: append `a_M` copies
of `σ` to the `(M − a_M)`-pair output and reindex to `M` pairs. -/
private def repairPost {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (σ : State (Prod c d)) (M : ℕ) :
    Channel (Prod (TensorPower c (M - repairBlockSize M))
        (TensorPower d (M - repairBlockSize M)))
      (Prod (TensorPower c M) (TensorPower d M)) :=
  let hcast : (M - repairBlockSize M) + repairBlockSize M = M :=
    Nat.sub_add_cancel (repairBlockSize_le_self M)
  (Channel.reindex (pairCastEquiv c d hcast)).comp
    (appendPairStateChannel (c := c) (d := d) (M - repairBlockSize M)
      (repairBlockSize M) (σ.tensorPowerBipartite (repairBlockSize M)))

private lemma repairPre_apply_ideal
    {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (μ : State (Prod c d)) (M : ℕ) :
    (repairPre μ M).applyState (μ.tensorPowerBipartite M) =
      μ.tensorPowerBipartite (M + repairBlockSize M + 1) := by
  unfold repairPre
  rw [appendPairStateChannel_applyState]
  exact tensorPowerBipartite_prod_reindex_pairAppend (c := c) (d := d) μ M
    (repairBlockSize M + 1)

private lemma repairPost_apply_ideal
    {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (σ : State (Prod c d)) (M : ℕ) :
    (repairPost σ M).applyState (σ.tensorPowerBipartite (M - repairBlockSize M)) =
      σ.tensorPowerBipartite M := by
  unfold repairPost
  dsimp only
  rw [Channel.applyState_comp, Channel.reindex_applyState,
    appendPairStateChannel_applyState,
    tensorPowerBipartite_prod_reindex_pairAppend,
    tensorPowerBipartite_reindex_pairCastEquiv]

/-- Derivation of the channel-level interface `SmLemRepairStatement` from the
Schmitt–Sutter hypothesis, at the level of channels only: append `a_M + 1`
fresh copies of `μ`, apply the Schmitt–Sutter channel on `M + a_M + 1` pairs,
and append `a_M` copies of `σ`; the scalar cost is
`k_M + (2 a_M + 1) ⌈log₂ d⌉ = M κ + o(M)`.  The appended copies are supplied
as channels (`repairPre`, `repairPost`), not as explicit teleportation LOCC
protocols, so no LOCC/budget coupling between `A_M` and `k_M` is claimed. -/
theorem smLemRepairStatement_of_schmittSutter
    {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (μ σ : State (Prod c d)) (κ : ℝ)
    (hSS : SchmittSutterLemma21 μ σ κ) :
    SmLemRepairStatement μ σ κ := by
  rcases hSS with ⟨k, P, hk, herr⟩
  let L : ℕ := repairTeleportationCost c d
  let kRep : ℕ → ℕ := fun M => k M + (2 * repairBlockSize M + 1) * L
  have hkRep : Tendsto (fun M : ℕ =>
      ((kRep M : ℝ) - (M : ℝ) * κ) / (M : ℝ)) atTop (𝓝 0) := by
    refine (repair_cost_rem_ceiling (k := k) (κ := κ) (c := (L : ℝ)) hk).congr' ?_
    filter_upwards with M
    dsimp only [kRep]
    push_cast
    ring
  let A : ∀ M : ℕ, Channel (Prod (TensorPower c M) (TensorPower d M))
      (Prod (TensorPower c M) (TensorPower d M)) :=
    fun M =>
      (repairPost σ M).comp
        ((protocolEffectiveChannel (k M) (P M)).comp (repairPre μ M))
  refine ⟨kRep, A, hkRep, ?_⟩
  have hbound : ∀ M : ℕ,
      ((A M).applyState (μ.tensorPowerBipartite M)).traceNormDistance
          (σ.tensorPowerBipartite M) ≤
        ((protocolEffectiveChannel (k M) (P M)).applyState
            (μ.tensorPowerBipartite (M + repairBlockSize M + 1))).traceNormDistance
          (σ.tensorPowerBipartite (M - repairBlockSize M)) := by
    intro M
    dsimp only [A]
    rw [Channel.applyState_comp, Channel.applyState_comp,
      repairPre_apply_ideal]
    have hcontr := repair_state_traceNormDistance_applyState_le (repairPost σ M)
      ((protocolEffectiveChannel (k M) (P M)).applyState
        (μ.tensorPowerBipartite (M + repairBlockSize M + 1)))
      (σ.tensorPowerBipartite (M - repairBlockSize M))
    rw [repairPost_apply_ideal] at hcontr
    exact hcontr
  apply squeeze_zero
  · intro M
    exact State.traceNormDistance_nonneg _ _
  · exact hbound
  · have herr' : Tendsto (fun M : ℕ =>
        ((protocolEffectiveChannel (k M) (P M)).applyState
            (μ.tensorPowerBipartite (M + repairBlockSize M + 1))).traceNormDistance
          (σ.tensorPowerBipartite (M - repairBlockSize M))) atTop (𝓝 0) := by
      simpa [State.traceNormDistance, QIT.traceNormDistance] using herr
    exact herr'

end

end Decoupling.LOCC
