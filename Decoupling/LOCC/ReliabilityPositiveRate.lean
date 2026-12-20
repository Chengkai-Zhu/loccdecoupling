import Decoupling.LOCC.Reliability
import Decoupling.LOCC.EntanglementCost
import Decoupling.LOCC.ReliabilityConverse
import Decoupling.Information.PrescribedComponent
import QIT.Information.Entropy.RelativeEntropyDPI
import QIT.Entanglement.Separable
import QIT.Information.Entropy.Log2Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive rate for exponential accuracy

This module formalizes the content of Proposition `sm:prop:positive` of the
manuscript (Supplemental Proposition, lines 1378–1395): explicit lower bounds
on the operational reliability function `β_ρ(γ)` when exponential accuracy
requires a positive Bell-pair rate.

We use `State.relativeEntropy` from Lean-QIT for the paper's relative entropy
`D` (bits, support convention) and `Decoupling.LOCC.reliabilityRate` for
`β_ρ(γ)`.  The repository's error exponent is measured in nats, so the paper's
exponent `γ` (in bits) enters the reliability rate as `γ * Real.log 2`.

The unconditional analytic core of the proof is formalized here:

* `binaryDivergence_le_sq`: the elementary binary-divergence estimate
  `d₂(q‖w) ≤ (q − w)² / (w (1 − w) ln 2)` from `ln x ≤ x − 1`;
* `relativeEntropy_convexMix_le`: data processing through the binary-label
  channel combined with the binary-divergence estimate gives the small
  divergence bound of Eq. `sm:eq:small`;
* `reverseRelativeEntropy`: the reverse relative entropy of entanglement
  `E_rev(ρ) = ⨅ χ separable, D(χ‖ρ)`, defined from Lean-QIT's `IsSeparable`;
* `converseCost` and `converseCostMin`: the paper's `L_ρ(γ)` and its
  infimum over feasible states.

External results not yet available in this repository (Theorem
`sm:thm:converse` as a bound on `β_ρ(γ)`, convexity of `E_C`, convexity of
`D(·‖ρ)`, faithfulness and finiteness of `E_C`, attainment of `E_rev` and of
the feasible-cost infimum) are exposed as explicit named `Prop` hypotheses.
The main theorems `reliabilityRate_ge_root`, `reliabilityRate_ge_reverseEntropy`
and `converseCost_eq_entanglementCost_iff_reverseRelativeEntropy` are proved from these
hypotheses without axioms beyond Lean's standard ones.

The definition `converseCost` is definitionally `reliabilityCost` from
`Decoupling.LOCC.ReliabilityConverse` (issue #25):
`converseCost_eq_reliabilityCost`.  The theorem
`converseCostHypothesis_of_reliabilityConverse` turns the explicit hypotheses
of `reliabilityRate_ge_reliabilityCost` into `ConverseCostHypothesis`, and the
corollaries `reliabilityRate_ge_root_of_reliabilityConverse` and
`reliabilityRate_ge_reverseEntropy_of_reliabilityConverse` derive the two main
bounds directly from that conditional form of Theorem `sm:thm:converse`.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology

open Filter QIT Matrix

namespace Decoupling.LOCC

noncomputable section

/-! ## Convex mixtures of states -/

/-- Convex mixture `(1 − t) σ + t τ` of two states. -/
def convexMix {X : Type} [Fintype X] [DecidableEq X] (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (σ τ : State X) : State X where
  matrix := ((1 - t : ℝ) : ℂ) • σ.matrix + ((t : ℝ) : ℂ) • τ.matrix
  pos := by
    have h1 : (0 : ℂ) ≤ ((1 - t : ℝ) : ℂ) := by
      exact_mod_cast (by linarith : 0 ≤ 1 - t)
    have h2 : (0 : ℂ) ≤ ((t : ℝ) : ℂ) := by exact_mod_cast ht0
    exact (σ.pos.smul h1).add (τ.pos.smul h2)
  trace_eq_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, σ.trace_eq_one,
      τ.trace_eq_one, smul_eq_mul, smul_eq_mul]
    push_cast
    ring

/-- The convex mixture at `t = 0` is its first argument. -/
@[simp] theorem convexMix_zero {X : Type} [Fintype X] [DecidableEq X] (σ τ : State X) :
    convexMix 0 (le_refl (0 : ℝ)) zero_le_one σ τ = σ := by
  apply State.ext
  ext i j
  simp [convexMix]

/-- The convex mixture at `t = 1` is its second argument. -/
@[simp] theorem convexMix_one {X : Type} [Fintype X] [DecidableEq X] (σ τ : State X) :
    convexMix 1 zero_le_one (le_refl (1 : ℝ)) σ τ = τ := by
  apply State.ext
  ext i j
  simp [convexMix]

/-- Reversing the two states reflects the mixture parameter: `(1−t)σ + tτ =
(1−(1−t))τ + (1−t)σ`. -/
private theorem convexMix_swap {X : Type} [Fintype X] [DecidableEq X]
    (σ τ : State X) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    convexMix (1 - t) (by linarith : 0 ≤ 1 - t) (by linarith : 1 - t ≤ 1) σ τ =
      convexMix t ht0 ht1 τ σ := by
  apply State.ext
  ext i j
  simp only [convexMix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-! ## The binary divergence and the elementary bound -/

/-- The classical binary divergence `d₂(q‖w) = q log(q/w) + (1−q) log((1−q)/(1−w))`
in bits.  With Mathlib's convention `Real.log 0 = 0`, the formula extends
continuously to `q ∈ {0, 1}`. -/
def binaryDivergence (q w : ℝ) : ℝ :=
  (q * Real.log (q / w) + (1 - q) * Real.log ((1 - q) / (1 - w))) / Real.log 2

private lemma binaryDivergence_core (q w : ℝ) (hw0 : 0 < w) (hw1 : w < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    q * Real.log (q / w) + (1 - q) * Real.log ((1 - q) / (1 - w)) ≤
      (q - w) ^ 2 / (w * (1 - w)) := by
  have hw1' : 0 < 1 - w := by linarith
  have h1q : 0 ≤ 1 - q := by linarith
  have h1 : q * Real.log (q / w) ≤ q * (q / w - 1) :=
    mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hq0 hw0)) hq0.le
  have h2 : (1 - q) * Real.log ((1 - q) / (1 - w)) ≤
      (1 - q) * ((1 - q) / (1 - w) - 1) :=
    mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (by linarith) hw1')) h1q
  have hsum := add_le_add h1 h2
  have halg : q * (q / w - 1) + (1 - q) * ((1 - q) / (1 - w) - 1) =
      (q - w) ^ 2 / (w * (1 - w)) := by
    field_simp [ne_of_gt hw0, ne_of_gt hw1']
    ring
  rwa [halg] at hsum

/-- The elementary inequality `d₂(q‖w) ≤ (q − w)² / (w (1 − w) ln 2)` for
`0 < w < 1` and `0 ≤ q ≤ 1`, obtained from `ln x ≤ x − 1`. -/
theorem binaryDivergence_le_sq (q w : ℝ) (hw0 : 0 < w) (hw1 : w < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    binaryDivergence q w ≤ (q - w) ^ 2 / (w * (1 - w) * Real.log 2) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw1' : 0 < 1 - w := by linarith
  have hcore : q * Real.log (q / w) + (1 - q) * Real.log ((1 - q) / (1 - w)) ≤
      (q - w) ^ 2 / (w * (1 - w)) := by
    rcases eq_or_lt_of_le hq0 with hqeq | hqpos
    · rw [← hqeq]
      have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hw1')
      have hlog' : Real.log (1 / (1 - w)) ≤ w / (1 - w) := by
        have hrew : (1 : ℝ) / (1 - w) - 1 = w / (1 - w) := by
          field_simp [ne_of_gt hw1']
          ring
        linarith
      have hleft : (0 : ℝ) * Real.log (0 / w) +
          (1 - 0) * Real.log ((1 - 0) / (1 - w)) = Real.log (1 / (1 - w)) := by
        simp
      have hright : (0 - w) ^ 2 / (w * (1 - w)) = w / (1 - w) := by
        field_simp [ne_of_gt hw0, ne_of_gt hw1']
        ring
      rw [hleft, hright]
      exact hlog'
    · rcases eq_or_lt_of_le hq1 with hq1eq | hqlt
      · rw [hq1eq]
        have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hw0)
        have hlog' : Real.log (1 / w) ≤ (1 - w) / w := by
          have hrew : (1 : ℝ) / w - 1 = (1 - w) / w := by
            field_simp [ne_of_gt hw0]
          linarith
        have hleft : (1 : ℝ) * Real.log (1 / w) +
            (1 - 1) * Real.log ((1 - 1) / (1 - w)) = Real.log (1 / w) := by
          simp
        have hright : (1 - w) ^ 2 / (w * (1 - w)) = (1 - w) / w := by
          field_simp [ne_of_gt hw0, ne_of_gt hw1']
        rw [hleft, hright]
        exact hlog'
      · exact binaryDivergence_core q w hw0 hw1 hqpos hqlt
  calc
    binaryDivergence q w
        = (q * Real.log (q / w) + (1 - q) * Real.log ((1 - q) / (1 - w))) /
            Real.log 2 := rfl
    _ ≤ ((q - w) ^ 2 / (w * (1 - w))) / Real.log 2 :=
        div_le_div_of_nonneg_right hcore hL.le
    _ = (q - w) ^ 2 / (w * (1 - w) * Real.log 2) := by
        rw [div_div]

/-! ## Binary diagonal states and their relative entropy -/

private def binaryWeight (p : ℝ) : Bool → ℝ := fun i => if i then p else 1 - p

@[simp] private lemma binaryWeight_false (p : ℝ) : binaryWeight p false = 1 - p := rfl

@[simp] private lemma binaryWeight_true (p : ℝ) : binaryWeight p true = p := rfl

/-- The classical binary state on `Bool` with weights `(1 − p, p)`. -/
private def binaryState (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : State Bool where
  matrix := Matrix.diagonal (fun i : Bool => ((binaryWeight p i : ℝ) : ℂ))
  pos := Matrix.PosSemidef.diagonal fun i => by
    change (0 : ℂ) ≤ ((binaryWeight p i : ℝ) : ℂ)
    rw [Complex.zero_le_real]
    cases i
    · simp only [binaryWeight_false]
      linarith
    · simp only [binaryWeight_true]
      exact hp0
  trace_eq_one := by
    rw [Matrix.trace_diagonal, Fintype.sum_bool]
    simp [binaryWeight]

@[simp] private lemma binaryState_matrix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (binaryState p hp0 hp1).matrix =
      Matrix.diagonal (fun i : Bool => ((binaryWeight p i : ℝ) : ℂ)) := rfl

private lemma binaryState_supports (q w : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hw0 : 0 < w) (hw1 : w < 1) :
    Matrix.Supports (binaryState q hq0 hq1).matrix (binaryState w hw0.le hw1.le).matrix := by
  apply Matrix.Supports.diagonal_of_real_zero_imp_zero
  intro i hi
  cases i
  · simp only [binaryWeight_false] at hi
    linarith
  · simp only [binaryWeight_true] at hi
    linarith

private lemma logZero_div_log_two (x : ℝ) :
    (if x = 0 then (0 : ℝ) else Real.log x) / Real.log 2 = log2 x := by
  by_cases hx : x = 0
  · simp [hx, log2]
  · simp [hx, log2]

private lemma relativeEntropyPSDReferenceTraceLogFinite_eq_entropy_traceLog
    {X : Type} [Fintype X] [DecidableEq X] (rho : State X) {sigma : CMatrix X}
    (hsigma : sigma.PosSemidef) (hSupport : Matrix.Supports rho.matrix sigma) :
    State.relativeEntropyPSDReferenceTraceLogFinite rho sigma hsigma hSupport =
      -rho.vonNeumann -
        (((rho.matrix *
          cfc (fun x : ℝ => if x = 0 then 0 else Real.log x) sigma).trace).re /
            Real.log 2) := by
  have hEntropy := State.relativeEntropyTraceLog_vonNeumann_psdSupportCompressedState_eq
    rho hsigma hSupport
  have hTrace :=
    State.relativeEntropyTraceLog_trace_mul_psdSupportLog_eq_trace_mul_cfc_logZero
      rho hsigma hSupport
  simp [State.relativeEntropyPSDReferenceTraceLogFinite, hEntropy, hTrace]

private lemma binaryDivergence_identity (q w : ℝ) (hw0 : 0 < w) (hw1 : w < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    binaryDivergence q w =
      (1 - q) * log2 (1 - q) + q * log2 q -
        ((1 - q) * log2 (1 - w) + q * log2 w) := by
  have hw1' : 1 - w ≠ 0 := by linarith
  have hL : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rcases eq_or_lt_of_le hq0 with hqeq | hqpos
  · rw [← hqeq]
    have hlog : Real.log (1 / (1 - w)) = -Real.log (1 - w) := by
      rw [Real.log_div one_ne_zero hw1']
      simp
    unfold binaryDivergence
    simp only [sub_zero, zero_mul, zero_div, one_mul]
    rw [hlog]
    simp [log2, Real.log_one]
    field_simp [hL]
  · rcases eq_or_lt_of_le hq1 with hq1eq | hqlt
    · rw [hq1eq]
      have hlog : Real.log (1 / w) = -Real.log w := by
        rw [Real.log_div one_ne_zero hw0.ne']
        simp
      unfold binaryDivergence
      simp only [sub_self, zero_mul, zero_div, one_mul]
      rw [hlog]
      simp [log2, Real.log_one]
      field_simp [hL]
    · have hqne : q ≠ 0 := hqpos.ne'
      have h1qne : 1 - q ≠ 0 := by linarith
      unfold binaryDivergence
      rw [Real.log_div hqne hw0.ne', Real.log_div h1qne hw1']
      simp only [log2]
      field_simp [hL]
      ring

/-- The relative entropy of the binary diagonal states is the binary
divergence, in bits. -/
private lemma relativeEntropy_binaryState (q w : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hw0 : 0 < w) (hw1 : w < 1) :
    (binaryState q hq0 hq1).relativeEntropy (binaryState w hw0.le hw1.le) =
      (binaryDivergence q w : EReal) := by
  have hSupp := binaryState_supports q w hq0 hq1 hw0 hw1
  rw [State.relativeEntropy_eq_coe_of_supports _ _ hSupp]
  congr 1
  rw [relativeEntropyPSDReferenceTraceLogFinite_eq_entropy_traceLog _ _ hSupp]
  let f : ℝ → ℝ := fun x => if x = 0 then 0 else Real.log x
  have hvon : (binaryState q hq0 hq1).vonNeumann =
      -(∑ i : Bool, xlog2 (binaryWeight q i)) :=
    State.vonNeumann_eq_neg_sum_xlog2_of_diagonal (binaryState q hq0 hq1) (binaryWeight q) rfl
  have hcfc : cfc f (binaryState w hw0.le hw1.le).matrix =
      Matrix.diagonal (fun i : Bool => ((f (binaryWeight w i) : ℝ) : ℂ)) := by
    rw [binaryState_matrix w hw0.le hw1.le]
    exact cfc_diagonal_ofReal (binaryWeight w) f
  have hTraceRe :
      (((binaryState q hq0 hq1).matrix *
        cfc f (binaryState w hw0.le hw1.le).matrix).trace).re =
        ∑ i : Bool, binaryWeight q i * f (binaryWeight w i) := by
    rw [binaryState_matrix q hq0 hq1, hcfc, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    have hre : (∑ i : Bool,
        (((binaryWeight q i : ℝ) : ℂ) * ((f (binaryWeight w i) : ℝ) : ℂ))).re =
        ∑ i : Bool,
          ((((binaryWeight q i : ℝ) : ℂ) * ((f (binaryWeight w i) : ℝ) : ℂ)).re) := by
      simp
    rw [hre]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hTraceDiv :
      (((binaryState q hq0 hq1).matrix *
        cfc f (binaryState w hw0.le hw1.le).matrix).trace).re / Real.log 2 =
        ∑ i : Bool, binaryWeight q i * log2 (binaryWeight w i) := by
    rw [hTraceRe, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f]
    rw [mul_div_assoc, logZero_div_log_two]
  rw [hvon, hTraceDiv, neg_neg]
  have hsum1 : (∑ i : Bool, xlog2 (binaryWeight q i)) =
      (1 - q) * log2 (1 - q) + q * log2 q := by
    rw [Fintype.sum_bool]
    simp [binaryWeight, xlog2_eq_mul_log2]
    ring
  have hsum2 : (∑ i : Bool, binaryWeight q i * log2 (binaryWeight w i)) =
      (1 - q) * log2 (1 - w) + q * log2 w := by
    rw [Fintype.sum_bool]
    simp [binaryWeight]
    ring
  rw [hsum1, hsum2]
  exact (binaryDivergence_identity q w hw0 hw1 hq0 hq1).symm

/-! ## The binary-label channel and Eq. `sm:eq:small` -/

private def binaryLabelChannel {X : Type} [Fintype X] [DecidableEq X] (ω χ : State X) :
    Channel Bool X :=
  Channel.prepare (fun i : Bool => if i then χ else ω)

private lemma binaryLabelChannel_applyState {X : Type} [Fintype X] [DecidableEq X]
    (ω χ : State X) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (binaryLabelChannel ω χ).applyState (binaryState p hp0 hp1) =
      convexMix p hp0 hp1 ω χ := by
  apply State.ext
  ext i j
  change ((Channel.prepare (fun k : Bool => if k then χ else ω)).map
      (binaryState p hp0 hp1).matrix) i j = _
  rw [Channel.prepare_map, Fintype.sum_bool]
  simp [binaryState_matrix, binaryWeight, convexMix]
  ring

private lemma convexMix_weighted_comm {X : Type} [Fintype X] [DecidableEq X]
    (ω χ : State X) (w t : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hq0 : 0 ≤ w + (1 - w) * t) (hq1 : w + (1 - w) * t ≤ 1) :
    convexMix (w + (1 - w) * t) hq0 hq1 ω χ =
      convexMix t ht0 ht1 (convexMix w hw0 hw1 ω χ) χ := by
  apply State.ext
  ext i j
  simp only [convexMix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Data processing through the binary-label channel gives
`D((1−t)ρ + tχ ‖ ρ) ≤ d₂(q‖w)` for `ρ = (1−w)ω + wχ` and
`q = w + (1−w)t` (Eq. `sm:eq:small`, first inequality). -/
theorem relativeEntropy_convexMix_le_binary {X : Type} [Fintype X] [DecidableEq X]
    (ω χ : State X) (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (convexMix t ht0 ht1 (convexMix w hw0.le hw1.le ω χ) χ).relativeEntropy
        (convexMix w hw0.le hw1.le ω χ) ≤
      (binaryDivergence (w + (1 - w) * t) w : EReal) := by
  have hq0 : 0 ≤ w + (1 - w) * t := by nlinarith
  have hq1 : w + (1 - w) * t ≤ 1 := by nlinarith
  let Phi : Channel Bool X := binaryLabelChannel ω χ
  have hDPI := State.relativeEntropy_dataProcessing_channel_ge
    (binaryState (w + (1 - w) * t) hq0 hq1)
    (binaryState w hw0.le hw1.le) Phi
  have hL : (binaryState (w + (1 - w) * t) hq0 hq1).relativeEntropy
      (binaryState w hw0.le hw1.le) =
      (binaryDivergence (w + (1 - w) * t) w : EReal) :=
    relativeEntropy_binaryState (w + (1 - w) * t) w hq0 hq1 hw0 hw1
  have houtq : Phi.applyState (binaryState (w + (1 - w) * t) hq0 hq1) =
      convexMix t ht0 ht1 (convexMix w hw0.le hw1.le ω χ) χ := by
    change (binaryLabelChannel ω χ).applyState _ = _
    rw [binaryLabelChannel_applyState]
    exact convexMix_weighted_comm ω χ w t hw0.le hw1.le ht0 ht1 hq0 hq1
  have houtw : Phi.applyState (binaryState w hw0.le hw1.le) =
      convexMix w hw0.le hw1.le ω χ := by
    change (binaryLabelChannel ω χ).applyState _ = _
    exact binaryLabelChannel_applyState ω χ w hw0.le hw1.le
  rw [houtq, houtw, hL] at hDPI
  exact hDPI

/-- The chain bound of Eq. `sm:eq:small`: combining data processing with
`binaryDivergence_le_sq` gives
`D((1−t)ρ + tχ ‖ ρ) ≤ (q − w)² / (w (1 − w) ln 2)`. -/
theorem relativeEntropy_convexMix_le {X : Type} [Fintype X] [DecidableEq X]
    (ω χ : State X) (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (convexMix t ht0 ht1 (convexMix w hw0.le hw1.le ω χ) χ).relativeEntropy
        (convexMix w hw0.le hw1.le ω χ) ≤
      (((w + (1 - w) * t - w) ^ 2 / (w * (1 - w) * Real.log 2) : ℝ) : EReal) := by
  have hq0 : 0 ≤ w + (1 - w) * t := by nlinarith
  have hq1 : w + (1 - w) * t ≤ 1 := by nlinarith
  refine (relativeEntropy_convexMix_le_binary ω χ w hw0 hw1 t ht0 ht1).trans ?_
  exact EReal.coe_le_coe_iff.mpr (binaryDivergence_le_sq _ _ hw0 hw1 hq0 hq1)

/-- The paper's form of Eq. `sm:eq:small`:
`D((1−t)ρ + tχ ‖ ρ) ≤ (1 − w) t² / (w ln 2)` for `ρ = (1−w)ω + wχ`. -/
theorem relativeEntropy_convexMix_le_paper {X : Type} [Fintype X] [DecidableEq X]
    (ω χ : State X) (w : ℝ) (hw0 : 0 < w) (hw1 : w < 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (convexMix t ht0 ht1 (convexMix w hw0.le hw1.le ω χ) χ).relativeEntropy
        (convexMix w hw0.le hw1.le ω χ) ≤
      (((1 - w) * t ^ 2 / (w * Real.log 2) : ℝ) : EReal) := by
  have hqsub : w + (1 - w) * t - w = (1 - w) * t := by ring
  have halg : (w + (1 - w) * t - w) ^ 2 / (w * (1 - w) * Real.log 2) =
      (1 - w) * t ^ 2 / (w * Real.log 2) := by
    rw [hqsub]
    have h1w : 1 - w ≠ 0 := by linarith
    have hL : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [ne_of_gt hw0, h1w, hL]
  refine (relativeEntropy_convexMix_le ω χ w hw0 hw1 t ht0 ht1).trans ?_
  rw [halg]

/-! ## Reverse relative entropy of entanglement -/

/-- The reverse relative entropy of entanglement
`E_rev(ρ) = ⨅ χ separable, D(χ‖ρ)` (paper line 1388), using Lean-QIT's
`IsSeparable` and the support-convention relative entropy in bits. -/
def reverseRelativeEntropy {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) : EReal :=
  ⨅ χ : {χ : State (Prod a b) // QIT.IsSeparable.{0, 0, 0} χ}, χ.1.relativeEntropy ρ

/-- Every separable state gives an upper bound on the reverse relative
entropy of entanglement. -/
theorem reverseRelativeEntropy_le_of_isSeparable {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ χ : State (Prod a b)}
    (hsep : QIT.IsSeparable.{0, 0, 0} χ) :
    reverseRelativeEntropy ρ ≤ χ.relativeEntropy ρ :=
  iInf_le
    (fun x : {χ : State (Prod a b) // QIT.IsSeparable.{0, 0, 0} χ} => x.1.relativeEntropy ρ)
    ⟨χ, hsep⟩

/-! ## The paper's `L_ρ(γ)` -/

/-- The infimum of the entanglement costs of states feasible at budget `γ`,
`inf { E_C(ξ) : D(ξ‖ρ) ≤ γ }`, appearing in Eq. `sm:eq:converse`. -/
def converseCostMin {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (γ : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ ξ : State (Prod a b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
    r = (entanglementCost ξ).toReal}

/-- The paper's `L_ρ(γ) = E_C(ρ) − inf { E_C(ξ) : D(ξ‖ρ) ≤ γ }`, with
`γ` measured in bits as in `State.relativeEntropy`. -/
def converseCost {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (γ : ℝ) : ℝ :=
  (entanglementCost ρ).toReal - converseCostMin ρ γ

/-- Unfolding lemma for `converseCost`. -/
theorem converseCost_eq_sub {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ : State (Prod a b)) (γ : ℝ) :
    converseCost ρ γ = (entanglementCost ρ).toReal - converseCostMin ρ γ := rfl

/-- The paper's cost `L_ρ(γ)` defined here coincides with
`reliabilityCost` of `Decoupling.LOCC.ReliabilityConverse` (issue #25). -/
theorem converseCost_eq_reliabilityCost {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (γ : ℝ) :
    converseCost ρ γ = reliabilityCost ρ γ := by
  unfold converseCost converseCostMin reliabilityCost
  rfl

private lemma converseCostSet_bddBelow {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (γ : ℝ) :
    BddBelow {r : ℝ | ∃ ξ : State (Prod a b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
      r = (entanglementCost ξ).toReal} :=
  ⟨0, by rintro r ⟨ξ, _, rfl⟩; exact ENNReal.toReal_nonneg⟩

/-- The feasible-cost infimum is nonnegative. -/
theorem converseCostMin_nonneg {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ : State (Prod a b)) (γ : ℝ) :
    0 ≤ converseCostMin ρ γ := by
  unfold converseCostMin
  by_cases hne : ({r : ℝ | ∃ ξ : State (Prod a b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
      r = (entanglementCost ξ).toReal}).Nonempty
  · exact le_csInf hne (by rintro r ⟨ξ, _, rfl⟩; exact ENNReal.toReal_nonneg)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Any feasible state gives an upper bound on `converseCostMin`. -/
theorem converseCostMin_le_of_feasible {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ ξ : State (Prod a b)} {γ : ℝ}
    (hξ : ξ.relativeEntropy ρ ≤ (γ : EReal)) :
    converseCostMin ρ γ ≤ (entanglementCost ξ).toReal := by
  unfold converseCostMin
  exact csInf_le (converseCostSet_bddBelow ρ γ) ⟨ξ, hξ, rfl⟩

/-! ## Named hypotheses for the additional inputs of Proposition `sm:prop:positive` -/

/-- The relevant form of Theorem `sm:thm:converse`: `β_ρ(γ) ≥ L_ρ(γ)` for
every bit exponent `γ ≥ 0`, with the repository's nats exponent
`γ * Real.log 2`. -/
def ConverseCostHypothesis {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ : State (Prod a b)) : Prop :=
  ∀ γ : ℝ, 0 ≤ γ →
    ENNReal.ofReal (converseCost ρ γ) ≤
      reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2))

/-- Convexity of the entanglement cost along mixtures `(1−t)ρ + tχ`
(paper's proof step 1). -/
def ECConvexityHypothesis {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ χ : State (Prod a b)) : Prop :=
  ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
    (entanglementCost (convexMix t ht0 ht1 ρ χ)).toReal ≤
      (1 - t) * (entanglementCost ρ).toReal + t * (entanglementCost χ).toReal

/-- Convexity of `D(·‖ρ)` in the form matching the manuscript's proof. -/
def RelativeEntropyConvexityHypothesis {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) : Prop :=
  ∀ (ξ : State (Prod a b)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
    (convexMix t ht0 ht1 ξ ρ).relativeEntropy ρ ≤ (1 - t) * ξ.relativeEntropy ρ

/-- Faithfulness of the entanglement cost: it vanishes precisely on separable
states (the paper cites [Yang]). -/
def ECFaithfulness {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] : Prop :=
  ∀ ξ : State (Prod a b), entanglementCost ξ = 0 ↔ QIT.IsSeparable.{0, 0, 0} ξ

/-- Finiteness of the entanglement cost on all states. -/
def ECFiniteHypothesis {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] : Prop :=
  ∀ ξ : State (Prod a b), entanglementCost ξ ≠ ⊤

/-- Attainment of the minimum defining the reverse relative entropy of
entanglement. -/
def ReverseEntropyAttainmentHypothesis {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) : Prop :=
  ∃ χ₀ : State (Prod a b), QIT.IsSeparable.{0, 0, 0} χ₀ ∧
    χ₀.relativeEntropy ρ = reverseRelativeEntropy ρ ∧ reverseRelativeEntropy ρ ≠ ⊤

/-- Attainment of the infimum over feasible states in `L_ρ(γ)`. -/
def FeasibleCostAttainmentHypothesis {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → ∃ ξ₀ : State (Prod a b),
    ξ₀.relativeEntropy ρ ≤ (γ : EReal) ∧
      (entanglementCost ξ₀).toReal = converseCostMin ρ γ

/-! ## Main theorems -/

/-- The converse bound from `ConverseCostHypothesis`. -/
theorem reliabilityRate_ge_converseCost {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b))
    (hconv : ConverseCostHypothesis ρ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ENNReal.ofReal (converseCost ρ γ) ≤
      reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) :=
  hconv γ hγ

/-- The explicit hypotheses of `reliabilityRate_ge_reliabilityCost`
from `Decoupling.LOCC.ReliabilityConverse` (issue #25) imply the named
hypothesis `ConverseCostHypothesis` for `ρ`. -/
theorem converseCostHypothesis_of_reliabilityConverse {a b : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] (ρ : State (Prod a b))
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
    ConverseCostHypothesis ρ := by
  intro γ hγ
  rw [converseCost_eq_reliabilityCost]
  exact reliabilityRate_ge_reliabilityCost ρ γ hγ hfin hAdd hMono hSub hWinter hDnonneg hFaith
    hConvD hCont

private lemma root_bound_le (γ w : ℝ) (hw0 : 0 < w) (hw1 : w < 1) (hγ : 0 ≤ γ) :
    (1 - w) * (min 1 (Real.sqrt (γ * w * Real.log 2 / (1 - w)))) ^ 2 /
        (w * Real.log 2) ≤ γ := by
  let s : ℝ := Real.sqrt (γ * w * Real.log 2 / (1 - w))
  have h1w : 0 < 1 - w := by linarith
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harg : 0 ≤ γ * w * Real.log 2 / (1 - w) := by positivity
  have hs_sq : s ^ 2 = γ * w * Real.log 2 / (1 - w) := by
    dsimp only [s]
    exact Real.sq_sqrt harg
  have hwln : 0 < w * Real.log 2 := mul_pos hw0 hL
  rcases le_total s 1 with hsle | hle
  · have heq : (1 - w) * s ^ 2 / (w * Real.log 2) = γ := by
      rw [hs_sq]
      field_simp [ne_of_gt hw0, ne_of_gt h1w, hL.ne']
    rw [min_eq_right hsle, heq]
  · have hs_one : 1 ≤ s ^ 2 := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ s * s := mul_le_mul hle hle zero_le_one (by linarith)
        _ = s ^ 2 := by ring
    rw [hs_sq] at hs_one
    have h' : (1 - w) ≤ γ * w * Real.log 2 := by
      have := (le_div_iff₀ h1w).mp hs_one
      simpa using this
    have hdiv : (1 - w) / (w * Real.log 2) ≤ γ := by
      rw [div_le_iff₀ hwln]
      nlinarith [h']
    rw [min_eq_left hle]
    simpa using hdiv

/-- Eq. `sm:eq:root` of Proposition `sm:prop:positive`, conditional on the
converse bound, convexity of `E_C`, and finiteness of the two costs:
for `ρ = (1−w)ω + wχ` and `E_C(χ) < E_C(ρ)`,
`β_ρ(γ) ≥ (E_C(ρ) − E_C(χ)) min{1, √(γ w ln 2 / (1 − w))}`. -/
theorem reliabilityRate_ge_root {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ ω χ : State (Prod a b))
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
      reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) := by
  have _ := hfinρ
  have _ := hfinχ
  have _ := hχlt
  let t : ℝ := min 1 (Real.sqrt (γ * w * Real.log 2 / (1 - w)))
  have ht0 : 0 ≤ t := by
    dsimp only [t]
    exact le_min zero_le_one (Real.sqrt_nonneg _)
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    exact min_le_left _ _
  have hfeas : (convexMix t ht0 ht1 ρ χ).relativeEntropy ρ ≤ (γ : EReal) := by
    have hsmall := relativeEntropy_convexMix_le_paper ω χ w hw0 hw1 t ht0 ht1
    rw [← hρ] at hsmall
    have hbound : ((1 - w) * t ^ 2 / (w * Real.log 2) : ℝ) ≤ γ := by
      dsimp only [t]
      exact root_bound_le γ w hw0 hw1 hγ
    exact hsmall.trans (EReal.coe_le_coe_iff.mpr hbound)
  have hmin := converseCostMin_le_of_feasible (ρ := ρ) (ξ := convexMix t ht0 ht1 ρ χ)
    (γ := γ) hfeas
  have hconv := hconvEC t ht0 ht1
  have hgap : t * ((entanglementCost ρ).toReal - (entanglementCost χ).toReal) ≤
      converseCost ρ γ := by
    unfold converseCost
    linarith
  have hof : ENNReal.ofReal
        (((entanglementCost ρ).toReal - (entanglementCost χ).toReal) * t) ≤
      ENNReal.ofReal (converseCost ρ γ) :=
    ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact hgap)
  exact hof.trans (reliabilityRate_ge_converseCost ρ hconvCost hγ)

/-- Eq. `sm:eq:root` derived directly from the explicit hypotheses of
`reliabilityRate_ge_reliabilityCost` (issue #25), without separately assuming
`ConverseCostHypothesis`. -/
theorem reliabilityRate_ge_root_of_reliabilityConverse {a b : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] (ρ ω χ : State (Prod a b))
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
  reliabilityRate_ge_root ρ ω χ w hw0 hw1 hρ
    (converseCostHypothesis_of_reliabilityConverse ρ hfin hAdd hMono hSub hWinter hDnonneg
      hFaith hConvD hCont)
    hconvEC hfinρ hfinχ hχlt γ hγ

/-- Eq. `sm:eq:rev` of Proposition `sm:prop:positive`, conditional on the
converse bound, convexity of `E_C` and of `D(·‖ρ)`, faithfulness and finiteness
of `E_C`, and a minimizer `χ₀` of the reverse relative entropy:
`β_ρ(γ) ≥ E_C(ρ) min{1, γ / E_rev(ρ)}`. -/
theorem reliabilityRate_ge_reverseEntropy {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ χ₀ : State (Prod a b))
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
      reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) := by
  have _ := hfinρ
  let E : ℝ := (reverseRelativeEntropy ρ).toReal
  let t : ℝ := min 1 (γ / E)
  have ht0 : 0 ≤ t := by
    dsimp only [t]
    exact le_min zero_le_one (div_nonneg hγ hEpos.le)
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    exact min_le_left _ _
  have hEbot : reverseRelativeEntropy ρ ≠ ⊥ := by
    intro hbot
    have h0 : (reverseRelativeEntropy ρ).toReal = 0 := by rw [hbot, EReal.toReal_bot]
    linarith
  have hEcoe : ((E : ℝ) : EReal) = reverseRelativeEntropy ρ :=
    EReal.coe_toReal hrevFin hEbot
  have hconvDapp := hconvD χ₀ (1 - t) (by linarith) (by linarith)
  have hswap := convexMix_swap χ₀ ρ t ht0 ht1
  rw [hswap] at hconvDapp
  rw [hmin, ← hEcoe] at hconvDapp
  have hrhs : (1 - ((1 - t : ℝ) : EReal)) * ((E : ℝ) : EReal) =
      ((t * E : ℝ) : EReal) := by
    change (((1 : ℝ) : EReal) - ((1 - t : ℝ) : EReal)) * ((E : ℝ) : EReal) = _
    rw [← EReal.coe_sub, ← EReal.coe_mul]
    congr 1
    ring
  rw [hrhs] at hconvDapp
  have htE : t * E ≤ γ := by
    dsimp only [t]
    rcases le_total (γ / E) 1 with h | h
    · rw [min_eq_right h]
      exact le_of_eq (by
        dsimp only [E]
        exact div_mul_cancel₀ γ hEpos.ne')
    · rw [min_eq_left h, one_mul]
      have hle : E ≤ γ := by
        have := (le_div_iff₀ hEpos).mp h
        linarith
      exact hle
  have hfeas : (convexMix t ht0 ht1 ρ χ₀).relativeEntropy ρ ≤ (γ : EReal) :=
    hconvDapp.trans (EReal.coe_le_coe_iff.mpr htE)
  have hfaith0 : entanglementCost χ₀ = 0 := (hfaith χ₀).mpr hsep
  have hconv := hconvEC t ht0 ht1
  rw [hfaith0] at hconv
  simp only [ENNReal.toReal_zero, mul_zero, add_zero] at hconv
  have hmin' := converseCostMin_le_of_feasible (ρ := ρ) (ξ := convexMix t ht0 ht1 ρ χ₀)
    (γ := γ) hfeas
  have hgap : t * (entanglementCost ρ).toReal ≤ converseCost ρ γ := by
    unfold converseCost
    linarith
  have hof : ENNReal.ofReal ((entanglementCost ρ).toReal * t) ≤
      ENNReal.ofReal (converseCost ρ γ) :=
    ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact hgap)
  exact hof.trans (reliabilityRate_ge_converseCost ρ hconvCost hγ)

/-- Eq. `sm:eq:rev` derived directly from the explicit hypotheses of
`reliabilityRate_ge_reliabilityCost` (issue #25), without separately assuming
`ConverseCostHypothesis`. -/
theorem reliabilityRate_ge_reverseEntropy_of_reliabilityConverse {a b : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] (ρ χ₀ : State (Prod a b))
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
  reliabilityRate_ge_reverseEntropy ρ χ₀ hsep hmin hrevFin hEpos
    (converseCostHypothesis_of_reliabilityConverse ρ hfin hAdd hMono hSub hWinter hDnonneg
      hFaith hConvD hCont)
    hconvEC hconvD hfaith hfinρ γ hγ

/-- The infimum over feasible states vanishes exactly when `γ` reaches the
reverse relative entropy of entanglement. -/
theorem converseCostMin_eq_zero_iff_reverseRelativeEntropy {a b : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] (ρ : State (Prod a b))
    (hfaith : ECFaithfulness (a := a) (b := b))
    (hfin : ECFiniteHypothesis (a := a) (b := b))
    (hrevAtt : ReverseEntropyAttainmentHypothesis ρ)
    (hfeasAtt : FeasibleCostAttainmentHypothesis ρ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    converseCostMin ρ γ = 0 ↔ reverseRelativeEntropy ρ ≤ (γ : EReal) := by
  constructor
  · intro h0
    obtain ⟨ξ₀, hξfeas, hξcost⟩ := hfeasAtt γ hγ
    have hto0 : (entanglementCost ξ₀).toReal = 0 := by
      rw [hξcost, h0]
    have hEC0 : entanglementCost ξ₀ = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff (entanglementCost ξ₀)).mp hto0 with h | h
      · exact h
      · exact absurd h (hfin ξ₀)
    have hsep : QIT.IsSeparable.{0, 0, 0} ξ₀ := (hfaith ξ₀).mp hEC0
    exact (reverseRelativeEntropy_le_of_isSeparable hsep).trans hξfeas
  · intro hle
    obtain ⟨χ₀, hsep, hmin, _⟩ := hrevAtt
    have hfeas : χ₀.relativeEntropy ρ ≤ (γ : EReal) := by
      rw [hmin]
      exact hle
    have hle0 := converseCostMin_le_of_feasible (ρ := ρ) (ξ := χ₀) (γ := γ) hfeas
    have hχ0 : entanglementCost χ₀ = 0 := (hfaith χ₀).mpr hsep
    have hto0 : (entanglementCost χ₀).toReal = 0 := by rw [hχ0]; simp
    have hle0' : converseCostMin ρ γ ≤ 0 := by simpa [hto0] using hle0
    exact le_antisymm hle0' (converseCostMin_nonneg ρ γ)

/-- The smallest `γ` for which `L_ρ(γ) = E_C(ρ)` is `E_rev(ρ)`:
equivalently, `L_ρ(γ) = E_C(ρ)` iff `E_rev(ρ) ≤ γ`. -/
theorem converseCost_eq_entanglementCost_iff_reverseRelativeEntropy {a b : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] (ρ : State (Prod a b))
    (hfaith : ECFaithfulness (a := a) (b := b))
    (hfin : ECFiniteHypothesis (a := a) (b := b))
    (hrevAtt : ReverseEntropyAttainmentHypothesis ρ)
    (hfeasAtt : FeasibleCostAttainmentHypothesis ρ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    converseCost ρ γ = (entanglementCost ρ).toReal ↔
      reverseRelativeEntropy ρ ≤ (γ : EReal) := by
  have hsub : converseCost ρ γ = (entanglementCost ρ).toReal ↔
      converseCostMin ρ γ = 0 := by
    unfold converseCost
    constructor <;> intro h <;> linarith
  rw [hsub]
  exact converseCostMin_eq_zero_iff_reverseRelativeEntropy ρ hfaith hfin hrevAtt hfeasAtt hγ

end

end Decoupling.LOCC
