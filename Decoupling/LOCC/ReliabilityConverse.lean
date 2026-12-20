import Decoupling.LOCC.Reliability
import Decoupling.LOCC.EntanglementCost
import Decoupling.Information.PrescribedComponent
import Decoupling.LOCC.BlockTrace
import Decoupling.Probability.BinaryEntropy
import QIT.Information.Renyi.RenyiDPI.Domain

/-!
# Reliability lower bound `β_ρ(γ) ≥ L_ρ(γ)`

This module proves **explicitly conditional** forms of Theorem
`sm:thm:converse` and Proposition `prop:rare` of the manuscript (Supplemental
Theorem, lines 1323–1374, and main-text Proposition, lines 350–366): every
adaptive LOCC protocol sequence whose error exponent is at least `γ · log 2` nats
(the paper's exponent `γ > 0` in bits) spends
at least

  `L_ρ(γ) = E_C(ρ) − inf { E_C(ξ) : D(ξ‖ρ) ≤ γ }`

Bell pairs per copy, and consequently the operational reliability rate satisfies
`β_ρ(γ) ≥ L_ρ(γ)` for every `γ ≥ 0`.

The proof follows the manuscript: the prescribed-component AEP lemma of issue
#8 (Lemma `sm:lem:component`) is flagged by a one-bit reference (Eq.
`sm:eq:rare`), which gives the on-branch estimate of Eq. `sm:eq:onbranch`; the
error exponent turns it into `‖ℒ_n(ξ^⊗n) − ρ^⊗n‖₁ → 0`; Winter's continuity
bound and LOCC monotonicity then give Eq. `sm:eq:cost-account`.

External results that are not available in Mathlib, Lean-QIT or this repository
(Winter's continuity bound for `E_C`, additivity of `E_C` on identical copies,
LOCC monotonicity and Bell-pair subadditivity of `E_C`, continuity of `E_C`
along mixtures, convexity, nonnegativity and faithfulness of the relative
entropy, and finiteness of `E_C`) appear as explicit hypotheses of the exported
theorems. The default real-valued `reliabilityCost` uses an infimum. A separate
literal-minimum theorem takes a feasible minimizer as an explicit hypothesis;
existence of that minimizer is not proved here.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology

open Filter QIT Matrix

namespace Decoupling.LOCC

noncomputable section

/-! ## The flagged one-bit extension of Eq. `sm:eq:rare` -/

/-- The two blocks of the flagged extension of Eq. `sm:eq:rare`: flag `1`
carries the scaled prescribed component `c • T`, flag `0` its complement in the
marginal `σ`. -/
def flagBlocks {X : Type} [Fintype X] [DecidableEq X] (σ : State X) (c : ℝ)
    (T : CMatrix X) : Fin 2 → CMatrix X :=
  fun x => if x = 1 then ((c : ℝ) : ℂ) • T else σ.matrix - ((c : ℝ) : ℂ) • T

private lemma flagBlocks_one {X : Type} [Fintype X] [DecidableEq X] (σ : State X) (c : ℝ)
    (T : CMatrix X) : flagBlocks σ c T 1 = ((c : ℝ) : ℂ) • T := by
  simp [flagBlocks]

private lemma flagBlocks_zero {X : Type} [Fintype X] [DecidableEq X] (σ : State X) (c : ℝ)
    (T : CMatrix X) : flagBlocks σ c T 0 = σ.matrix - ((c : ℝ) : ℂ) • T := by
  simp [flagBlocks, show (0 : Fin 2) ≠ 1 by decide]

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma flagBlocks_posSemidef {X : Type} [Fintype X] [DecidableEq X] {σ : State X}
    {c : ℝ} (hc : 0 ≤ c) {T : CMatrix X} (hT : T.PosSemidef)
    (hle : ((c : ℝ) : ℂ) • T ≤ σ.matrix) (x : Fin 2) :
    (flagBlocks σ c T x).PosSemidef := by
  rcases fin2_eq_zero_or_one x with rfl | rfl
  · rw [flagBlocks_zero]
    exact Matrix.le_iff.mp hle
  · rw [flagBlocks_one]
    exact hT.smul (by exact_mod_cast hc)

/-- The one-bit flagged extension `τ = c T ⊗ |1⟩⟨1| + (σ − c T) ⊗ |0⟩⟨0|` of
Eq. `sm:eq:rare`, with the reference register as the first factor. -/
def flaggedExtension {X : Type} [Fintype X] [DecidableEq X] (σ : State X) (c : ℝ)
    (T : CMatrix X) (hc : 0 ≤ c) (hT : T.PosSemidef)
    (hle : ((c : ℝ) : ℂ) • T ≤ σ.matrix) : State (Prod (Fin 2) X) where
  matrix := blockDiagonal (flagBlocks σ c T)
  pos := Matrix.posSemidef_sum _ fun x _ =>
    Matrix.PosSemidef.kronecker (posSemidef_single x) (flagBlocks_posSemidef hc hT hle x)
  trace_eq_one := by
    rw [blockDiagonal_trace, Fin.sum_univ_two, flagBlocks_zero, flagBlocks_one,
      Matrix.trace_sub, Matrix.trace_smul, σ.trace_eq_one, smul_eq_mul]
    ring

private lemma idChannel_map_eq {X : Type} [Fintype X] [DecidableEq X] (M : CMatrix X) :
    (Channel.idChannel X).map M = M := by
  change MatrixMap.ofKraus (fun (_ : Unit) => (1 : CMatrix X)) M = M
  simp [MatrixMap.ofKraus]

/-- The flagged extension has marginal `σ` on the system (Eq. `sm:eq:rare`). -/
theorem flaggedExtension_marginalB {X : Type} [Fintype X] [DecidableEq X] (σ : State X)
    (c : ℝ) (T : CMatrix X) (hc : 0 ≤ c) (hT : T.PosSemidef)
    (hle : ((c : ℝ) : ℂ) • T ≤ σ.matrix) :
    (flaggedExtension σ c T hc hT hle).marginalB = σ := by
  apply State.ext
  ext j j'
  simp only [State.marginalB_matrix, flaggedExtension, partialTraceA, blockDiagonal_apply,
    Fin.sum_univ_two, flagBlocks_zero, flagBlocks_one, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, ite_true]
  ring

/-- The channel output on the flagged extension is block diagonal, with blocks
`ℒ(Z x)`. -/
private lemma prod_id_applyState_flaggedExtension {X : Type} [Fintype X] [DecidableEq X]
    (ℒ : Channel X X) (σ : State X) (c : ℝ) (T : CMatrix X) (hc : 0 ≤ c)
    (hT : T.PosSemidef) (hle : ((c : ℝ) : ℂ) • T ≤ σ.matrix) :
    (((Channel.idChannel (Fin 2)).prod ℒ).applyState
      (flaggedExtension σ c T hc hT hle)).matrix =
      blockDiagonal (fun x => ℒ.map (flagBlocks σ c T x)) := by
  change MatrixMap.kron (Channel.idChannel (Fin 2)).map ℒ.map
      (blockDiagonal (flagBlocks σ c T)) = _
  simp only [blockDiagonal, map_sum, MatrixMap.kron_apply_kronecker]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [idChannel_map_eq]

/-- The ideal product target of the flagged extension is block diagonal, with
blocks `(Tr Z x) • σ`. -/
private lemma marginalA_prod_flaggedExtension {X : Type} [Fintype X] [DecidableEq X]
    (σ : State X) (c : ℝ) (T : CMatrix X) (hc : 0 ≤ c) (hT : T.PosSemidef)
    (hle : ((c : ℝ) : ℂ) • T ≤ σ.matrix) :
    ((flaggedExtension σ c T hc hT hle).marginalA.prod σ).matrix =
      blockDiagonal (fun x => (flagBlocks σ c T x).trace • σ.matrix) := by
  ext ⟨x, i⟩ ⟨y, i'⟩
  simp only [State.prod, State.marginalA_matrix, flaggedExtension, partialTraceB,
    Matrix.kronecker, Matrix.kroneckerMap_apply, blockDiagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true, Matrix.smul_apply, smul_eq_mul]
    rfl
  · simp [hxy]

/-- The extension error of the flagged extension is the sum of the two block
errors: the trace norm adds over the two flag values (Eq. `sm:eq:onbranch`). -/
theorem extensionError_flaggedExtension {X : Type} [Fintype X] [DecidableEq X]
    (ℒ : Channel X X) (σ : State X) (c : ℝ) (T : CMatrix X) (hc : 0 ≤ c)
    (hT : T.PosSemidef) (hle : ((c : ℝ) : ℂ) • T ≤ σ.matrix) :
    extensionError ℒ σ (flaggedExtension σ c T hc hT hle) =
      ∑ x : Fin 2, traceNorm (ℒ.map (flagBlocks σ c T x) -
        (flagBlocks σ c T x).trace • σ.matrix) := by
  unfold extensionError
  rw [prod_id_applyState_flaggedExtension, marginalA_prod_flaggedExtension,
    blockDiagonal_sub, traceNorm_blockDiagonal]
  rfl

/-! ## Eq. `sm:eq:onbranch`: the on-branch error bounds -/

/-- Contractivity of the full trace norm under a channel. -/
theorem traceNorm_channel_map_le {X : Type} [Fintype X] [DecidableEq X]
    (ℒ : Channel X X) (M : CMatrix X) : traceNorm (ℒ.map M) ≤ traceNorm M := by
  obtain ⟨K, hK⟩ := MatrixMap.exists_kraus_of_choi_psd ℒ.map ℒ.completelyPositive
  have hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K) := by
    rw [← hK]
    exact ℒ.tracePreserving
  rw [hK]
  exact MatrixMap.traceNorm_contract_ofKraus_of_tracePreserving K hTP M

/-- The flag-`1` block of the flagged extension gives the first bound of Eq.
`sm:eq:onbranch`: `‖ℒ(T) − (Tr T) σ‖₁ ≤ c⁻¹ ε` for every extension error `ε`. -/
theorem traceNorm_map_sub_le_of_flagged {X : Type} [Fintype X] [DecidableEq X]
    (ℒ : Channel X X) (σ : State X) {c : ℝ} (hc : 0 < c) {T : CMatrix X}
    (hT : T.PosSemidef) (hle : ((c : ℝ) : ℂ) • T ≤ σ.matrix) :
    traceNorm (ℒ.map T - (T.trace.re : ℂ) • σ.matrix) ≤
      c⁻¹ * extensionError ℒ σ (flaggedExtension σ c T hc.le hT hle) := by
  have h1 : traceNorm (ℒ.map (flagBlocks σ c T 1) - (flagBlocks σ c T 1).trace • σ.matrix) ≤
      extensionError ℒ σ (flaggedExtension σ c T hc.le hT hle) := by
    rw [extensionError_flaggedExtension]
    exact Finset.single_le_sum
      (f := fun x : Fin 2 => traceNorm (ℒ.map (flagBlocks σ c T x) -
        (flagBlocks σ c T x).trace • σ.matrix))
      (fun x _ => traceNorm_nonneg _) (Finset.mem_univ 1)
  rw [flagBlocks_one] at h1
  have hTim : T.trace.im = 0 := (Matrix.PosSemidef.trace_nonneg hT).2.symm
  have hTre : T.trace = (T.trace.re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hTim]
  have hlin : ℒ.map (((c : ℝ) : ℂ) • T) - (((c : ℝ) : ℂ) • T).trace • σ.matrix =
      ((c : ℝ) : ℂ) • (ℒ.map T - (T.trace.re : ℂ) • σ.matrix) := by
    have htr : (((c : ℝ) : ℂ) • T).trace = ((c : ℝ) : ℂ) * T.trace := by
      rw [Matrix.trace_smul, smul_eq_mul]
    calc ℒ.map (((c : ℝ) : ℂ) • T) - (((c : ℝ) : ℂ) • T).trace • σ.matrix
        = ((c : ℝ) : ℂ) • ℒ.map T - (((c : ℝ) : ℂ) * T.trace) • σ.matrix := by
          rw [map_smul, htr]
      _ = ((c : ℝ) : ℂ) • ℒ.map T - (((c : ℝ) : ℂ) * (T.trace.re : ℂ)) • σ.matrix := by
          rw [congrArg (((c : ℝ) : ℂ) * ·) hTre]
      _ = ((c : ℝ) : ℂ) • (ℒ.map T - (T.trace.re : ℂ) • σ.matrix) := by
          rw [smul_sub, smul_smul]
  rw [hlin, traceNorm_real_smul_eq hc.le] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
  exact h2

/-- The second bound of Eq. `sm:eq:onbranch`: by contractivity and
`|1 − Tr T| ≤ ‖T − ξ‖₁`, the channel turns `ξ` into `σ` up to
`c⁻¹ ε + 2‖T − ξ‖₁`. -/
theorem traceNorm_map_sub_state_le {X : Type} [Fintype X] [DecidableEq X]
    (ℒ : Channel X X) (σ ξ : State X) {c : ℝ} (hc : 0 < c) {T : CMatrix X}
    (hT : T.PosSemidef) (hle : ((c : ℝ) : ℂ) • T ≤ σ.matrix) :
    traceNorm (ℒ.map ξ.matrix - σ.matrix) ≤
      c⁻¹ * extensionError ℒ σ (flaggedExtension σ c T hc.le hT hle) +
        2 * traceNorm (T - ξ.matrix) := by
  have hdecomp : ℒ.map ξ.matrix - σ.matrix =
      (ℒ.map T - (T.trace.re : ℂ) • σ.matrix) + ℒ.map (ξ.matrix - T) +
        ((T.trace.re - 1 : ℝ) : ℂ) • σ.matrix := by
    have h1 : ℒ.map (ξ.matrix - T) = ℒ.map ξ.matrix - ℒ.map T := map_sub ℒ.map ξ.matrix T
    have h2 : ((T.trace.re - 1 : ℝ) : ℂ) • σ.matrix =
        (T.trace.re : ℂ) • σ.matrix - σ.matrix := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [h1, h2]
    abel
  have htri : traceNorm (ℒ.map ξ.matrix - σ.matrix) ≤
      traceNorm (ℒ.map T - (T.trace.re : ℂ) • σ.matrix) + traceNorm (ℒ.map (ξ.matrix - T)) +
        traceNorm (((T.trace.re - 1 : ℝ) : ℂ) • σ.matrix) := by
    rw [hdecomp]
    have ha := traceNorm_add_le ((ℒ.map T - (T.trace.re : ℂ) • σ.matrix) + ℒ.map (ξ.matrix - T))
      (((T.trace.re - 1 : ℝ) : ℂ) • σ.matrix)
    have hb := traceNorm_add_le (ℒ.map T - (T.trace.re : ℂ) • σ.matrix) (ℒ.map (ξ.matrix - T))
    linarith
  have hb1 := traceNorm_map_sub_le_of_flagged ℒ σ hc hT hle
  have hb2 : traceNorm (ℒ.map (ξ.matrix - T)) ≤ traceNorm (T - ξ.matrix) := by
    have h := traceNorm_channel_map_le ℒ (ξ.matrix - T)
    have hneg : T - ξ.matrix = -(ξ.matrix - T) := by abel
    rw [hneg, traceNorm_neg]
    exact h
  have hb3 : traceNorm (((T.trace.re - 1 : ℝ) : ℂ) • σ.matrix) ≤ traceNorm (T - ξ.matrix) := by
    have htr : T.trace.re - 1 = (T - ξ.matrix).trace.re := by
      rw [Matrix.trace_sub, ξ.trace_eq_one, Complex.sub_re, Complex.one_re]
    have hσ : traceNorm σ.matrix = 1 := by
      rw [traceNorm_posSemidef_eq_trace_re σ.matrix σ.pos, σ.trace_re_eq_one]
    have hnorm : traceNorm (((T.trace.re - 1 : ℝ) : ℂ) • σ.matrix) = |T.trace.re - 1| := by
      by_cases h : 0 ≤ T.trace.re - 1
      · rw [abs_of_nonneg h, traceNorm_real_smul_eq h, hσ, mul_one]
      · have hlt : T.trace.re - 1 < 0 := lt_of_not_ge h
        have hneg : ((T.trace.re - 1 : ℝ) : ℂ) • σ.matrix =
            -(((1 - T.trace.re : ℝ) : ℂ) • σ.matrix) := by
          have hsub : (T.trace.re - 1 : ℝ) = -(1 - T.trace.re) := by ring
          rw [hsub, Complex.ofReal_neg, neg_smul]
        rw [hneg, traceNorm_neg, abs_of_neg hlt, traceNorm_real_smul_eq (by linarith), hσ,
          mul_one]
        ring
    have habs : |T.trace.re - 1| ≤ traceNorm (T - ξ.matrix) := by
      rw [htr]
      calc |(T - ξ.matrix).trace.re| ≤ Complex.abs (T - ξ.matrix).trace :=
            Complex.abs_re_le_norm _
        _ ≤ traceNorm (T - ξ.matrix) := trace_abs_le_traceNorm _
    linarith
  linarith

/-- Eq. `sm:eq:onbranch` for an adaptive LOCC protocol: the protocol's
worst-case error bounds the flag-`1` output error. -/
theorem traceNorm_effectiveChannel_sub_state_le {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n budget : ℕ)
    (P : MultiRoundLOCC (Prod (TensorPower a n) (BellHalf budget))
      (Prod (TensorPower b n) (BellHalf budget)) (TensorPower a n) (TensorPower b n))
    (σ ξ : State (Prod (TensorPower a n) (TensorPower b n))) {c : ℝ} (hc : 0 < c)
    {T : CMatrix (Prod (TensorPower a n) (TensorPower b n))} (hT : T.PosSemidef)
    (hle : ((c : ℝ) : ℂ) • T ≤ σ.matrix) :
    traceNorm ((effectiveChannel budget P).map ξ.matrix - σ.matrix) ≤
      c⁻¹ * protocolError budget P σ + 2 * traceNorm (T - ξ.matrix) := by
  have h := traceNorm_map_sub_state_le (effectiveChannel budget P) σ ξ hc hT hle
  have hle' : extensionError (effectiveChannel budget P) σ
      (flaggedExtension σ c T hc.le hT hle) ≤ protocolError budget P σ :=
    extensionError_le_canonicalPurificationError (effectiveChannel budget P) σ _
      (flaggedExtension_marginalB σ c T hc.le hT hle)
  have hmul := mul_le_mul_of_nonneg_left hle' (inv_nonneg.mpr hc.le)
  linarith

/-! ## Transport of the prescribed component to the bipartite tensor power -/

private lemma trace_submatrix_equiv {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (e : X ≃ Y) (M : CMatrix Y) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e (fun x => M (e x) (e x)) (fun y => M y y) (fun _ => rfl)

private lemma submatrix_sub_eq {X Y : Type} (A B : CMatrix Y) (e : X → Y) :
    (A - B).submatrix e e = A.submatrix e e - B.submatrix e e := by
  ext i j
  simp

private lemma submatrix_smul_eq {X Y : Type} (c : ℂ) (A : CMatrix Y) (e : X → Y) :
    (c • A).submatrix e e = c • A.submatrix e e := by
  ext i j
  simp

/-- The scale `2^{−n·a}` of the prescribed component at rate `a` (in bits). -/
def componentScale (n : ℕ) (a : ℝ) : ℝ :=
  ((2 : ℝ) ^ ((n : ℝ) * a))⁻¹

theorem componentScale_pos (n : ℕ) (a : ℝ) : 0 < componentScale n a := by
  unfold componentScale
  positivity

@[simp]
theorem componentScale_inv (n : ℕ) (a : ℝ) : (componentScale n a)⁻¹ = (2 : ℝ) ^ ((n : ℝ) * a) :=
  inv_inv _

/-- Lemma `sm:lem:component` on the bipartite type `A^n × B^n` used by the
operational error: the prescribed component `T_n` of `ξ^⊗n` is positive
semidefinite, dominated by `2^{n·rate} ρ^⊗n`, subnormalized, and
`‖T_n − ξ^⊗n‖₁ → 0`. -/
theorem exists_prescribedComponent_sequence_bipartite {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ξ ρ : State (Prod a b)) {D : ℝ}
    (hD : ξ.relativeEntropy ρ = (D : EReal)) {rate : ℝ} (hrate : D < rate) :
    ∃ T : ∀ n : ℕ, CMatrix (Prod (TensorPower a n) (TensorPower b n)),
      (∀ n : ℕ, (T n).PosSemidef) ∧
      (∀ n : ℕ, (componentScale n rate : ℂ) • T n ≤
        (ρ.tensorPowerBipartite n).matrix) ∧
      (∀ n : ℕ, (T n).trace.re ≤ 1) ∧
      Tendsto (fun n : ℕ => traceNorm (T n - (ξ.tensorPowerBipartite n).matrix))
        atTop (𝓝 0) := by
  obtain ⟨T₀, hpsd, hle, htr, hconv⟩ :=
    Decoupling.Information.exists_prescribedComponent_sequence ξ ρ hD hrate
  refine ⟨fun n => (T₀ n).submatrix (tensorPowerProdEquiv a b n).symm
    (tensorPowerProdEquiv a b n).symm, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (hpsd n).submatrix (tensorPowerProdEquiv a b n).symm
  · intro n
    set e := (tensorPowerProdEquiv a b n).symm
    set K : ℝ := (2 : ℝ) ^ ((n : ℝ) * rate)
    have hK : 0 ≤ K := by positivity
    have hKne : K ≠ 0 := by positivity
    have hscale : componentScale n rate = K⁻¹ := rfl
    have hdiff : (((K : ℝ) : ℂ) • (ρ.tensorPower n).matrix - T₀ n).PosSemidef :=
      Matrix.le_iff.mp (hle n)
    have hsub : (((K : ℝ) : ℂ) • (ρ.tensorPowerBipartite n).matrix -
        (T₀ n).submatrix e e).PosSemidef := by
      have h1 := hdiff.submatrix e
      rw [submatrix_sub_eq, submatrix_smul_eq] at h1
      exact h1
    have h2 := hsub.smul (by exact_mod_cast (inv_nonneg.mpr hK) : (0 : ℂ) ≤ ((K⁻¹ : ℝ) : ℂ))
    have h3 : ((K⁻¹ : ℝ) : ℂ) • (((K : ℝ) : ℂ) • (ρ.tensorPowerBipartite n).matrix -
        (T₀ n).submatrix e e) = (ρ.tensorPowerBipartite n).matrix -
        ((K⁻¹ : ℝ) : ℂ) • (T₀ n).submatrix e e := by
      rw [smul_sub, smul_smul]
      have hmul : ((K⁻¹ : ℝ) : ℂ) * ((K : ℝ) : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hKne
      rw [hmul, one_smul]
    rw [h3, ← hscale] at h2
    exact Matrix.le_iff.mpr h2
  · intro n
    rw [trace_submatrix_equiv]
    exact htr n
  · refine hconv.congr fun n => ?_
    have hsub : (T₀ n).submatrix (tensorPowerProdEquiv a b n).symm
        (tensorPowerProdEquiv a b n).symm - (ξ.tensorPowerBipartite n).matrix =
        (T₀ n - (ξ.tensorPower n).matrix).submatrix (tensorPowerProdEquiv a b n).symm
          (tensorPowerProdEquiv a b n).symm := by
      rw [submatrix_sub_eq]
      rfl
    rw [hsub, traceNorm_submatrix_equiv]

/-! ## The error exponent: `2^{na} ε_n ≤ e^{−n(a' − a log 2)}` eventually -/

/-- The repository's error exponent `errExponent` is measured in nats
(`Real.log`), whereas `State.relativeEntropy` is measured in bits.  With
`a' < γ` in nats, the error sequence therefore satisfies
`2^{na} ε_n ≤ e^{−n(a' − a log 2)}` eventually, for every rate `a` with
`a log 2 < a'`. -/
theorem eventually_scaled_le_of_errExponent {e : ℕ → ℝ} {γ' a a' : ℝ}
    (hnonneg : ∀ n, 0 ≤ e n) (hexp : ENNReal.ofReal γ' ≤ errExponent e)
    (ha'0 : 0 < a') (ha'γ : a' < γ') :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) * a) * e n ≤
      Real.exp (-((n : ℝ) * (a' - a * Real.log 2))) := by
  have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal a' ≤ errTerm (e n) n := by
    unfold errExponent at hexp
    rw [le_liminf_iff] at hexp
    exact (hexp (ENNReal.ofReal a')
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < γ')).mpr ha'γ)).mono fun _ hn => hn.le
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  by_cases he0 : e n = 0
  · rw [he0, mul_zero]
    exact (Real.exp_pos _).le
  · have hpos : 0 < e n := lt_of_le_of_ne (hnonneg n) (Ne.symm he0)
    have hterm : errTerm (e n) n = ENNReal.ofReal (-(Real.log (e n)) / (n : ℝ)) := by
      simp [errTerm, he0]
    rw [hterm] at hn
    have hq0 : 0 ≤ -(Real.log (e n)) / (n : ℝ) := by
      by_contra hneg
      have h0 : ENNReal.ofReal (-(Real.log (e n)) / (n : ℝ)) = 0 :=
        ENNReal.ofReal_of_nonpos (le_of_not_ge hneg)
      rw [h0] at hn
      exact absurd (le_bot_iff.mp hn) (ne_of_gt (ENNReal.ofReal_pos.mpr ha'0))
    have hlog : a' ≤ -(Real.log (e n)) / (n : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff hq0).mp hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hlog' : a' * (n : ℝ) ≤ -(Real.log (e n)) := by
      have h := mul_le_mul_of_nonneg_right hlog hnpos.le
      rwa [div_mul_cancel₀ _ hnpos.ne'] at h
    have he_le : e n ≤ Real.exp (-(a' * (n : ℝ))) := by
      calc e n = Real.exp (Real.log (e n)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (-(a' * (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    calc (2 : ℝ) ^ ((n : ℝ) * a) * e n
        ≤ (2 : ℝ) ^ ((n : ℝ) * a) * Real.exp (-(a' * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left he_le (by positivity)
      _ = Real.exp (-((n : ℝ) * (a' - a * Real.log 2))) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
          congr 1
          ring

/-- The scaled error `2^{na} ε_n` tends to zero. -/
theorem tendsto_scaled_of_errExponent {e : ℕ → ℝ} {γ' a a' : ℝ}
    (hnonneg : ∀ n, 0 ≤ e n) (hexp : ENNReal.ofReal γ' ≤ errExponent e)
    (ha'0 : 0 < a') (ha' : a * Real.log 2 < a') (ha'γ : a' < γ') :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) * a) * e n) atTop (𝓝 0) := by
  have hpos : 0 < a' - a * Real.log 2 := by linarith
  have hlin : Tendsto (fun n : ℕ => (n : ℝ) * (a' - a * Real.log 2)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hpos
  have hexp0 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * (a' - a * Real.log 2))))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hlin)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0 ?_ ?_
  · filter_upwards with n
    exact mul_nonneg (by positivity) (hnonneg n)
  · filter_upwards [eventually_scaled_le_of_errExponent hnonneg hexp ha'0 ha'γ] with n hn
    exact hn

/-! ## The `E_C` toolkit: Winter's bound and the cost accounting -/

/-- Binary entropy in bits, the paper's `h_2`. -/
def binaryEntropyBits (t : ℝ) : ℝ :=
  Decoupling.Probability.binaryEntropy t / Real.log 2

theorem continuous_binaryEntropyBits : Continuous binaryEntropyBits := by
  unfold binaryEntropyBits
  refine Continuous.div_const ?_ _
  unfold Decoupling.Probability.binaryEntropy
  exact (Real.continuous_mul_log.add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).neg

@[simp]
theorem binaryEntropyBits_zero : binaryEntropyBits 0 = 0 := by
  simp [binaryEntropyBits, Decoupling.Probability.binaryEntropy_zero]

/-- The paper's `x_n = ½‖σ − τ‖₁`. -/
def winterX {X : Type} [Fintype X] [DecidableEq X] (σ τ : State X) : ℝ :=
  traceNorm (σ.matrix - τ.matrix) / 2

/-- The paper's `y_n = √(x_n(2 − x_n))`. -/
def winterY (x : ℝ) : ℝ :=
  Real.sqrt (x * (2 - x))

/-- Winter's continuity bound for the entanglement cost in the form quoted in
the manuscript: `2 y n log d + (1 + y) h₂(y/(1+y))`. -/
def winterBound (d n : ℕ) (x : ℝ) : ℝ :=
  2 * winterY x * (n : ℝ) * (Real.log (d : ℝ) / Real.log 2) +
    (1 + winterY x) * binaryEntropyBits (winterY x / (1 + winterY x))

/-- Winter's bound is `o(n)` when the trace-norm distance tends to zero. -/
theorem tendsto_winterBound_div {d : ℕ} {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => winterBound d n (x n) / (n : ℝ)) atTop (𝓝 0) := by
  have hprod : Tendsto (fun n : ℕ => x n * (2 - x n)) atTop (𝓝 0) := by
    simpa using hx.mul (tendsto_const_nhds.sub hx)
  have hy : Tendsto (fun n : ℕ => winterY (x n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, winterY, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hprod
  have hrat : Tendsto (fun n : ℕ => winterY (x n) / (1 + winterY (x n))) atTop (𝓝 0) := by
    simpa only [Pi.div_def, add_zero, zero_div] using
      hy.div (tendsto_const_nhds.add hy) (by norm_num)
  have hh : Tendsto (fun n : ℕ => binaryEntropyBits (winterY (x n) / (1 + winterY (x n))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, binaryEntropyBits_zero] using
      (continuous_binaryEntropyBits.tendsto 0).comp hrat
  have hu : Tendsto (fun n : ℕ => (1 + winterY (x n)) *
      binaryEntropyBits (winterY (x n) / (1 + winterY (x n)))) atTop (𝓝 0) := by
    simpa only [Pi.mul_def, add_zero, mul_zero] using (tendsto_const_nhds.add hy).mul hh
  have hterm1 : Tendsto (fun n : ℕ => 2 * winterY (x n) *
      (Real.log (d : ℝ) / Real.log 2)) atTop (𝓝 0) := by
    simpa using (hy.const_mul 2).mul_const (Real.log (d : ℝ) / Real.log 2)
  have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have hterm2 : Tendsto (fun n : ℕ => (1 + winterY (x n)) *
      binaryEntropyBits (winterY (x n) / (1 + winterY (x n))) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Pi.mul_def, mul_one_div, mul_zero] using hu.mul hdiv
  have hsum : Tendsto (fun n : ℕ => 2 * winterY (x n) *
      (Real.log (d : ℝ) / Real.log 2) +
      (1 + winterY (x n)) * binaryEntropyBits (winterY (x n) / (1 + winterY (x n))) /
        (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Pi.add_def, add_zero] using hterm1.add hterm2
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  simp only [winterBound]
  field_simp [hnpos]

/-- Eq. `sm:eq:cost-account` divided by `n` and taken in the lower limit: if the
protocol turns `ξ^⊗n` into `ρ^⊗n` with vanishing trace-norm error, then
`liminf b_n/n ≥ E_C(ρ) − E_C(ξ)`. -/
theorem cost_accounting_liminf {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ ξ : State (Prod a b)) {schedule : ℕ → ℕ}
    (P : ProtocolSequence (a := a) (b := b) schedule)
    (hconv : Tendsto (fun n : ℕ => traceNorm
      (((effectiveChannel (schedule n) (P n)).applyState (ξ.tensorPowerBipartite n)).matrix -
        (ρ.tensorPowerBipartite n).matrix)) atTop (𝓝 0))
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
        winterBound (min (Fintype.card a) (Fintype.card b)) n (winterX σ τ)) :
    ENNReal.ofReal ((entanglementCost ρ).toReal - (entanglementCost ξ).toReal) ≤
      liminf (budgetRate schedule) atTop := by
  set d := min (Fintype.card a) (Fintype.card b)
  have hx : Tendsto (fun n : ℕ => winterX ((effectiveChannel (schedule n) (P n)).applyState
      (ξ.tensorPowerBipartite n)) (ρ.tensorPowerBipartite n)) atTop (𝓝 0) := by
    simpa [winterX] using hconv.div_const 2
  have hB : Tendsto (fun n : ℕ => winterBound d n (winterX
      ((effectiveChannel (schedule n) (P n)).applyState (ξ.tensorPowerBipartite n))
      (ρ.tensorPowerBipartite n)) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_winterBound_div hx
  set c : ℝ := (entanglementCost ρ).toReal - (entanglementCost ξ).toReal
  rw [le_liminf_iff]
  intro y hy
  by_cases hc0 : 0 ≤ c
  · have hy_top : y ≠ ⊤ := by
      rw [← lt_top_iff_ne_top]
      exact lt_of_lt_of_le hy le_top
    have hy_eq : ENNReal.ofReal y.toReal = y := ENNReal.ofReal_toReal hy_top
    have hyc : y.toReal < c := by
      have h := (ENNReal.toReal_lt_toReal hy_top ENNReal.ofReal_ne_top).mpr hy
      rwa [ENNReal.toReal_ofReal hc0] at h
    set q : ℝ := (y.toReal + c) / 2 with hq_def
    have hq0 : 0 < q := by linarith [hq_def, ENNReal.toReal_nonneg (a := y)]
    have hq : y.toReal < q := by linarith [hq_def]
    have hqc : q < c := by linarith [hq_def]
    have hyq : y < ENNReal.ofReal q := by
      rw [← hy_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hq0).mpr hq
    have hgap : 0 < c - q := by linarith
    have hBev : ∀ᶠ n : ℕ in atTop, winterBound d n (winterX
        ((effectiveChannel (schedule n) (P n)).applyState (ξ.tensorPowerBipartite n))
        (ρ.tensorPowerBipartite n)) / (n : ℝ) < c - q :=
      hB.eventually (Iio_mem_nhds hgap)
    filter_upwards [hBev, eventually_ge_atTop (1 : ℕ)] with n hBn hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hBn' : winterBound d n (winterX ((effectiveChannel (schedule n) (P n)).applyState
        (ξ.tensorPowerBipartite n)) (ρ.tensorPowerBipartite n)) <
        (c - q) * (n : ℝ) := (div_lt_iff₀ hnpos).mp hBn
    have hcost : (n : ℝ) * (entanglementCost ρ).toReal ≤
        (n : ℝ) * (entanglementCost ξ).toReal + (schedule n : ℝ) +
          winterBound d n (winterX ((effectiveChannel (schedule n) (P n)).applyState
            (ξ.tensorPowerBipartite n)) (ρ.tensorPowerBipartite n)) := by
      have hw := hWinter n ((effectiveChannel (schedule n) (P n)).applyState
        (ξ.tensorPowerBipartite n)) (ρ.tensorPowerBipartite n)
      have hw' : (entanglementCost (ρ.tensorPowerBipartite n)).toReal ≤
          (entanglementCost ((effectiveChannel (schedule n) (P n)).applyState
            (ξ.tensorPowerBipartite n))).toReal +
            winterBound d n (winterX ((effectiveChannel (schedule n) (P n)).applyState
              (ξ.tensorPowerBipartite n)) (ρ.tensorPowerBipartite n)) := by
        linarith [(abs_le.mp hw).1]
      have hA : (entanglementCost ((effectiveChannel (schedule n) (P n)).applyState
          (ξ.tensorPowerBipartite n))).toReal ≤
          (entanglementCost (ξ.tensorPowerBipartite n)).toReal + (schedule n : ℝ) := by
        have hm := (hMono n (schedule n) (P n) (ξ.tensorPowerBipartite n)).trans
          (hSub n (schedule n) (ξ.tensorPowerBipartite n))
        have hfin' : entanglementCost (ξ.tensorPowerBipartite n) + (schedule n : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr
            ⟨hfin (TensorPower a n) (TensorPower b n) (ξ.tensorPowerBipartite n),
              ENNReal.natCast_ne_top _⟩
        have h := ENNReal.toReal_mono hfin' hm
        rwa [ENNReal.toReal_add (hfin (TensorPower a n) (TensorPower b n)
          (ξ.tensorPowerBipartite n)) (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast] at h
      have hR : (entanglementCost (ρ.tensorPowerBipartite n)).toReal =
          (n : ℝ) * (entanglementCost ρ).toReal := by
        have h := congrArg ENNReal.toReal (hAdd ρ n hn1)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
      have hX : (entanglementCost (ξ.tensorPowerBipartite n)).toReal =
          (n : ℝ) * (entanglementCost ξ).toReal := by
        have h := congrArg ENNReal.toReal (hAdd ξ n hn1)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
      linarith
    have hsc : (n : ℝ) * c - winterBound d n (winterX
        ((effectiveChannel (schedule n) (P n)).applyState (ξ.tensorPowerBipartite n))
        (ρ.tensorPowerBipartite n)) ≤ (schedule n : ℝ) := by
      have hcn : (n : ℝ) * c = (n : ℝ) * (entanglementCost ρ).toReal -
          (n : ℝ) * (entanglementCost ξ).toReal := by
        simp only [c]
        ring
      linarith
    have hmulq : (c - q) * (n : ℝ) = (n : ℝ) * c - (n : ℝ) * q := by ring
    have hsc2 : (n : ℝ) * q < (schedule n : ℝ) := by linarith
    have hle : ENNReal.ofReal q ≤ budgetRate schedule n := by
      rw [budgetRate, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hnpos.ne'))
        (Or.inl (ENNReal.natCast_ne_top n)), ← ENNReal.ofReal_natCast n,
        ← ENNReal.ofReal_mul hq0.le, mul_comm q (n : ℝ),
        ← ENNReal.ofReal_natCast (schedule n)]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hsc2)
    exact hyq.trans_le hle
  · rw [ENNReal.ofReal_of_nonpos (by linarith)] at hy
    exact absurd hy (not_lt_of_ge (by simp))

/-! ## The strict case `D(ξ‖ρ) < γ` -/

/-- The flagged extension turns the error exponent into
`‖ℒ_n(ξ^⊗n) − ρ^⊗n‖₁ → 0`, for any error sequence `e` that dominates the
extension error of the flagged extension. -/
private theorem tendsto_traceNorm_effectiveChannel_sub_of_flagged
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ ξ : State (Prod a b)) {a₀ a' γ : ℝ} {schedule : ℕ → ℕ}
    (P : ProtocolSequence (a := a) (b := b) schedule)
    (T : ∀ n : ℕ, CMatrix (Prod (TensorPower a n) (TensorPower b n)))
    (hT : ∀ n : ℕ, (T n).PosSemidef)
    (hc : ∀ n : ℕ, 0 < componentScale n a₀)
    (hle : ∀ n : ℕ, (componentScale n a₀ : ℂ) • T n ≤ (ρ.tensorPowerBipartite n).matrix)
    (hconvT : Tendsto (fun n : ℕ => traceNorm (T n - (ξ.tensorPowerBipartite n).matrix))
      atTop (𝓝 0))
    (e : ℕ → ℝ) (hnonneg : ∀ n, 0 ≤ e n)
    (he : ∀ n : ℕ, extensionError (effectiveChannel (schedule n) (P n))
      (ρ.tensorPowerBipartite n)
      (flaggedExtension (ρ.tensorPowerBipartite n) (componentScale n a₀) (T n) (hc n).le
        (hT n) (hle n)) ≤ e n)
    (hexp : ENNReal.ofReal (γ * Real.log 2) ≤ errExponent e)
    (ha'0 : 0 < a') (ha' : a₀ * Real.log 2 < a') (ha'γ : a' < γ * Real.log 2) :
    Tendsto (fun n : ℕ => traceNorm
      (((effectiveChannel (schedule n) (P n)).applyState (ξ.tensorPowerBipartite n)).matrix -
        (ρ.tensorPowerBipartite n).matrix)) atTop (𝓝 0) := by
  have hmain : ∀ n : ℕ, traceNorm
      (((effectiveChannel (schedule n) (P n)).applyState (ξ.tensorPowerBipartite n)).matrix -
        (ρ.tensorPowerBipartite n).matrix) ≤
      (2 : ℝ) ^ ((n : ℝ) * a₀) * e n + 2 * traceNorm (T n - (ξ.tensorPowerBipartite n).matrix) := by
    intro n
    have h := traceNorm_map_sub_state_le (effectiveChannel (schedule n) (P n))
      (ρ.tensorPowerBipartite n) (ξ.tensorPowerBipartite n) (hc n) (hT n) (hle n)
    have h' : (componentScale n a₀)⁻¹ * extensionError (effectiveChannel (schedule n) (P n))
        (ρ.tensorPowerBipartite n)
        (flaggedExtension (ρ.tensorPowerBipartite n) (componentScale n a₀) (T n) (hc n).le
          (hT n) (hle n)) ≤ (2 : ℝ) ^ ((n : ℝ) * a₀) * e n := by
      rw [componentScale_inv]
      exact mul_le_mul_of_nonneg_left (he n) (by positivity)
    change traceNorm ((effectiveChannel (schedule n) (P n)).map
      (ξ.tensorPowerBipartite n).matrix - (ρ.tensorPowerBipartite n).matrix) ≤ _
    linarith
  have hscaled := tendsto_scaled_of_errExponent hnonneg hexp ha'0 ha' ha'γ
  have hbound : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) * a₀) * e n +
      2 * traceNorm (T n - (ξ.tensorPowerBipartite n).matrix)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using hscaled.add (hconvT.const_mul 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun n => traceNorm_nonneg _)
    (Eventually.of_forall hmain)

/-- The strict case of Theorem `sm:thm:converse`: if `D(ξ‖ρ) < γ`, every
protocol sequence with error exponent at least `γ · log 2` nats (the paper's
exponent `γ` in bits) satisfies
`liminf b_n/n ≥ E_C(ρ) − E_C(ξ)`. -/
theorem reliabilityConverse_strict {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ ξ : State (Prod a b)) {D : ℝ} (hD : ξ.relativeEntropy ρ = (D : EReal))
    {γ : ℝ} (hγ : 0 < γ) (hDγ : D < γ) {schedule : ℕ → ℕ}
    (P : ProtocolSequence (a := a) (b := b) schedule)
    (hP : ProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) schedule P)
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
        winterBound (min (Fintype.card a) (Fintype.card b)) n (winterX σ τ)) :
    ENNReal.ofReal ((entanglementCost ρ).toReal - (entanglementCost ξ).toReal) ≤
      liminf (budgetRate schedule) atTop := by
  obtain ⟨a₀, ha₀, ha₀γ⟩ : ∃ a₀ : ℝ, D < a₀ ∧ a₀ < γ := exists_between hDγ
  have h1 : max (a₀ * Real.log 2) 0 < γ * Real.log 2 :=
    max_lt (mul_lt_mul_of_pos_right ha₀γ (Real.log_pos (by norm_num))) (by positivity)
  obtain ⟨a', ha', ha'γ⟩ : ∃ a' : ℝ, max (a₀ * Real.log 2) 0 < a' ∧ a' < γ * Real.log 2 :=
    exists_between h1
  have ha'0 : 0 < a' := lt_of_le_of_lt (le_max_right _ _) ha'
  have ha'' : a₀ * Real.log 2 < a' := lt_of_le_of_lt (le_max_left _ _) ha'
  obtain ⟨T, hT, hle, _, hconvT⟩ := exists_prescribedComponent_sequence_bipartite ξ ρ hD ha₀
  have hconv := tendsto_traceNorm_effectiveChannel_sub_of_flagged ρ ξ P T hT
    (fun n => componentScale_pos n a₀) hle hconvT
    (fun n => protocolError (schedule n) (P n) (ρ.tensorPowerBipartite n))
    (fun n => protocolError_nonneg _ _ _)
    (fun n => extensionError_le_canonicalPurificationError (effectiveChannel (schedule n) (P n))
      (ρ.tensorPowerBipartite n) _
      (flaggedExtension_marginalB (ρ.tensorPowerBipartite n) (componentScale n a₀) (T n)
        (componentScale_pos n a₀).le (hT n) (hle n)))
    hP.le_errExponent ha'0 ha'' ha'γ
  exact cost_accounting_liminf ρ ξ P hconv hfin hAdd hMono hSub hWinter

/-! ## The paper's `L_ρ(γ)` and the boundary case `D(ξ‖ρ) = γ` -/

/-- Convex mixture `(1 − t) ξ + t ρ` of two states. -/
def mixState {X : Type} [Fintype X] [DecidableEq X] (t : ℝ) (ξ ρ : State X)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : State X where
  matrix := ((1 - t : ℝ) : ℂ) • ξ.matrix + ((t : ℝ) : ℂ) • ρ.matrix
  pos := by
    have h1 : (0 : ℂ) ≤ ((1 - t : ℝ) : ℂ) := by exact_mod_cast (by linarith : 0 ≤ 1 - t)
    have h2 : (0 : ℂ) ≤ ((t : ℝ) : ℂ) := by exact_mod_cast ht0
    exact (ξ.pos.smul h1).add (ρ.pos.smul h2)
  trace_eq_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ξ.trace_eq_one, ρ.trace_eq_one,
      smul_eq_mul, smul_eq_mul]
    push_cast
    ring

private lemma exists_real_of_nonneg_le {x : EReal} {r : ℝ} (h0 : 0 ≤ x) (hr : x ≤ (r : EReal)) :
    ∃ y : ℝ, x = (y : EReal) ∧ 0 ≤ y ∧ y ≤ r := by
  cases x using EReal.rec with
  | bot => exact absurd h0 (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe y => exact ⟨y, rfl, EReal.coe_le_coe_iff.mp h0, EReal.coe_le_coe_iff.mp hr⟩
  | top => exact absurd hr (not_le_of_gt (EReal.coe_lt_top r))

/-- The paper's `L_ρ(γ) = E_C(ρ) − min_{ξ : D(ξ‖ρ) ≤ γ} E_C(ξ)` (Eq.
`sm:eq:converse`, Eq. `eq:rare`), with the infimum over the feasible states.
`γ` is measured in bits, like `State.relativeEntropy`. For `0 ≤ γ`, the set of
feasible states is nonempty (`ρ` is feasible, since `D(ρ‖ρ) = 0`) and bounded
below by `0`, so the infimum is the genuine one. The main theorems assume that
all entanglement costs are finite, making these `toReal` values the intended
real costs; outside that domain this total definition uses the standard
`toReal`/`sInf` conventions. -/
def reliabilityCost {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (γ : ℝ) : ℝ :=
  (entanglementCost ρ).toReal -
    sInf {r : ℝ | ∃ ξ : State (Prod a b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
      r = (entanglementCost ξ).toReal}

/-- At `γ = 0` the only feasible state is `ρ` (faithfulness of `D`), so
`L_ρ(0) = 0`. -/
theorem reliabilityCost_zero {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b))
    (hDnonneg : ∀ ξ : State (Prod a b), (0 : EReal) ≤ ξ.relativeEntropy ρ)
    (hFaith : ∀ ξ : State (Prod a b), ξ.relativeEntropy ρ = 0 → ξ = ρ) :
    reliabilityCost ρ 0 = 0 := by
  have hset : {r : ℝ | ∃ ξ : State (Prod a b), ξ.relativeEntropy ρ ≤ 0 ∧
      r = (entanglementCost ξ).toReal} = {(entanglementCost ρ).toReal} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      have h0 : ξ.relativeEntropy ρ = 0 := le_antisymm hξ (hDnonneg ξ)
      rw [hFaith ξ h0]
    · rintro rfl
      exact ⟨ρ, le_of_eq (Decoupling.Information.relativeEntropy_self ρ), rfl⟩
  simp [reliabilityCost, hset]

/-- From the strict case to the full statement: the boundary case
`D(ξ‖ρ) = γ` follows by applying the strict case to the mixtures
`ξ_t = (1 − t) ξ + t ρ` and letting `t ↓ 0` by continuity of `E_C`, and the
infimum over feasible states is then immediate. -/
private theorem converse_of_strict {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ : State (Prod a b)) {γ : ℝ} (hγ : 0 < γ)
    (Adm : ∀ (schedule : ℕ → ℕ), ProtocolSequence (a := a) (b := b) schedule → Prop)
    (hstrict : ∀ (ξ : State (Prod a b)) (D : ℝ), ξ.relativeEntropy ρ = (D : EReal) → D < γ →
      ∀ (schedule : ℕ → ℕ) (P : ProtocolSequence (a := a) (b := b) schedule), Adm schedule P →
        ENNReal.ofReal ((entanglementCost ρ).toReal - (entanglementCost ξ).toReal) ≤
          liminf (budgetRate schedule) atTop)
    (hDnonneg : ∀ ξ : State (Prod a b), (0 : EReal) ≤ ξ.relativeEntropy ρ)
    (hConvD : ∀ (ξ : State (Prod a b)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      (mixState t ξ ρ ht0 ht1).relativeEntropy ρ ≤ (1 - t) * ξ.relativeEntropy ρ)
    (hCont : ∀ (ξ : State (Prod a b)) (ε : ℝ), 0 < ε →
      ∃ δ : ℝ, ∃ (hδ : 0 < δ ∧ δ ≤ 1), ∀ (t : ℝ) (ht0 : 0 < t) (htδ : t < δ),
        |(entanglementCost (mixState t ξ ρ ht0.le (htδ.le.trans hδ.2))).toReal -
          (entanglementCost ξ).toReal| < ε)
    {schedule : ℕ → ℕ} (P : ProtocolSequence (a := a) (b := b) schedule) (hP : Adm schedule P) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ liminf (budgetRate schedule) atTop := by
  have hξ_bound : ∀ ξ : State (Prod a b), ξ.relativeEntropy ρ ≤ (γ : EReal) →
      ENNReal.ofReal ((entanglementCost ρ).toReal - (entanglementCost ξ).toReal) ≤
        liminf (budgetRate schedule) atTop := by
    intro ξ hξ
    obtain ⟨D, hD, _, hDγ⟩ := exists_real_of_nonneg_le (hDnonneg ξ) hξ
    by_cases hlt : D < γ
    · exact hstrict ξ D hD hlt schedule P hP
    · have hDeq : D = γ := le_antisymm hDγ (not_lt.mp hlt)
      have hall : ∀ ε : ℝ, 0 < ε →
          ENNReal.ofReal ((entanglementCost ρ).toReal - (entanglementCost ξ).toReal - ε) ≤
            liminf (budgetRate schedule) atTop := by
        intro ε hε
        obtain ⟨δ, hδ, hcont⟩ := hCont ξ ε hε
        let t := δ / 2
        have ht0 : 0 < t := by
          dsimp [t]
          linarith [hδ.1]
        have htδ : t < δ := by
          dsimp [t]
          linarith [hδ.1]
        have ht1 : t ≤ 1 := le_trans htδ.le hδ.2
        have hconv := hConvD ξ t ht0.le ht1
        rw [hD, hDeq] at hconv
        have hrhs : (1 - (t : EReal)) * (γ : EReal) = (((1 - t) * γ : ℝ) : EReal) := by
          have h1 : (1 - (t : EReal)) = ((1 - t : ℝ) : EReal) :=
            (EReal.coe_sub (1 : ℝ) t).symm
          rw [h1, ← EReal.coe_mul]
        rw [hrhs] at hconv
        obtain ⟨Dt, hDt, _, hDt_le⟩ := exists_real_of_nonneg_le
          (hDnonneg (mixState t ξ ρ ht0.le ht1)) hconv
        have hDlt : Dt < γ := by
          have h1 : (1 - t) * γ < γ := by nlinarith
          linarith
        have hstrict_t := hstrict (mixState t ξ ρ ht0.le ht1) Dt hDt hDlt schedule P hP
        have hcost : (entanglementCost (mixState t ξ ρ ht0.le ht1)).toReal -
            (entanglementCost ξ).toReal < ε := (abs_lt.mp (hcont t ht0 htδ)).2
        have hmono_cost : (entanglementCost ρ).toReal - (entanglementCost ξ).toReal - ε ≤
            (entanglementCost ρ).toReal -
              (entanglementCost (mixState t ξ ρ ht0.le ht1)).toReal := by linarith
        exact le_trans (ENNReal.ofReal_le_ofReal hmono_cost) hstrict_t
      rw [le_liminf_iff]
      intro y hy
      have hy_top : y ≠ ⊤ := by
        rw [← lt_top_iff_ne_top]
        exact lt_of_lt_of_le hy le_top
      have hy_eq : ENNReal.ofReal y.toReal = y := ENNReal.ofReal_toReal hy_top
      set c0 : ℝ := (entanglementCost ρ).toReal - (entanglementCost ξ).toReal with hc0_def
      by_cases hc00 : 0 ≤ c0
      · have hyc : y.toReal < c0 := by
          have h := (ENNReal.toReal_lt_toReal hy_top ENNReal.ofReal_ne_top).mpr hy
          rwa [ENNReal.toReal_ofReal hc00] at h
        have hε : 0 < (c0 - y.toReal) / 2 := by linarith
        have h1 := hall ((c0 - y.toReal) / 2) hε
        rw [le_liminf_iff] at h1
        have hy' : y < ENNReal.ofReal (c0 - (c0 - y.toReal) / 2) := by
          calc
            y = ENNReal.ofReal y.toReal := hy_eq.symm
            _ < ENNReal.ofReal (c0 - (c0 - y.toReal) / 2) :=
              (ENNReal.ofReal_lt_ofReal_iff
                (by linarith [ENNReal.toReal_nonneg (a := y)])).mpr (by linarith)
        exact h1 y hy'
      · rw [ENNReal.ofReal_of_nonpos (by linarith)] at hy
        exact absurd hy (not_lt_of_ge (by simp))
  rw [le_liminf_iff]
  intro y hy
  have hy_top : y ≠ ⊤ := by
    rw [← lt_top_iff_ne_top]
    exact lt_of_lt_of_le hy le_top
  have hy_eq : ENNReal.ofReal y.toReal = y := ENNReal.ofReal_toReal hy_top
  set S : Set ℝ := {r : ℝ | ∃ ξ : State (Prod a b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
      r = (entanglementCost ξ).toReal}
  have hSne : S.Nonempty := ⟨(entanglementCost ρ).toReal, ρ,
    by
      rw [Decoupling.Information.relativeEntropy_self]
      exact_mod_cast hγ.le,
    rfl⟩
  have hSbdd : BddBelow S := ⟨0, by rintro r ⟨ξ, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hrc : reliabilityCost ρ γ = (entanglementCost ρ).toReal - sInf S := rfl
  by_cases hL : 0 ≤ (entanglementCost ρ).toReal - sInf S
  · have hyL : y.toReal < (entanglementCost ρ).toReal - sInf S := by
      have h := (ENNReal.toReal_lt_toReal hy_top ENNReal.ofReal_ne_top).mpr hy
      rwa [hrc, ENNReal.toReal_ofReal hL] at h
    have hinf : sInf S < (entanglementCost ρ).toReal - y.toReal := by linarith
    obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt hSne hinf
    obtain ⟨ξ, hξ, rfl⟩ := hr
    have h1 := hξ_bound ξ hξ
    rw [le_liminf_iff] at h1
    have hy' : y < ENNReal.ofReal ((entanglementCost ρ).toReal -
        (entanglementCost ξ).toReal) := by
      calc
        y = ENNReal.ofReal y.toReal := hy_eq.symm
        _ < ENNReal.ofReal ((entanglementCost ρ).toReal - (entanglementCost ξ).toReal) :=
          (ENNReal.ofReal_lt_ofReal_iff
            (by linarith [ENNReal.toReal_nonneg (a := y)])).mpr (by linarith)
    exact h1 y hy'
  · rw [hrc, ENNReal.ofReal_of_nonpos (by linarith)] at hy
    exact absurd hy (not_lt_of_ge (by simp))

/-- Theorem `sm:thm:converse`: for every `γ > 0` and every adaptive LOCC protocol
sequence whose error exponent is at least `γ · log 2` nats (the paper's exponent
`γ` in bits), the
Bell-pair rate is at least `L_ρ(γ)`. -/
theorem reliabilityConverse {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) {γ : ℝ} (hγ : 0 < γ) {schedule : ℕ → ℕ}
    (P : ProtocolSequence (a := a) (b := b) schedule)
    (hP : ProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) schedule P)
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
    (hConvD : ∀ (ξ : State (Prod a b)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      (mixState t ξ ρ ht0 ht1).relativeEntropy ρ ≤ (1 - t) * ξ.relativeEntropy ρ)
    (hCont : ∀ (ξ : State (Prod a b)) (ε : ℝ), 0 < ε →
      ∃ δ : ℝ, ∃ (hδ : 0 < δ ∧ δ ≤ 1), ∀ (t : ℝ) (ht0 : 0 < t) (htδ : t < δ),
        |(entanglementCost (mixState t ξ ρ ht0.le (htδ.le.trans hδ.2))).toReal -
          (entanglementCost ξ).toReal| < ε) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ liminf (budgetRate schedule) atTop :=
  converse_of_strict ρ hγ (ProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)))
    (fun ξ _D hD hDγ _schedule P hP =>
      reliabilityConverse_strict ρ ξ hD hγ hDγ P hP hfin hAdd hMono hSub hWinter)
    hDnonneg hConvD hCont P hP

/-- Proposition `prop:rare`: `β_ρ(γ) ≥ L_ρ(γ)` for every `γ ≥ 0`.  The
repository's error exponent is measured in nats, so the paper's exponent `γ`
(in bits) enters as `γ · log 2`. -/
theorem reliabilityRate_ge_reliabilityCost {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (γ : ℝ) (hγ : 0 ≤ γ)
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
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) := by
  rcases eq_or_lt_of_le hγ with rfl | hγpos
  · simp [reliabilityCost_zero ρ hDnonneg hFaith]
  · rw [← protocolReliabilityRate_eq_reliabilityRate]
    apply le_protocolReliabilityRate
    intro schedule P hP
    exact (reliabilityConverse ρ hγpos P hP hfin hAdd hMono hSub hWinter hDnonneg hConvD
      hCont).trans liminf_le_limsup

/-- The paper's literal `min` form: if the minimum in Eq. `sm:eq:converse` is
attained at `ξ₀`, then `L_ρ(γ) = E_C(ρ) − E_C(ξ₀)`. -/
theorem reliabilityCost_eq_of_minimizer {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ : State (Prod a b)) (γ : ℝ)
    (hfin : ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (σ : State (Prod A B)), entanglementCost σ ≠ ⊤)
    (ξ₀ : State (Prod a b)) (hξ₀ : ξ₀.relativeEntropy ρ ≤ (γ : EReal))
    (hmin : ∀ ξ : State (Prod a b), ξ.relativeEntropy ρ ≤ (γ : EReal) →
      entanglementCost ξ₀ ≤ entanglementCost ξ) :
    reliabilityCost ρ γ = (entanglementCost ρ).toReal - (entanglementCost ξ₀).toReal := by
  set S : Set ℝ := {r : ℝ | ∃ ξ : State (Prod a b), ξ.relativeEntropy ρ ≤ (γ : EReal) ∧
      r = (entanglementCost ξ).toReal}
  have hleast : IsLeast S (entanglementCost ξ₀).toReal := by
    refine ⟨⟨ξ₀, hξ₀, rfl⟩, ?_⟩
    rintro r ⟨ξ, hξ, rfl⟩
    exact ENNReal.toReal_mono (hfin a b ξ) (hmin ξ hξ)
  change (entanglementCost ρ).toReal - sInf S =
    (entanglementCost ρ).toReal - (entanglementCost ξ₀).toReal
  rw [hleast.csInf_eq]

/-- Proposition `prop:rare` with the paper's `min`: if the infimum over feasible
states is attained at `ξ₀`, then
`β_ρ(γ) ≥ E_C(ρ) − E_C(ξ₀)`. -/
theorem reliabilityRate_ge_of_minimizer {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ : State (Prod a b)) (γ : ℝ) (hγ : 0 ≤ γ)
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
    (ξ₀ : State (Prod a b)) (hξ₀ : ξ₀.relativeEntropy ρ ≤ (γ : EReal))
    (hmin : ∀ ξ : State (Prod a b), ξ.relativeEntropy ρ ≤ (γ : EReal) →
      entanglementCost ξ₀ ≤ entanglementCost ξ) :
    ENNReal.ofReal ((entanglementCost ρ).toReal - (entanglementCost ξ₀).toReal) ≤
      reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) := by
  rw [← reliabilityCost_eq_of_minimizer ρ γ hfin ξ₀ hξ₀ hmin]
  exact reliabilityRate_ge_reliabilityCost ρ γ hγ hfin hAdd hMono hSub hWinter hDnonneg hFaith
    hConvD hCont

/-! ## The one-bit remark (line 1330) -/

/-- Worst-case error over extensions carrying a single classical bit. -/
def oneBitExtensionError {X : Type} [Fintype X] [DecidableEq X] (ℒ : Channel X X)
    (σ : State X) : ℝ :=
  sSup {e | ∃ τ : State (Prod (Fin 2) X), τ.marginalB = σ ∧ e = extensionError ℒ σ τ}

theorem oneBitExtensionError_bddAbove {X : Type} [Fintype X] [DecidableEq X] (ℒ : Channel X X)
    (σ : State X) :
    BddAbove {e | ∃ τ : State (Prod (Fin 2) X), τ.marginalB = σ ∧ e = extensionError ℒ σ τ} := by
  refine ⟨2, ?_⟩
  rintro e ⟨τ, _, rfl⟩
  have h := State.traceNormDistance_le_two
    (((Channel.idChannel (Fin 2)).prod ℒ).applyState τ) (τ.marginalA.prod σ)
  simpa [extensionError, State.traceNormDistance, QIT.traceNormDistance] using h

theorem extensionError_le_oneBitExtensionError {X : Type} [Fintype X] [DecidableEq X]
    (ℒ : Channel X X) (σ : State X) (τ : State (Prod (Fin 2) X)) (hτ : τ.marginalB = σ) :
    extensionError ℒ σ τ ≤ oneBitExtensionError ℒ σ :=
  le_csSup (oneBitExtensionError_bddAbove ℒ σ) ⟨τ, hτ, rfl⟩

theorem oneBitExtensionError_nonneg {X : Type} [Fintype X] [DecidableEq X] (ℒ : Channel X X)
    (σ : State X) : 0 ≤ oneBitExtensionError ℒ σ := by
  have hle : extensionError ℒ σ
      (flaggedExtension σ 1 σ.matrix zero_le_one σ.pos (by simp)) ≤ oneBitExtensionError ℒ σ :=
    extensionError_le_oneBitExtensionError ℒ σ _
      (flaggedExtension_marginalB σ 1 σ.matrix zero_le_one σ.pos (by simp))
  have hnonneg : 0 ≤ extensionError ℒ σ
      (flaggedExtension σ 1 σ.matrix zero_le_one σ.pos (by simp)) := by
    unfold extensionError
    exact traceNorm_nonneg _
  linarith

/-- A protocol sequence is one-bit admissible at exponent `γ` if its errors
measured only on extensions carrying a single classical bit tend to zero with
error exponent at least `γ`. -/
def OneBitProtocolAdmissible {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (γ : ℝ≥0∞) (schedule : ℕ → ℕ)
    (P : ProtocolSequence (a := a) (b := b) schedule) : Prop :=
  Tendsto (fun n => oneBitExtensionError (effectiveChannel (schedule n) (P n))
    (ρ.tensorPowerBipartite n)) atTop (𝓝 0) ∧
    γ ≤ errExponent (fun n => oneBitExtensionError (effectiveChannel (schedule n) (P n))
      (ρ.tensorPowerBipartite n))

/-- The strict case of Theorem `sm:thm:converse` with the error requirement
imposed only on one-bit extensions. -/
theorem reliabilityConverse_oneBit_strict {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ ξ : State (Prod a b)) {D : ℝ} (hD : ξ.relativeEntropy ρ = (D : EReal))
    {γ : ℝ} (hγ : 0 < γ) (hDγ : D < γ) {schedule : ℕ → ℕ}
    (P : ProtocolSequence (a := a) (b := b) schedule)
    (hP : OneBitProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) schedule P)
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
        winterBound (min (Fintype.card a) (Fintype.card b)) n (winterX σ τ)) :
    ENNReal.ofReal ((entanglementCost ρ).toReal - (entanglementCost ξ).toReal) ≤
      liminf (budgetRate schedule) atTop := by
  obtain ⟨a₀, ha₀, ha₀γ⟩ : ∃ a₀ : ℝ, D < a₀ ∧ a₀ < γ := exists_between hDγ
  have h1 : max (a₀ * Real.log 2) 0 < γ * Real.log 2 :=
    max_lt (mul_lt_mul_of_pos_right ha₀γ (Real.log_pos (by norm_num))) (by positivity)
  obtain ⟨a', ha', ha'γ⟩ : ∃ a' : ℝ, max (a₀ * Real.log 2) 0 < a' ∧ a' < γ * Real.log 2 :=
    exists_between h1
  have ha'0 : 0 < a' := lt_of_le_of_lt (le_max_right _ _) ha'
  have ha'' : a₀ * Real.log 2 < a' := lt_of_le_of_lt (le_max_left _ _) ha'
  obtain ⟨T, hT, hle, _, hconvT⟩ := exists_prescribedComponent_sequence_bipartite ξ ρ hD ha₀
  have hconv := tendsto_traceNorm_effectiveChannel_sub_of_flagged ρ ξ P T hT
    (fun n => componentScale_pos n a₀) hle hconvT
    (fun n => oneBitExtensionError (effectiveChannel (schedule n) (P n))
      (ρ.tensorPowerBipartite n))
    (fun n => oneBitExtensionError_nonneg _ _)
    (fun n => extensionError_le_oneBitExtensionError (effectiveChannel (schedule n) (P n))
      (ρ.tensorPowerBipartite n) _ (flaggedExtension_marginalB (ρ.tensorPowerBipartite n)
        (componentScale n a₀) (T n) (componentScale_pos n a₀).le (hT n) (hle n)))
    hP.2 ha'0 ha'' ha'γ
  exact cost_accounting_liminf ρ ξ P hconv hfin hAdd hMono hSub hWinter

/-- The one-bit remark of Theorem `sm:thm:converse` (line 1330): it suffices to
impose the error requirement on extensions carrying a single classical bit. -/
theorem reliabilityConverse_oneBit {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ : State (Prod a b)) {γ : ℝ} (hγ : 0 < γ) {schedule : ℕ → ℕ}
    (P : ProtocolSequence (a := a) (b := b) schedule)
    (hP : OneBitProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)) schedule P)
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
    (hConvD : ∀ (ξ : State (Prod a b)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      (mixState t ξ ρ ht0 ht1).relativeEntropy ρ ≤ (1 - t) * ξ.relativeEntropy ρ)
    (hCont : ∀ (ξ : State (Prod a b)) (ε : ℝ), 0 < ε →
      ∃ δ : ℝ, ∃ (hδ : 0 < δ ∧ δ ≤ 1), ∀ (t : ℝ) (ht0 : 0 < t) (htδ : t < δ),
        |(entanglementCost (mixState t ξ ρ ht0.le (htδ.le.trans hδ.2))).toReal -
          (entanglementCost ξ).toReal| < ε) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ liminf (budgetRate schedule) atTop :=
  converse_of_strict ρ hγ (OneBitProtocolAdmissible ρ (ENNReal.ofReal (γ * Real.log 2)))
    (fun ξ _D hD hDγ _schedule P hP =>
      reliabilityConverse_oneBit_strict ρ ξ hD hγ hDγ P hP hfin hAdd hMono hSub hWinter)
    hDnonneg hConvD hCont P hP

end

end Decoupling.LOCC
