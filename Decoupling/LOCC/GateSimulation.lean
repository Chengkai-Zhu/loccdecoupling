import Decoupling.LOCC.PureStateMajorization
import Decoupling.LOCC.Operational
import Decoupling.LOCC.TeleportationPreparationProtocol
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# LOCC simulation of weak nonlocal gates with a fixed Bell budget

This module formalizes the implementation step of Roadmap A, Lemma
`sm:lem:simulation` (Supplement S5.1, lines 814–852 of the manuscript): a weak
nonlocal gate `e^{iH}` with `H = Σ_j a_j U_j^A ⊗ U_j^B` is implemented by a
trace-preserving LOCC protocol to full trace-norm error `ε` on every joint
input with a reference, using at most `C(S + log₂(1/ε))` Bell pairs in every
run, with `C` independent of the local dimensions and of the number of terms.

## What is proved here

* `rotationGate` and `rotationGate_mem_unitaryGroup`: the elementary gates
  `e^{ix A ⊗ B}` of step 1 of the proof, written in closed form as
  `cos x · 𝕀 + i sin x · (A ⊗ B)`, and their unitarity. The companion module
  `RotationGateExponential` proves the exact matrix-exponential identity.
* `traceNorm_kronecker_conj_sub_le`: the operator-norm-to-trace-norm step of
  step 1 ("the induced joint trace norm error is at most `ε/3` by expanding the
  difference of two unitary conjugations").  Two unitary conjugations that are
  `δ`-close in operator norm differ by at most `2δ` in **full** trace norm on
  every joint input with a finite reference.
* `exists_zeroCost_protocol_of_schmidtMajorizedBy_localPhase`: "within a group,
  pure-state majorization and a local phase give the requested pair
  deterministically" (step 3), consuming the sufficiency direction of issue #6
  (`Decoupling.LOCC.PureStateMajorization.exists_multiRoundLOCC_of_schmidtMajorizedBy`).
* `exists_exact_stockPreparation`: the preparation half of step 4 — any stock
  state on `Prod a (BellHalf budget)` is prepared exactly from the supplied
  `budget` Bell pairs, consuming the repository's exact teleportation-based
  preparation theorem.
* `gateProduct`, `gateAngleSum` and `gateProduct_mem_unitaryGroup`: finite
  products of rotation gates, the quantity `Σ|x| ≤ 2S` of step 1.
* `simulation_by_LOCC`: a **conditional** assembly of the lemma, in the paper's
  notation, with a deterministic physical Bell cap enforced by `effectiveChannel`
  (`Decoupling.LOCC.Operational`). Its two explicit hypotheses are not proved here.

## Explicit hypotheses of the exported theorem

Two pieces of the paper's proof are not proved in this file; they appear as
explicit, fully spelled-out hypotheses of `simulation_by_LOCC`.

* `hLie` — step 1: the Lie product formula together with the expansion of the
  Hermitian part of `H` in Hermitian involutions.  It asserts the existence of a
  finite list of rotation gates with involution factors and total absolute
  angle at most `2S` whose product is `ε/6`-close to `e^{iH}` in operator norm
  (written in the equivalent Loewner form `MᴴM ≤ δ²·𝕀`).  Unitarity of `e^{iH}`
  is proved here from `H.IsHermitian` using
  `NormedSpace.exp_mem_unitary_of_mem_skewAdjoint`.  The Lie product formula
  for a Hamiltonian already in involution form is proved unconditionally in the
  companion module `GateSimulationLie` (Mathlib has no Lie–Trotter product
  formula for matrix exponentials, so the estimates are proved there). The
  involution expansion is proved unconditionally in the companion module
  `GateSimulationInvolution`. The exact identification
  of each closed-form `rotationGate` with its exponential is proved
  unconditionally in `RotationGateExponential`. With the two companion modules
  every ingredient of `hLie` is proved, and the companion module
  `GateSimulationAssembly` combines them: its `simulation_by_LOCC_of_hSim` is the
  theorem below with `hLie` discharged, so that `hSim` is its only hypothesis.
  The conversion of the `ε/6` operator-norm bound into the `ε/3` full
  trace-norm bound on every reference extension **is** proved here
  (`traceNorm_kronecker_conj_sub_le`).
* `hSim` — steps 2–4: the adaptive sign-correction protocol with its doubling
  loop, the group/overflow bookkeeping, the Chernoff and union bounds and the
  Rényi-entropy truncation of the stock prepared from Bell pairs by
  majorization.  This is *not* an external result: it is the core construction
  of the lemma.  It is stated as a hypothesis about finite gate lists, with one
  existence-quantified numerical constant `C₁ ≥ 1` shared uniformly by all
  local dimensions, coefficient lists, gate lists and target errors, so that
  the remaining work is identified precisely.  The exported budget constant is
  `3 * C₁`.  Issues #39–#41 track that construction; this module does not close
  issue #17.

No result is hidden inside a definition: the protocol of the conclusion is a
term of the inductive type `MultiRoundLOCC` of `Decoupling.LOCC.Core` (a finite
adaptive two-party tree whose realization is a CPTP channel, with no
postselection), and the number of Bell pairs supplied to every run is the
`budget` of `effectiveChannel`, so the cap is physical rather than a label.
-/


open scoped BigOperators ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator

open QIT

namespace Decoupling.LOCC

noncomputable section

/-! ## Rotation gates by Hermitian involutions -/

/-- The elementary gate `e^{ix A ⊗ B}` of step 1, written without the matrix
exponential: for Hermitian involutions `A² = B² = 𝕀` the exponential series
collapses to `cos x · 𝕀 + i sin x · (A ⊗ B)`. -/
def rotationGate {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a) (B : CMatrix b) :
    CMatrix (Prod a b) :=
  (Real.cos x : ℂ) • 1 + (Complex.I * (Real.sin x : ℂ)) • Matrix.kronecker A B

private lemma add_smul_mul_sub_smul {s : Type} [Fintype s] [DecidableEq s]
    (c d : ℂ) (K : CMatrix s) (hK : K * K = 1) :
    (c • 1 + d • K) * (c • 1 - d • K) = (c * c - d * d) • 1 := by
  have h1 : (c • 1 + d • K) * (c • 1 - d • K) =
      (c • 1 + d • K) * (c • 1) - (c • 1 + d • K) * (d • K) := by rw [Matrix.mul_sub]
  have h2 : (c • 1 + d • K) * (c • 1) = c • (c • 1) + d • (c • K) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one]
  have h3 : (c • 1 + d • K) * (d • K) = c • (d • K) + d • (d • (K * K)) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  rw [h1, h2, h3]
  simp only [smul_smul, hK]
  rw [mul_comm d c]
  have hcancel : (c * c) • (1 : CMatrix s) + (c * d) • K -
      ((c * d) • K + (d * d) • (1 : CMatrix s)) =
      (c * c) • (1 : CMatrix s) - (d * d) • (1 : CMatrix s) := by abel
  rw [hcancel, ← sub_smul]

/-- `e^{ix A ⊗ B}` is unitary for Hermitian involution factors. -/
theorem rotationGate_mem_unitaryGroup {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    rotationGate x A B ∈ Matrix.unitaryGroup (Prod a b) ℂ := by
  have hK : Matrix.kronecker A B * Matrix.kronecker A B = 1 := by
    simp only [Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, hA2, hB2, Matrix.one_kronecker_one]
  have hKherm : (Matrix.kronecker A B)ᴴ = Matrix.kronecker A B := by
    simp only [Matrix.kronecker]
    rw [Matrix.conjTranspose_kronecker]
    have hA' : Aᴴ = A := hA
    have hB' : Bᴴ = B := hB
    rw [hA', hB']
  have hstar₁ : star (Real.cos x : ℂ) = (Real.cos x : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hstar₂ : star (Complex.I * (Real.sin x : ℂ)) =
      -(Complex.I * (Real.sin x : ℂ)) := by
    simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hct : (rotationGate x A B)ᴴ =
      (Real.cos x : ℂ) • 1 - (Complex.I * (Real.sin x : ℂ)) • Matrix.kronecker A B := by
    unfold rotationGate
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hKherm, hstar₁, hstar₂]
    rw [neg_smul, sub_eq_add_neg]
  have htrig : (Real.cos x : ℂ) * (Real.cos x : ℂ) -
      (Complex.I * (Real.sin x : ℂ)) * (Complex.I * (Real.sin x : ℂ)) = 1 := by
    have h := Real.cos_sq_add_sin_sq x
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      (Real.cos x : ℂ) * (Real.cos x : ℂ) -
          (Complex.I * (Real.sin x : ℂ)) * (Complex.I * (Real.sin x : ℂ))
          = (Real.cos x : ℂ) ^ 2 - (Complex.I * Complex.I) * (Real.sin x : ℂ) ^ 2 := by ring
      _ = (Real.cos x : ℂ) ^ 2 + (Real.sin x : ℂ) ^ 2 := by rw [hI]; ring
      _ = ((Real.cos x ^ 2 + Real.sin x ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = 1 := by rw [h]; simp
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hct]
  have h1 := add_smul_mul_sub_smul (Real.cos x : ℂ) (Complex.I * (Real.sin x : ℂ))
    (Matrix.kronecker A B) hK
  unfold rotationGate
  rw [h1, htrig, one_smul]

/-! ## From operator norm to full trace norm on every reference extension -/

private lemma conjTranspose_mul_self_sub_comm {s : Type} [Fintype s] [DecidableEq s]
    (U V : CMatrix s) : (V - U)ᴴ * (V - U) = (U - V)ᴴ * (U - V) := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub]
  noncomm_ring

private lemma smul_le_smul_of_nonneg {s : Type} [Fintype s] [DecidableEq s]
    {c : ℝ} (hc : 0 ≤ c) {A B : CMatrix s} (h : A ≤ B) : c • A ≤ c • B := by
  rw [Matrix.le_iff] at h ⊢
  have hsub : c • B - c • A = c • (B - A) := (smul_sub c B A).symm
  rw [hsub]
  exact h.smul hc

/-- If `MᴴM ≤ δ²·𝕀` then `‖M P‖₁ ≤ δ · Tr P` for every positive semidefinite `P`.
This is the finite-dimensional Hölder bound in the form needed for the
operator-norm-to-trace-norm conversion. -/
private lemma traceNorm_mul_le_of_conjTranspose_mul_self_le
    {s : Type} [Fintype s] [DecidableEq s]
    (P : CMatrix s) (hP : P.PosSemidef) (M : CMatrix s) {δ : ℝ} (hδ : 0 < δ)
    (hM : Mᴴ * M ≤ (δ ^ 2 : ℝ) • (1 : CMatrix s)) :
    traceNorm (M * P) ≤ δ * P.trace.re := by
  classical
  obtain ⟨W, hW⟩ := traceNorm_variational_exists_unitary_abs_trace (M * P)
  let K : CMatrix s := (W : CMatrix s) * M
  have htr : ((M * P) * (W : CMatrix s)).trace = (P * K).trace := by
    calc ((M * P) * (W : CMatrix s)).trace
        = (M * (P * (W : CMatrix s))).trace := by simp only [Matrix.mul_assoc]
      _ = ((P * (W : CMatrix s)) * M).trace := Matrix.trace_mul_comm _ _
      _ = (P * K).trace := by simp only [K, Matrix.mul_assoc]
  have hWstar : (W : CMatrix s)ᴴ * (W : CMatrix s) = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp W.2
    rwa [Matrix.star_eq_conjTranspose] at h
  have hKeq : Kᴴ * K = Mᴴ * M := by
    calc Kᴴ * K = (Mᴴ * (W : CMatrix s)ᴴ) * ((W : CMatrix s) * M) := by
          simp only [K, Matrix.conjTranspose_mul]
      _ = Mᴴ * ((W : CMatrix s)ᴴ * (W : CMatrix s)) * M := by simp only [Matrix.mul_assoc]
      _ = Mᴴ * M := by rw [hWstar, Matrix.mul_one]
  have hK' : (δ⁻¹ • K)ᴴ * (δ⁻¹ • K) ≤ 1 := by
    have hsmul : (δ⁻¹ • K)ᴴ * (δ⁻¹ • K) = (δ⁻¹ * δ⁻¹ : ℝ) • (Kᴴ * K) := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_trivial]
    rw [hsmul, hKeq]
    calc (δ⁻¹ * δ⁻¹ : ℝ) • (Mᴴ * M)
        ≤ (δ⁻¹ * δ⁻¹ : ℝ) • ((δ ^ 2 : ℝ) • (1 : CMatrix s)) :=
            smul_le_smul_of_nonneg (by positivity) hM
      _ = 1 := by
            rw [smul_smul]
            have hδ2 : (δ⁻¹ * δ⁻¹ : ℝ) * δ ^ 2 = 1 := by field_simp
            rw [hδ2, one_smul]
  have habs := posSemidef_trace_mul_contraction_abs_le_trace_re P hP (δ⁻¹ • K) hK'
  have htr2 : (P * K).trace = (δ : ℂ) * (P * (δ⁻¹ • K)).trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
    have hne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    push_cast
    field_simp
  calc traceNorm (M * P)
      = Complex.abs (((M * P) * (W : CMatrix s)).trace) := hW.symm
    _ = Complex.abs ((P * K).trace) := by rw [htr]
    _ = Complex.abs ((δ : ℂ) * (P * (δ⁻¹ • K)).trace) := by rw [htr2]
    _ = δ * Complex.abs ((P * (δ⁻¹ • K)).trace) := by
          simp [Complex.abs, abs_of_pos hδ]
    _ ≤ δ * P.trace.re := mul_le_mul_of_nonneg_left habs hδ.le

private lemma traceNorm_mul_unitary_le {s : Type} [Fintype s] [DecidableEq s]
    (W : Matrix.unitaryGroup s ℂ) (Y : CMatrix s) :
    traceNorm ((W : CMatrix s) * Y) ≤ traceNorm Y := by
  classical
  obtain ⟨V, hV⟩ := traceNorm_variational_exists_unitary_abs_trace ((W : CMatrix s) * Y)
  have htr : (((W : CMatrix s) * Y) * (V : CMatrix s)).trace =
      (Y * ((V * W : Matrix.unitaryGroup s ℂ) : CMatrix s)).trace := by
    calc (((W : CMatrix s) * Y) * (V : CMatrix s)).trace
        = ((W : CMatrix s) * (Y * (V : CMatrix s))).trace := by simp only [Matrix.mul_assoc]
      _ = ((Y * (V : CMatrix s)) * (W : CMatrix s)).trace := Matrix.trace_mul_comm _ _
      _ = (Y * ((V * W : Matrix.unitaryGroup s ℂ) : CMatrix s)).trace := by
            simp only [Matrix.mul_assoc, Submonoid.coe_mul]
  calc traceNorm ((W : CMatrix s) * Y)
      = Complex.abs ((((W : CMatrix s) * Y) * (V : CMatrix s)).trace) := hV.symm
    _ = Complex.abs ((Y * ((V * W : Matrix.unitaryGroup s ℂ) : CMatrix s)).trace) := by rw [htr]
    _ ≤ traceNorm Y := traceNorm_variational_unitary_abs_trace_le Y (V * W)

private lemma traceNorm_le_mul_unitary {s : Type} [Fintype s] [DecidableEq s]
    (W : Matrix.unitaryGroup s ℂ) (Y : CMatrix s) :
    traceNorm Y ≤ traceNorm ((W : CMatrix s) * Y) := by
  classical
  obtain ⟨V, hV⟩ := traceNorm_variational_exists_unitary_abs_trace Y
  have htr : (Y * (V : CMatrix s)).trace =
      (((W : CMatrix s) * Y) * ((V * W⁻¹ : Matrix.unitaryGroup s ℂ) : CMatrix s)).trace := by
    have hinv : ((W⁻¹ : Matrix.unitaryGroup s ℂ) : CMatrix s) * (W : CMatrix s) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
    calc (Y * (V : CMatrix s)).trace
        = ((Y * (V : CMatrix s)) *
            (((W⁻¹ : Matrix.unitaryGroup s ℂ) : CMatrix s) * (W : CMatrix s))).trace := by
            rw [hinv, Matrix.mul_one]
      _ = ((Y * (V : CMatrix s) * ((W⁻¹ : Matrix.unitaryGroup s ℂ) : CMatrix s)) *
            (W : CMatrix s)).trace := by simp only [Matrix.mul_assoc]
      _ = ((W : CMatrix s) * (Y * (V : CMatrix s) *
            ((W⁻¹ : Matrix.unitaryGroup s ℂ) : CMatrix s))).trace := Matrix.trace_mul_comm _ _
      _ = (((W : CMatrix s) * Y) * ((V * W⁻¹ : Matrix.unitaryGroup s ℂ) : CMatrix s)).trace := by
            simp only [Matrix.mul_assoc, Submonoid.coe_mul]
  calc traceNorm Y = Complex.abs ((Y * (V : CMatrix s)).trace) := hV.symm
    _ = Complex.abs ((((W : CMatrix s) * Y) *
          ((V * W⁻¹ : Matrix.unitaryGroup s ℂ) : CMatrix s)).trace) := by rw [htr]
    _ ≤ traceNorm ((W : CMatrix s) * Y) :=
          traceNorm_variational_unitary_abs_trace_le ((W : CMatrix s) * Y) (V * W⁻¹)

private lemma traceNorm_mul_unitary_eq {s : Type} [Fintype s] [DecidableEq s]
    (W : Matrix.unitaryGroup s ℂ) (Y : CMatrix s) :
    traceNorm ((W : CMatrix s) * Y) = traceNorm Y :=
  le_antisymm (traceNorm_mul_unitary_le W Y) (traceNorm_le_mul_unitary W Y)

private lemma traceNorm_unitary_mul_eq {s : Type} [Fintype s] [DecidableEq s]
    (W : Matrix.unitaryGroup s ℂ) (Y : CMatrix s) :
    traceNorm (Y * (W : CMatrix s)) = traceNorm Y := by
  have hct : (Y * (W : CMatrix s))ᴴ = ((W⁻¹ : Matrix.unitaryGroup s ℂ) : CMatrix s) * Yᴴ := by
    rw [Matrix.conjTranspose_mul]
    have hW : (W : CMatrix s)ᴴ = ((W⁻¹ : Matrix.unitaryGroup s ℂ) : CMatrix s) := by
      have h1 : ((W⁻¹ : Matrix.unitaryGroup s ℂ) : CMatrix s) * (W : CMatrix s) = 1 := by
        rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
      have h2 : (W : CMatrix s) * (W : CMatrix s)ᴴ = 1 := by
        have h := Matrix.mem_unitaryGroup_iff.mp W.2
        rwa [Matrix.star_eq_conjTranspose] at h
      calc (W : CMatrix s)ᴴ
          = ((W⁻¹ : Matrix.unitaryGroup s ℂ) : CMatrix s) * (W : CMatrix s) * (W : CMatrix s)ᴴ := by
              rw [h1, Matrix.one_mul]
        _ = ((W⁻¹ : Matrix.unitaryGroup s ℂ) : CMatrix s) *
              ((W : CMatrix s) * (W : CMatrix s)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = ((W⁻¹ : Matrix.unitaryGroup s ℂ) : CMatrix s) := by rw [h2, Matrix.mul_one]
    rw [hW]
  rw [← traceNorm_conjTranspose (Y * (W : CMatrix s)), hct,
    traceNorm_mul_unitary_eq W⁻¹ Yᴴ, traceNorm_conjTranspose]

private lemma kronecker_one_sub {r s : Type} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] (U V : CMatrix s) :
    Matrix.kronecker (1 : CMatrix r) U - Matrix.kronecker (1 : CMatrix r) V =
      Matrix.kronecker (1 : CMatrix r) (U - V) := by
  ext i j
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring

private lemma kronecker_one_conjTranspose_mul_self_le {r s : Type} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] (M : CMatrix s) {δ : ℝ}
    (hM : Mᴴ * M ≤ (δ ^ 2 : ℝ) • (1 : CMatrix s)) :
    (Matrix.kronecker (1 : CMatrix r) M)ᴴ * Matrix.kronecker (1 : CMatrix r) M ≤
      (δ ^ 2 : ℝ) • (1 : CMatrix (Prod r s)) := by
  have hmul : (Matrix.kronecker (1 : CMatrix r) M)ᴴ * Matrix.kronecker (1 : CMatrix r) M =
      Matrix.kronecker (1 : CMatrix r) (Mᴴ * M) := by
    simp only [Matrix.kronecker]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    simp
  rw [hmul]
  rw [Matrix.le_iff] at hM ⊢
  have hsub : (δ ^ 2 : ℝ) • (1 : CMatrix (Prod r s)) -
      Matrix.kronecker (1 : CMatrix r) (Mᴴ * M) =
      Matrix.kronecker (1 : CMatrix r) ((δ ^ 2 : ℝ) • (1 : CMatrix s) - Mᴴ * M) := by
    have h : Matrix.kronecker (1 : CMatrix r) ((δ ^ 2 : ℝ) • (1 : CMatrix s) - Mᴴ * M) =
        Matrix.kronecker (1 : CMatrix r) ((δ ^ 2 : ℝ) • (1 : CMatrix s)) -
          Matrix.kronecker (1 : CMatrix r) (Mᴴ * M) :=
      (kronecker_one_sub ((δ ^ 2 : ℝ) • (1 : CMatrix s)) (Mᴴ * M)).symm
    have h2 : Matrix.kronecker (1 : CMatrix r) ((δ ^ 2 : ℝ) • (1 : CMatrix s)) =
        (δ ^ 2 : ℝ) • (1 : CMatrix (Prod r s)) := by
      dsimp only [Matrix.kronecker]
      rw [Matrix.kronecker_smul, Matrix.one_kronecker_one]
    rw [h, h2]
  rw [hsub]
  exact Matrix.PosSemidef.one.kronecker hM

/-- **Step 1, operator norm to full trace norm.**  Two unitary conjugations that
are `δ`-close in operator norm differ by at most `2δ` in full trace norm on
every joint input with a finite reference.  With `δ = ε/6` this is exactly the
paper's sentence "the induced joint trace norm error is at most `ε/3` by
expanding the difference of two unitary conjugations". -/
theorem traceNorm_kronecker_conj_sub_le {r s : Type} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] (U V : CMatrix s)
    (hU : U ∈ Matrix.unitaryGroup s ℂ) (hV : V ∈ Matrix.unitaryGroup s ℂ)
    {δ : ℝ} (hδ : 0 < δ)
    (hM : (U - V)ᴴ * (U - V) ≤ (δ ^ 2 : ℝ) • (1 : CMatrix s))
    (τ : State (Prod r s)) :
    traceNorm (Matrix.kronecker (1 : CMatrix r) U * τ.matrix *
        (Matrix.kronecker (1 : CMatrix r) U)ᴴ -
      Matrix.kronecker (1 : CMatrix r) V * τ.matrix *
        (Matrix.kronecker (1 : CMatrix r) V)ᴴ) ≤ 2 * δ := by
  classical
  let A : CMatrix (Prod r s) := Matrix.kronecker (1 : CMatrix r) U
  let B : CMatrix (Prod r s) := Matrix.kronecker (1 : CMatrix r) V
  have h1mem : (1 : CMatrix r) ∈ Matrix.unitaryGroup r ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simp
  have hA : A ∈ Matrix.unitaryGroup (Prod r s) ℂ := by
    simpa [A, Matrix.kronecker] using Matrix.kronecker_mem_unitary h1mem hU
  have hB : B ∈ Matrix.unitaryGroup (Prod r s) ℂ := by
    simpa [B, Matrix.kronecker] using Matrix.kronecker_mem_unitary h1mem hV
  let UA : Matrix.unitaryGroup (Prod r s) ℂ := ⟨A, hA⟩
  let UB : Matrix.unitaryGroup (Prod r s) ℂ := ⟨B, hB⟩
  have hUAco : (UA : CMatrix (Prod r s)) = A := rfl
  have hUBco : (UB : CMatrix (Prod r s)) = B := rfl
  have hUAinv : Aᴴ = ((UA⁻¹ : Matrix.unitaryGroup (Prod r s) ℂ) : CMatrix (Prod r s)) := by
    have h1 : ((UA⁻¹ : Matrix.unitaryGroup (Prod r s) ℂ) : CMatrix (Prod r s)) *
        (UA : CMatrix (Prod r s)) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
    have h2 : A * Aᴴ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp hA
      rwa [Matrix.star_eq_conjTranspose] at h
    calc Aᴴ = ((UA⁻¹ : Matrix.unitaryGroup (Prod r s) ℂ) : CMatrix (Prod r s)) *
          (UA : CMatrix (Prod r s)) * Aᴴ := by rw [h1, Matrix.one_mul]
      _ = ((UA⁻¹ : Matrix.unitaryGroup (Prod r s) ℂ) : CMatrix (Prod r s)) * A * Aᴴ := by
          rw [hUAco]
      _ = ((UA⁻¹ : Matrix.unitaryGroup (Prod r s) ℂ) : CMatrix (Prod r s)) * (A * Aᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = ((UA⁻¹ : Matrix.unitaryGroup (Prod r s) ℂ) : CMatrix (Prod r s)) := by
          rw [h2, Matrix.mul_one]
  have hUBinv : Bᴴ = ((UB⁻¹ : Matrix.unitaryGroup (Prod r s) ℂ) : CMatrix (Prod r s)) := by
    have h1 : ((UB⁻¹ : Matrix.unitaryGroup (Prod r s) ℂ) : CMatrix (Prod r s)) *
        (UB : CMatrix (Prod r s)) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
    have h2 : B * Bᴴ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp hB
      rwa [Matrix.star_eq_conjTranspose] at h
    calc Bᴴ = ((UB⁻¹ : Matrix.unitaryGroup (Prod r s) ℂ) : CMatrix (Prod r s)) *
          (UB : CMatrix (Prod r s)) * Bᴴ := by rw [h1, Matrix.one_mul]
      _ = ((UB⁻¹ : Matrix.unitaryGroup (Prod r s) ℂ) : CMatrix (Prod r s)) * B * Bᴴ := by
          rw [hUBco]
      _ = ((UB⁻¹ : Matrix.unitaryGroup (Prod r s) ℂ) : CMatrix (Prod r s)) * (B * Bᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = ((UB⁻¹ : Matrix.unitaryGroup (Prod r s) ℂ) : CMatrix (Prod r s)) := by
          rw [h2, Matrix.mul_one]
  have hX : τ.matrixᴴ = τ.matrix := τ.pos.isHermitian
  have hAB : (A - B)ᴴ * (A - B) ≤ (δ ^ 2 : ℝ) • (1 : CMatrix (Prod r s)) := by
    have hsub : A - B = Matrix.kronecker (1 : CMatrix r) (U - V) := kronecker_one_sub U V
    rw [hsub]
    exact kronecker_one_conjTranspose_mul_self_le (U - V) hM
  have hbound : traceNorm ((A - B) * τ.matrix) ≤ δ := by
    have h := traceNorm_mul_le_of_conjTranspose_mul_self_le τ.matrix τ.pos (A - B) hδ hAB
    have htr : (Matrix.trace τ.matrix).re = 1 := by
      have ht := congrArg Complex.re τ.trace_eq_one
      simpa using ht
    rw [htr, mul_one] at h
    exact h
  have hterm1 : traceNorm ((A - B) * τ.matrix * Aᴴ) ≤ δ := by
    rw [hUAinv, traceNorm_unitary_mul_eq UA⁻¹ ((A - B) * τ.matrix)]
    exact hbound
  have hterm2 : traceNorm (B * τ.matrix * (A - B)ᴴ) ≤ δ := by
    rw [← traceNorm_conjTranspose (B * τ.matrix * (A - B)ᴴ)]
    have hct : (B * τ.matrix * (A - B)ᴴ)ᴴ = (A - B) * τ.matrix * Bᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX,
        Matrix.mul_assoc]
    rw [hct, hUBinv, traceNorm_unitary_mul_eq UB⁻¹ ((A - B) * τ.matrix)]
    exact hbound
  have hsplit : A * τ.matrix * Aᴴ - B * τ.matrix * Bᴴ =
      (A - B) * τ.matrix * Aᴴ + B * τ.matrix * (A - B)ᴴ := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  calc traceNorm (A * τ.matrix * Aᴴ - B * τ.matrix * Bᴴ)
      = traceNorm ((A - B) * τ.matrix * Aᴴ + B * τ.matrix * (A - B)ᴴ) := by rw [hsplit]
    _ ≤ traceNorm ((A - B) * τ.matrix * Aᴴ) + traceNorm (B * τ.matrix * (A - B)ᴴ) :=
          traceNorm_add_le _ _
    _ ≤ δ + δ := add_le_add hterm1 hterm2
    _ = 2 * δ := by ring

/-! ## Majorization and a local phase (consuming issue #6) -/

/-- Conjugation by a unitary matrix, as a CPTP channel. -/
def unitaryChannel {s : Type} [Fintype s] [DecidableEq s] (U : CMatrix s)
    (hU : U ∈ Matrix.unitaryGroup s ℂ) : Channel s s where
  map := MatrixMap.ofKraus (fun _ : PUnit.{1} => U)
  completelyPositive := MatrixMap.ofKraus_completelyPositive _
  tracePreserving := by
    apply MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one
    simp only [MatrixMap.krausAdjoint, Finset.univ_unique, Finset.sum_singleton]
    rw [Matrix.mul_one, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU]
  mapsPositive := MatrixMap.ofKraus_mapsPositive _

@[simp] theorem unitaryChannel_map {s : Type} [Fintype s] [DecidableEq s] (U : CMatrix s)
    (hU : U ∈ Matrix.unitaryGroup s ℂ) (X : CMatrix s) :
    (unitaryChannel U hU).map X = U * X * Uᴴ := by
  simp [unitaryChannel, MatrixMap.ofKraus, Finset.univ_unique]

/-- **Step 3, "pure-state majorization and a local phase".**  If the sorted
Schmidt probability vector of `ψ` is majorized by that of `φ`, then `ψ` is
converted deterministically into `(𝕀 ⊗ V) φ` by a zero-Bell-cost finite
adaptive LOCC tree, for any unitary `V` on Bob's output.  The majorization
input is consumed from issue #6
(`exists_multiRoundLOCC_of_schmidtMajorizedBy`); only the local phase is added
here. -/
theorem exists_zeroCost_protocol_of_schmidtMajorizedBy_localPhase
    {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (ψ : PureVector (Prod a b)) (φ : PureVector (Prod c d))
    (h : SchmidtMajorizedBy ψ φ) (V : CMatrix d) (hV : V ∈ Matrix.unitaryGroup d ℂ) :
    ∃ P : MultiRoundLOCC a b c d,
      P.maxBellCost = 0 ∧
      P.realization.applyState ψ.state =
        ((Channel.idChannel c).prod (unitaryChannel V hV)).applyState φ.state := by
  obtain ⟨P, hP0, hP⟩ := exists_multiRoundLOCC_of_schmidtMajorizedBy ψ φ h
  refine ⟨P.postprocessBob (unitaryChannel V hV), ?_, ?_⟩
  · rw [MultiRoundLOCC.postprocessBob_maxBellCost, hP0]
  · have hmat : P.realization.map ψ.state.matrix = φ.state.matrix := congrArg State.matrix hP
    apply State.ext
    simp only [Channel.applyState]
    rw [MultiRoundLOCC.postprocessBob_realization_map]
    simp only [LinearMap.comp_apply]
    rw [hmat]

/-! ## Preparation of the stock from Bell pairs (step 4) -/

/-- **Step 4, preparation of the stock.**  Every state on `Prod a (BellHalf budget)`
— in particular the product of the reserved weak pairs, whose Bob register is
`budget` qubits — is prepared exactly, for every input, from the `budget`
supplied Bell pairs: the physical effective channel is the replacer `ρ`, and the
tree itself consumes no Bell pair beyond the supplied resource.  This is the
repository's exact teleportation-based preparation theorem
(`teleportationPreparationProtocol_effectiveChannel`) restated for the
gate-simulation stock; what remains of step 4 is the Rényi-entropy truncation
that makes `budget = ⌈C₃M⌉` suffice. -/
theorem exists_exact_stockPreparation {a : Type} [Fintype a] [DecidableEq a]
    (budget : ℕ) (ρ : State (Prod a (BellHalf budget))) :
    ∃ P : MultiRoundLOCC (Prod a (BellHalf budget))
        (Prod (BellHalf budget) (BellHalf budget)) a (BellHalf budget),
      effectiveChannel budget P = Channel.replacer ρ ∧ P.maxBellCost = 0 := by
  refine ⟨teleportationPreparationProtocol (a₀ := a) (b₀ := BellHalf budget) budget ρ,
    teleportationPreparationProtocol_effectiveChannel budget ρ, ?_⟩
  simp [teleportationPreparationProtocol]

/-! ## Finite products of rotation gates -/

/-- One rotation gate `e^{ix A ⊗ B}` of step 1, as data. -/
abbrev Gate (a b : Type) : Type := ℝ × CMatrix a × CMatrix b

/-- The product of a list of rotation gates, in application order: the gate of
the head of the list acts first. -/
def gateProduct {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    List (Gate a b) → CMatrix (Prod a b)
  | [] => 1
  | g :: gs => gateProduct gs * rotationGate g.1 g.2.1 g.2.2

/-- The total absolute angle `Σ|x|` of a gate list, the quantity bounded by `2S`
in step 1. -/
def gateAngleSum {a b : Type} : List (Gate a b) → ℝ
  | [] => 0
  | g :: gs => |g.1| + gateAngleSum gs

/-- A gate list whose factors are Hermitian involutions has a unitary product. -/
theorem gateProduct_mem_unitaryGroup {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (gates : List (Gate a b))
    (hinv : ∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) :
    gateProduct gates ∈ Matrix.unitaryGroup (Prod a b) ℂ := by
  induction gates with
  | nil =>
      rw [gateProduct, Matrix.mem_unitaryGroup_iff]
      simp
  | cons g gs ih =>
      have hg := hinv g List.mem_cons_self
      have hgs : ∀ g' ∈ gs, (g'.2.1).IsHermitian ∧ g'.2.1 * g'.2.1 = 1 ∧
          (g'.2.2).IsHermitian ∧ g'.2.2 * g'.2.2 = 1 :=
        fun g' hg' => hinv g' (List.mem_cons_of_mem g hg')
      have hrot := rotationGate_mem_unitaryGroup g.1 g.2.1 g.2.2 hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
      rw [gateProduct]
      exact Submonoid.mul_mem _ (ih hgs) hrot

/-! ## The simulation lemma -/

/-- **Conditional assembly of Lemma `sm:lem:simulation` (Simulation by LOCC).**
Assume the explicit `hLie` and `hSim` hypotheses below. Let
`H = Σ_{j=1}^D a_j U_j^A ⊗ U_j^B` be Hermitian, with unitary factors, and
`S = Σ_j |a_j|`.  For `0 < ε < 1/2`, a trace-preserving LOCC protocol implements
`e^{iH}` to full trace-norm error at most `ε` on every joint input with a
reference, using at most `⌈C(S + log₂(1/ε))⌉₊` Bell pairs in every run.  The
numerical constant `C` is independent of the local dimensions and of `D`.

The two hypotheses `hLie` and `hSim` are the explicit, fully spelled-out
inputs described in the module documentation: `hLie` is the Lie
product formula of step 1 (with the involution expansion), and `hSim` is the
adaptive sign-correction/overflow/truncation construction of steps 2–4.
Neither hypothesis is proved by this theorem. -/
theorem simulation_by_LOCC
    -- Steps 2–4: the adaptive sign-correction protocol with the doubling loop,
    -- the group/overflow bookkeeping and the Rényi truncation of the stock.
    -- One numerical constant `C₁ ≥ 1` works uniformly for every choice of local
    -- dimensions, coefficient list, gate list and target error.
    (hSim : ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
        (D : ℕ) (coef : Fin D → ℝ) (gates : List (Gate a b)) (δ : ℝ), 0 < δ →
        (∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
          (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) →
        gateAngleSum gates ≤ 2 * (∑ j, |coef j|) →
        ∃ (budget : ℕ)
          (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b),
          budget ≤ ⌈C₁ * (gateAngleSum gates + Real.logb 2 (1 / δ))⌉₊ ∧
          P.maxBellCost ≤ budget ∧
          ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (Prod r (Prod a b))),
            traceNorm ((((Channel.idChannel r).prod
                (effectiveChannel budget P)).applyState τ).matrix -
              Matrix.kronecker (1 : CMatrix r) (gateProduct gates) * τ.matrix *
                (Matrix.kronecker (1 : CMatrix r) (gateProduct gates))ᴴ) ≤ δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
        (D : ℕ) (coef : Fin D → ℝ) (UA : Fin D → CMatrix a) (UB : Fin D → CMatrix b),
        (∀ j, UA j ∈ Matrix.unitaryGroup a ℂ) →
        (∀ j, UB j ∈ Matrix.unitaryGroup b ℂ) →
        ∀ (H : CMatrix (Prod a b)),
          H = ∑ j, (coef j : ℂ) • Matrix.kronecker (UA j) (UB j) →
          H.IsHermitian →
        ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
        -- Step 1: the Lie product formula, in the involution expansion of the
        -- Hermitian part, with the operator-norm bound written in Loewner form.
        (hLie : ∃ gates : List (Gate a b),
          (∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
            (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) ∧
          gateAngleSum gates ≤ 2 * (∑ j, |coef j|) ∧
          (gateProduct gates - NormedSpace.exp (Complex.I • H))ᴴ *
            (gateProduct gates - NormedSpace.exp (Complex.I • H)) ≤
            ((ε / 6) ^ 2 : ℝ) • (1 : CMatrix (Prod a b))) →
        ∃ (budget : ℕ)
          (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b),
          budget ≤ ⌈C * ((∑ j, |coef j|) + Real.logb 2 (1 / ε))⌉₊ ∧
          P.maxBellCost ≤ budget ∧
          ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (Prod r (Prod a b))),
            traceNorm ((((Channel.idChannel r).prod
                (effectiveChannel budget P)).applyState τ).matrix -
              Matrix.kronecker (1 : CMatrix r) (NormedSpace.exp (Complex.I • H)) * τ.matrix *
                (Matrix.kronecker (1 : CMatrix r) (NormedSpace.exp (Complex.I • H)))ᴴ) ≤ ε := by
  obtain ⟨C₁, hC₁, hSim⟩ := hSim
  refine ⟨3 * C₁, by linarith, ?_⟩
  intro a b _ _ _ _ D coef UA UB hUA hUB H hH hHerm ε hε0 hε1 hLie
  obtain ⟨gates, hinv, hsum, hclose⟩ := hLie
  have hUexp : NormedSpace.exp (Complex.I • H) ∈
      Matrix.unitaryGroup (Prod a b) ℂ := by
    let +nondep : NormedAlgebra ℚ (CMatrix (Prod a b)) :=
      NormedAlgebra.restrictScalars ℚ ℂ (CMatrix (Prod a b))
    exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
      (Complex.I_smul_mem_skewAdjoint_iff_isSelfAdjoint.mpr hHerm.isSelfAdjoint)
  obtain ⟨budget, P, hbudget, hcost, herr⟩ :=
    hSim a b D coef gates (ε / 3) (by linarith) hinv hsum
  refine ⟨budget, P, ?_, hcost, ?_⟩
  · -- the budget `⌈C₁(2S + log₂(3/ε))⌉₊` is at most
    -- `⌈3C₁(S + log₂(1/ε))⌉₊`
    have hS : 0 ≤ ∑ j, |coef j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have hC₁0 : 0 ≤ C₁ := by linarith
    have hlog3 : Real.logb 2 3 ≤ 2 := by
      have h4 : Real.logb 2 3 ≤ Real.logb 2 4 :=
        (Real.logb_le_logb (b := 2) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
      have h44 : Real.logb 2 4 = 2 := by
        have h4' : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [h4', Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        norm_num
      linarith
    have hlogε : 1 ≤ Real.logb 2 (1 / ε) := by
      have hge : (2 : ℝ) ≤ 1 / ε := by
        rw [le_div_iff₀ hε0]
        linarith
      have h := (Real.logb_le_logb (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2)
        (by positivity : (0 : ℝ) < 1 / ε)).mpr hge
      rw [Real.logb_self_eq_one (by norm_num)] at h
      exact h
    have hlogsplit : Real.logb 2 (1 / (ε / 3)) =
        Real.logb 2 3 + Real.logb 2 (1 / ε) := by
      have h1 : (1 : ℝ) / (ε / 3) = 3 * (1 / ε) := by field_simp
      rw [h1, Real.logb_mul (by norm_num) (by positivity)]
    refine le_trans hbudget (Nat.ceil_le_ceil ?_)
    rw [hlogsplit]
    calc
      C₁ * (gateAngleSum gates + (Real.logb 2 3 + Real.logb 2 (1 / ε)))
          ≤ C₁ * (2 * (∑ j, |coef j|) + (2 + Real.logb 2 (1 / ε))) := by
            apply mul_le_mul_of_nonneg_left _ hC₁0
            linarith
      _ ≤ 3 * C₁ * ((∑ j, |coef j|) + Real.logb 2 (1 / ε)) := by
            have hCS : 0 ≤ C₁ * (∑ j, |coef j|) := mul_nonneg hC₁0 hS
            have hCL : C₁ ≤ C₁ * Real.logb 2 (1 / ε) := by
              have h := mul_le_mul_of_nonneg_left hlogε hC₁0
              simpa using h
            nlinarith
  · -- the two bundled error contributions are at most `ε/3 + ε/3 ≤ ε`
    intro r _ _ τ
    have hG : gateProduct gates ∈ Matrix.unitaryGroup (Prod a b) ℂ :=
      gateProduct_mem_unitaryGroup gates hinv
    have hclose' : (NormedSpace.exp (Complex.I • H) - gateProduct gates)ᴴ *
        (NormedSpace.exp (Complex.I • H) - gateProduct gates) ≤
        ((ε / 6) ^ 2 : ℝ) • (1 : CMatrix (Prod a b)) := by
      rw [conjTranspose_mul_self_sub_comm]
      exact hclose
    have hpert := traceNorm_kronecker_conj_sub_le (NormedSpace.exp (Complex.I • H))
      (gateProduct gates) hUexp hG (by linarith : 0 < ε / 6) hclose' τ
    have herr' := herr r τ
    let E : CMatrix (Prod r (Prod a b)) :=
      (((Channel.idChannel r).prod (effectiveChannel budget P)).applyState τ).matrix
    let GU : CMatrix (Prod r (Prod a b)) :=
      Matrix.kronecker (1 : CMatrix r) (NormedSpace.exp (Complex.I • H)) * τ.matrix *
        (Matrix.kronecker (1 : CMatrix r) (NormedSpace.exp (Complex.I • H)))ᴴ
    let GG : CMatrix (Prod r (Prod a b)) :=
      Matrix.kronecker (1 : CMatrix r) (gateProduct gates) * τ.matrix *
        (Matrix.kronecker (1 : CMatrix r) (gateProduct gates))ᴴ
    have hsplit : E - GU = (E - GG) + (GG - GU) := by
      dsimp [E, GU, GG]
      abel
    have hneg : traceNorm (GG - GU) = traceNorm (GU - GG) := by
      have h : GG - GU = -(GU - GG) := by
        dsimp [GU, GG]
        abel
      rw [h, traceNorm_neg]
    calc traceNorm (E - GU)
        = traceNorm ((E - GG) + (GG - GU)) := by rw [hsplit]
      _ ≤ traceNorm (E - GG) + traceNorm (GG - GU) := traceNorm_add_le _ _
      _ = traceNorm (E - GG) + traceNorm (GU - GG) := by rw [hneg]
      _ ≤ ε / 3 + 2 * (ε / 6) := add_le_add herr' hpert
      _ ≤ ε := by linarith

end

end Decoupling.LOCC
