import QIT.States.TraceNorm.Variational
import QIT.Util.SDP.HermitianPSDTraceDuality
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# The decoding inequality (Lemma `sm:lem:decode`)

This file proves the finite-dimensional part of the decoding argument.
The decoder `J` is extended by zero on failure, so `Jᴴ * J ≤ 1`. Its output
includes a discarded multiplicity register `e`. The physical output index
`a` and the pre-decoding index `b` may both include the untouched reference.

The hypotheses of `decodedSuccess_le` isolate the remaining representation
theory: expansion of the square root of a shuffled test, an intertwiner for
the summands, and agreement of their pair moments. The latter follows from
the reference-valued cancellation identity by `decoder_pair_moment`.
No uniqueness of the expansion or unitarity of the decoder is required.
The theorem `decodedSuccess_error_le` implements the shuffle for a finite
group action and allows an isometric inclusion into a larger ambient space.
-/

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix QIT

namespace Decoupling.Achievability

noncomputable section

variable {a b e : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype e] [DecidableEq e]

/-- The linear error estimate for the successful and failed outputs, on a common
ambient system. The failure output may have support outside the target support. -/
theorem traceNorm_le_two_mul_failure {σ F Θ : CMatrix a} {q : ℝ}
    (hdom : σ ≤ Θ) (hF : F.PosSemidef) (hΘ : Θ.trace.re = 1)
    (hσ : σ.trace.re = 1 - q) (htrF : F.trace.re = q) :
    traceNorm (σ + F - Θ) ≤ 2 * q := by
  have hdiff : (Θ - σ).PosSemidef := Matrix.le_iff.mp hdom
  rw [show σ + F - Θ = F + -(Θ - σ) by abel]
  refine (traceNorm_add_le _ _).trans ?_
  rw [traceNorm_neg, traceNorm_posSemidef_eq_trace_re _ hF,
    traceNorm_posSemidef_eq_trace_re _ hdiff, Matrix.trace_sub, Complex.sub_re,
    hΘ, hσ, htrF]
  exact le_of_eq (by ring)

/-- Positive tests suffice for domination in the Loewner order. -/
theorem decoder_le_of_positive_tests {σ Θ : CMatrix a}
    (hσ : σ.PosSemidef) (hΘ : Θ.PosSemidef)
    (htest : ∀ T : CMatrix a, T.PosSemidef → (σ * T).trace.re ≤ (Θ * T).trace.re) :
    σ ≤ Θ := by
  apply Matrix.le_iff.mpr
  apply (cMatrix_posSemidef_iff_trace_mul_posSemidef_re_nonneg
    (hΘ.isHermitian.sub hσ.isHermitian)).mpr
  intro T hT
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  exact sub_nonneg.mpr (htest T hT)

omit [DecidableEq a] in
/-- A reference-valued cancellation identity gives the pair moment with
arbitrary reference coefficients `C,D` in the two square-root summands. -/
theorem decoder_pair_moment {r : Type} [Fintype r] [DecidableEq r]
    {Ω : CMatrix (b × r)} {ρ : CMatrix a} {ω : CMatrix r}
    (U V : CMatrix a) (L M : CMatrix b) (C D : CMatrix r)
    (hcancel : partialTraceA (Matrix.kronecker (Lᴴ * M) (1 : CMatrix r) * Ω) =
      (ρ * (Uᴴ * V)).trace • ω) :
    (Ω * ((Matrix.kronecker L C)ᴴ * Matrix.kronecker M D)).trace =
      (Matrix.kronecker ρ ω * ((Matrix.kronecker U C)ᴴ * Matrix.kronecker V D)).trace := by
  unfold Matrix.kronecker
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  have h := congrArg (fun X : CMatrix r ↦ (X * (Cᴴ * D)).trace) hcancel
  rw [partialTraceA_mul_trace_eq_trace_mul_kronecker_one_right] at h
  unfold Matrix.kronecker at h
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h
  exact h

omit [DecidableEq a] [DecidableEq b] in
/-- Expanding both squares and using pair moments gives Eq. `sm:eq:square`. -/
theorem decoder_square_moment {ι : Type} [Fintype ι] {Θ : CMatrix a} {Ω : CMatrix b}
    (U : ι → CMatrix a) (L : ι → CMatrix b)
    (hmom : ∀ i j, (Ω * ((L i)ᴴ * L j)).trace = (Θ * ((U i)ᴴ * U j)).trace) :
    (Ω * ((∑ i, L i)ᴴ * (∑ i, L i))).trace =
      (Θ * ((∑ i, U i)ᴴ * (∑ i, U i))).trace := by
  simp only [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
    hmom]

omit [DecidableEq a] in
/-- Intertwining on the successful subspace compresses a squared test.
This works for a rectangular decoder, even when it is only a contraction. -/
theorem decoder_compression_le (J : Matrix (a × e) b ℂ)
    (hJ : Jᴴ * J ≤ 1) (B : CMatrix a) (L : CMatrix b)
    (hinter : Matrix.kronecker B (1 : CMatrix e) * J = J * L) :
    Jᴴ * Matrix.kronecker (Bᴴ * B) (1 : CMatrix e) * J ≤ Lᴴ * L := by
  let K := Matrix.kronecker B (1 : CMatrix e)
  have hK : Kᴴ * K = Matrix.kronecker (Bᴴ * B) (1 : CMatrix e) := by
    simp only [K, Matrix.kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hle := (Matrix.le_iff.mp hJ).conjTranspose_mul_mul_same L
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at hle
  calc
    Jᴴ * Matrix.kronecker (Bᴴ * B) (1 : CMatrix e) * J =
        (K * J)ᴴ * (K * J) := by
          rw [← hK, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = (J * L)ᴴ * (J * L) := by rw [show K * J = J * L from hinter]
    _ = Lᴴ * (Jᴴ * J) * L := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ ≤ Lᴴ * L := Matrix.le_iff.mpr hle

/-- The successful output after discarding the multiplicity register and shuffling. -/
def decodedSuccess (S : CMatrix a → CMatrix a) (J : Matrix (a × e) b ℂ)
    (Ω : CMatrix b) : CMatrix a :=
  S (partialTraceB (J * Ω * Jᴴ))

omit [DecidableEq a] [DecidableEq b] [DecidableEq e] in
/-- Positivity of the successful branch. -/
theorem decodedSuccess_pos {S : CMatrix a → CMatrix a}
    (hS : ∀ X : CMatrix a, X.PosSemidef → (S X).PosSemidef)
    (J : Matrix (a × e) b ℂ) {Ω : CMatrix b} (hΩ : Ω.PosSemidef) :
    (decodedSuccess S J Ω).PosSemidef :=
  hS _ (partialTraceB_posSemidef (hΩ.mul_mul_conjTranspose_same J))

omit [DecidableEq a] [DecidableEq b] [DecidableEq e] in
/-- The exact success mass for a trace-preserving shuffle. -/
theorem decodedSuccess_trace {S : CMatrix a → CMatrix a}
    (htr : ∀ X, (S X).trace = X.trace) (J : Matrix (a × e) b ℂ) (Ω : CMatrix b) :
    (decodedSuccess S J Ω).trace = (Ω * (Jᴴ * J)).trace := by
  rw [decodedSuccess, htr, partialTraceB_trace, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc]

omit [DecidableEq a] [DecidableEq b] in
private theorem decoder_sum_intertwine {ι : Type} [Fintype ι] (J : Matrix (a × e) b ℂ)
    (U : ι → CMatrix a) (L : ι → CMatrix b)
    (hint : ∀ i, Matrix.kronecker (U i) (1 : CMatrix e) * J = J * L i) :
    Matrix.kronecker (∑ i, U i) (1 : CMatrix e) * J = J * (∑ i, L i) := by
  have hsum : Matrix.kronecker (∑ i, U i) (1 : CMatrix e) =
      ∑ i, Matrix.kronecker (U i) (1 : CMatrix e) := by
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp only [Matrix.sum_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [hsum, Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ hint i)

omit [DecidableEq a] in
/-- Lift a scalar commutant inclusion to the expansion of Eq. `sm:eq:test` with
an arbitrary finite reference. The finite support used in the expansion is
the union of the supports for individual reference matrix entries. -/
theorem decoder_reference_expansion {r ι κ : Type} [Fintype r] [DecidableEq r]
    (P : κ → CMatrix a) (U : ι → CMatrix a)
    (hspan : ∀ A : CMatrix a, (∀ g, Commute A (P g)) →
      A ∈ Submodule.span ℂ (Set.range U))
    (B : CMatrix (a × r)) (hB : ∀ g, Commute B (Matrix.kronecker (P g) (1 : CMatrix r))) :
    ∃ (m : ℕ) (f : Fin m → ι × CMatrix r),
      B = ∑ i, Matrix.kronecker (U (f i).1) (f i).2 := by
  classical
  let A : r × r → CMatrix a := fun p ↦ Matrix.of fun x y ↦ B (x, p.1) (y, p.2)
  have hcomm (p : r × r) (g : κ) : Commute (A p) (P g) := by
    change A p * P g = P g * A p
    ext x y
    have h := congrArg (fun Y : CMatrix (a × r) ↦ Y (x, p.1) (y, p.2)) (hB g).eq
    simpa [A, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker,
      Matrix.kroneckerMap_apply, Matrix.one_apply] using h
  choose c hc using fun p ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp
    (hspan (A p) (hcomm p))
  let s := Finset.univ.biUnion fun p ↦ (c p).support
  let C : ι → CMatrix r := fun i ↦ Matrix.of fun u v ↦ c (u, v) i
  have hA (p : r × r) : ∑ i ∈ s, c p i • U i = A p := by
    refine Eq.trans ?_ (hc p)
    symm
    apply Finset.sum_subset
    · intro i hi
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hi⟩
    · intro i _ hi
      simp only [Finsupp.notMem_support_iff.mp hi, zero_smul]
  have hsum : B = ∑ i ∈ s, Matrix.kronecker (U i) (C i) := by
    ext ⟨x, u⟩ ⟨y, v⟩
    have h := congrArg (fun Y : CMatrix a ↦ Y x y) (hA (u, v)).symm
    simpa only [A, C, Matrix.of_apply, Matrix.sum_apply, Matrix.kronecker,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using h
  let d := (Fintype.equivFin ↥s).symm
  refine ⟨Fintype.card ↥s, fun j ↦ ⟨(d j).1, C (d j).1⟩, hsum.trans ?_⟩
  exact (Finset.sum_coe_sort s (fun i ↦ Matrix.kronecker (U i) (C i))).symm.trans
    (Fintype.sum_equiv d _ _ (fun _ ↦ rfl)).symm

/-- Eq. `sm:eq:dom` under a square-root expansion for shuffled tests.

The label type `ι` can contain both a collective unitary and its reference
coefficient. Each test needs just one finite expansion. The lifted summands
need only intertwine through `J` and reproduce the pair moments. -/
theorem decodedSuccess_le {ι : Type} {S : CMatrix a → CMatrix a}
    (hS : ∀ X : CMatrix a, X.PosSemidef → (S X).PosSemidef)
    (hadj : ∀ X T, (S X * T).trace = (X * S T).trace)
    {Θ : CMatrix a} (hΘ : Θ.PosSemidef) (hfix : S Θ = Θ)
    {Ω : CMatrix b} (hΩ : Ω.PosSemidef) (J : Matrix (a × e) b ℂ) (hJ : Jᴴ * J ≤ 1)
    (U : ι → CMatrix a) (L : ι → CMatrix b)
    (hexp : ∀ T : CMatrix a, T.PosSemidef → ∃ (m : ℕ) (f : Fin m → ι),
      psdSqrt (S T) = ∑ i, U (f i))
    (hint : ∀ i, Matrix.kronecker (U i) (1 : CMatrix e) * J = J * L i)
    (hmom : ∀ i j, (Ω * ((L i)ᴴ * L j)).trace = (Θ * ((U i)ᴴ * U j)).trace) :
    decodedSuccess S J Ω ≤ Θ := by
  apply decoder_le_of_positive_tests (decodedSuccess_pos hS J hΩ) hΘ
  intro T hT
  obtain ⟨m, f, hf⟩ := hexp T hT
  let B := ∑ i, U (f i)
  let M := ∑ i, L (f i)
  have hsquare : Bᴴ * B = S T := by
    rw [show B = psdSqrt (S T) from hf.symm, (psdSqrt_isHermitian _).eq,
      psdSqrt_mul_self_of_posSemidef (hS T hT)]
  have hsum : Matrix.kronecker B (1 : CMatrix e) * J = J * M :=
    decoder_sum_intertwine J (U ∘ f) (L ∘ f) (fun i ↦ hint (f i))
  have htrace : (Ω * (Mᴴ * M)).trace = (Θ * (Bᴴ * B)).trace :=
    decoder_square_moment (U ∘ f) (L ∘ f) (fun i j ↦ hmom (f i) (f j))
  have hbound := decoder_compression_le J hJ B M hsum
  rw [hsquare] at hbound htrace
  rw [← hadj, hfix] at htrace
  rw [decodedSuccess, hadj, ← trace_mul_kronecker_one_right_eq_partialTraceB,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    ← htrace]
  exact cMatrix_trace_mul_le_of_le_posSemidef_left hΩ hbound

/-! ## Shuffling by a finite unitary action -/

variable {G : Type} [Group G] [Fintype G] (W : G →* Matrix.unitaryGroup a ℂ)

/-- The physical action may be the site permutation tensored with the reference identity. -/
def decoderShuffle (X : CMatrix a) : CMatrix a :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, (W g).1 * X * (W g).1ᴴ

theorem decoderShuffle_pos (X : CMatrix a) (hX : X.PosSemidef) :
    (decoderShuffle W X).PosSemidef := by
  unfold decoderShuffle
  exact (Matrix.posSemidef_sum _ fun g _ ↦
    hX.mul_mul_conjTranspose_same (W g).1).smul (by positivity)

theorem decoderShuffle_selfAdjoint (X T : CMatrix a) :
    (decoderShuffle W X * T).trace = (X * decoderShuffle W T).trace := by
  simp only [decoderShuffle, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ ?_
  intro g
  have hinv : (W ((Equiv.inv G) g)).1 = (W g).1ᴴ := by
    change (W g⁻¹).1 = _
    rw [map_inv]
    rfl
  rw [hinv, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem decoderShuffle_fixed (X : CMatrix a) (hX : ∀ g, Commute X (W g).1) :
    decoderShuffle W X = X := by
  have hx : ∀ g, (W g).1 * X * (W g).1ᴴ = X := by
    intro g
    rw [← (hX g).eq, Matrix.mul_assoc,
      show (W g).1 * (W g).1ᴴ = 1 from (W g).2.2, Matrix.mul_one]
  have hc : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp only [decoderShuffle, hx, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hc]

theorem decoderShuffle_trace (X : CMatrix a) : (decoderShuffle W X).trace = X.trace := by
  have h := decoderShuffle_selfAdjoint W X 1
  rwa [decoderShuffle_fixed W 1 (fun _ ↦ Commute.one_left _), Matrix.mul_one,
    Matrix.mul_one] at h

theorem decoderShuffle_commute (X : CMatrix a) (g : G) :
    Commute (decoderShuffle W X) (W g).1 := by
  symm
  change (W g).1 * decoderShuffle W X = decoderShuffle W X * (W g).1
  simp only [decoderShuffle, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_mul, Matrix.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
  intro h
  have hmul : (W ((Equiv.mulLeft g) h)).1 = (W g).1 * (W h).1 := by
    change (W (g * h)).1 = _
    rw [map_mul]
    rfl
  rw [hmul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc, show (W g).1ᴴ * (W g).1 = 1 from (W g).2.1, Matrix.mul_one]

/-- The positive square root of the shuffled test is still in the commutant. -/
theorem decoderShuffle_psdSqrt_commute (X : CMatrix a) (g : G) :
    Commute (psdSqrt (decoderShuffle W X)) (W g).1 :=
  (decoderShuffle_commute W X g).cfcₙ_nnreal NNReal.sqrt

/-- The full trace-norm inequality, including the shuffle, the successful
partial trace and an arbitrary failure output of the correct mass. The
remaining inputs are a commutant expansion, an intertwining contraction,
and the collective pair moments. -/
theorem decodedSuccess_error_le {ι z : Type} [Fintype z] [DecidableEq z]
    (Θ : State a) (hfix : ∀ g, Commute Θ.matrix (W g).1) (Ω : State b)
    (J : Matrix (a × e) b ℂ) (hJ : Jᴴ * J ≤ 1)
    (U : ι → CMatrix a) (L : ι → CMatrix b)
    (hexp : ∀ B : CMatrix a, (∀ g, Commute B (W g).1) →
      ∃ (m : ℕ) (f : Fin m → ι), B = ∑ i, U (f i))
    (hint : ∀ i, Matrix.kronecker (U i) (1 : CMatrix e) * J = J * L i)
    (hmom : ∀ i j, (Ω.matrix * ((L i)ᴴ * L j)).trace =
      (Θ.matrix * ((U i)ᴴ * U j)).trace)
    (D : Matrix z a ℂ) (hD : Dᴴ * D = 1)
    (F : CMatrix z) (hF : F.PosSemidef) {q : ℝ}
    (hq : (Ω.matrix * (1 - Jᴴ * J)).trace.re = q) (htrF : F.trace.re = q) :
    traceNorm (D * decodedSuccess (decoderShuffle W) J Ω.matrix * Dᴴ +
      F - D * Θ.matrix * Dᴴ) ≤ 2 * q := by
  have hdom := decodedSuccess_le (decoderShuffle_pos W) (decoderShuffle_selfAdjoint W)
    Θ.pos (decoderShuffle_fixed W Θ.matrix hfix) Ω.pos J hJ U L
    (fun T _ ↦ hexp _ (decoderShuffle_psdSqrt_commute W T)) hint hmom
  have htr : ∀ X : CMatrix a, (D * X * Dᴴ).trace = X.trace := by
    intro X
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hD, Matrix.mul_one]
  refine traceNorm_le_two_mul_failure ?_ hF ?_ ?_ htrF
  · apply Matrix.le_iff.mpr
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (Matrix.le_iff.mp hdom).mul_mul_conjTranspose_same D
  · rw [htr, Θ.trace_eq_one, Complex.one_re]
  · rw [htr, decodedSuccess_trace (decoderShuffle_trace W)]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Ω.trace_eq_one,
      Complex.sub_re, Complex.one_re] at hq
    linarith

end

end Decoupling.Achievability
