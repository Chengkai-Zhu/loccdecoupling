import Decoupling.Converse.InstrumentOps
import Decoupling.Converse.LocalTest
import Decoupling.Converse.SubSeparable

/-!
# Informationally complete local measurement (issue #21 remainder, task T8)

This module contains an explicit informationally complete POVM on a finite
system `a`, the reading of a single pair `Prod a b` as one tensor-power pair
`Prod (TensorPower a 1) (TensorPower b 1)`, the outcome law of the product of
two local measurements, and the injectivity of that law on states.  It also
contains the separation step (task T9) that uses this measurement to build the
score of the local test: `SeparatingMeasurement` and `exists_separatingMeasurement`.
-/

open QIT Matrix
open scoped BigOperators ComplexOrder MatrixOrder NNReal

namespace Decoupling.Converse

noncomputable section

/-- A local measurement whose effects separate Hermitian matrices. -/
structure InfoCompletePOVM (a : Type) [Fintype a] [DecidableEq a] where
  card : ℕ
  povm : POVM (Fin card) a
  separates : ∀ {X : CMatrix a}, X.IsHermitian → (∀ o, (X * povm.effects o).trace.re = 0) → X = 0

/-- The four phases `1, -1, i, -i`. -/
def icPhase : Fin 4 → ℂ
  | 0 => 1
  | 1 => -1
  | 2 => Complex.I
  | 3 => -Complex.I

/-- The vectors of the informationally complete family: the coordinate vectors
`e_i` and the vectors `e_i + ω_s e_j`. -/
def icVector (a : Type) [DecidableEq a] : a ⊕ (a × a × Fin 4) → (a → ℂ)
  | Sum.inl i => Pi.single i 1
  | Sum.inr (i, j, s) => fun x => (if x = i then (1 : ℂ) else 0) + icPhase s * (if x = j then 1 else 0)

/-- The effect of the informationally complete POVM. -/
def icEffect (a : Type) [Fintype a] [DecidableEq a] (ι : a ⊕ (a × a × Fin 4)) : CMatrix a :=
  ((8 * (Fintype.card a : ℝ) + 1)⁻¹) • rankOneMatrix (icVector a ι)

/-! ### Scalar identities for the four phases -/

private lemma sum_icPhase : ∑ s : Fin 4, icPhase s = 0 := by
  rw [Fin.sum_univ_four]
  simp [icPhase]

private lemma sum_star_icPhase : ∑ s : Fin 4, star (icPhase s) = 0 := by
  rw [Fin.sum_univ_four]
  simp [icPhase]

private lemma sum_icPhase_mul_star : ∑ s : Fin 4, icPhase s * star (icPhase s) = 4 := by
  rw [Fin.sum_univ_four]
  simp [icPhase, Complex.I_mul_I]
  norm_num

/-- The sum over the four phases of `(p + ω_s q)(p' + conj ω_s q')` is `4 p p' + 4 q q'`. -/
private lemma sum_four_phases {p q p' q' : ℂ} :
    (∑ s : Fin 4, (p + icPhase s * q) * (p' + star (icPhase s) * q')) = 4 * (p * p') + 4 * (q * q') := by
  have h : ∀ s : Fin 4, (p + icPhase s * q) * (p' + star (icPhase s) * q') =
      p * p' + star (icPhase s) * (p * q') + icPhase s * (q * p') +
        (icPhase s * star (icPhase s)) * (q * q') := fun s => by ring
  simp_rw [h]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_star_icPhase,
    sum_icPhase, sum_icPhase_mul_star]
  ring

/-! ### Entrywise sum of the rank-one matrices -/

private lemma star_ite_one (p : Prop) [Decidable p] :
    star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

private lemma sum_ite_mul_ite {a : Type} [Fintype a] [DecidableEq a] (x y : a) :
    (∑ i : a, (if x = i then (1 : ℂ) else 0) * (if y = i then 1 else 0)) = (1 : CMatrix a) x y := by
  have h : ∀ i : a, (if x = i then (1 : ℂ) else 0) * (if y = i then 1 else 0) =
      if x = i then (if y = i then 1 else 0) else 0 := by
    intro i
    simp only [ite_mul, one_mul, zero_mul]
  simp_rw [h]
  rw [Fintype.sum_ite_eq, Matrix.one_apply]
  by_cases hxy : x = y
  · simp [hxy]
  · simp [hxy, Ne.symm hxy]

private lemma icVector_inl_apply {a : Type} [DecidableEq a] (i x : a) :
    icVector a (Sum.inl i) x = if x = i then 1 else 0 := by
  rw [icVector, Pi.single_apply]

private lemma icVector_inr_apply {a : Type} [DecidableEq a] (i j : a) (s : Fin 4) (x : a) :
    icVector a (Sum.inr (i, j, s)) x =
      (if x = i then (1 : ℂ) else 0) + icPhase s * (if x = j then 1 else 0) := rfl

private lemma star_icVector_inr_apply {a : Type} [DecidableEq a] (i j : a) (s : Fin 4) (x : a) :
    star (icVector a (Sum.inr (i, j, s)) x) =
      (if x = i then (1 : ℂ) else 0) + star (icPhase s) * (if x = j then 1 else 0) := by
  rw [icVector_inr_apply, star_add, star_mul, star_ite_one, star_ite_one]
  ring

/-- A double sum in which the first summand does not depend on the inner index. -/
private lemma sum_pair {a : Type} [Fintype a] (f g : a → ℂ) (c d : ℂ) :
    (∑ i : a, ∑ j : a, (c * f i + d * g j)) =
      c * (∑ i : a, f i) * (Fintype.card a : ℂ) + d * (Fintype.card a : ℂ) * (∑ j : a, g j) := by
  have h : ∀ i : a, (∑ j : a, (c * f i + d * g j)) =
      c * f i * (Fintype.card a : ℂ) + d * (∑ j : a, g j) := by
    intro i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

private lemma sum_icVector_inr {a : Type} [Fintype a] [DecidableEq a] (x y : a) :
    (∑ p : a × a × Fin 4, icVector a (Sum.inr p) x * star (icVector a (Sum.inr p) y)) =
      8 * (Fintype.card a : ℂ) * (1 : CMatrix a) x y := by
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ i j : a, (∑ s : Fin 4,
      icVector a (Sum.inr (i, j, s)) x * star (icVector a (Sum.inr (i, j, s)) y)) =
      4 * ((if x = i then (1 : ℂ) else 0) * (if y = i then 1 else 0)) +
        4 * ((if x = j then (1 : ℂ) else 0) * (if y = j then 1 else 0)) := by
    intro i j
    have h : ∀ s : Fin 4, icVector a (Sum.inr (i, j, s)) x * star (icVector a (Sum.inr (i, j, s)) y) =
        ((if x = i then (1 : ℂ) else 0) + icPhase s * (if x = j then 1 else 0)) *
          ((if y = i then (1 : ℂ) else 0) + star (icPhase s) * (if y = j then 1 else 0)) := by
      intro s
      rw [icVector_inr_apply, star_icVector_inr_apply]
    simp_rw [h]
    exact sum_four_phases
  simp_rw [hinner]
  rw [sum_pair (fun i : a => (if x = i then (1 : ℂ) else 0) * (if y = i then 1 else 0))
    (fun j : a => (if x = j then (1 : ℂ) else 0) * (if y = j then 1 else 0)) 4 4]
  rw [sum_ite_mul_ite]
  ring

private lemma sum_icVector_entry {a : Type} [Fintype a] [DecidableEq a] (x y : a) :
    (∑ ι : a ⊕ (a × a × Fin 4), icVector a ι x * star (icVector a ι y)) =
      (8 * (Fintype.card a : ℂ) + 1) * (1 : CMatrix a) x y := by
  rw [Fintype.sum_sum_type]
  have hinl : (∑ i : a, icVector a (Sum.inl i) x * star (icVector a (Sum.inl i) y)) =
      (1 : CMatrix a) x y := by
    simp_rw [icVector_inl_apply, star_ite_one]
    exact sum_ite_mul_ite x y
  rw [hinl, sum_icVector_inr]
  ring

private lemma sum_rankOneMatrix_icVector {a : Type} [Fintype a] [DecidableEq a] :
    (∑ ι : a ⊕ (a × a × Fin 4), rankOneMatrix (icVector a ι)) =
      (8 * (Fintype.card a : ℝ) + 1) • (1 : CMatrix a) := by
  ext x y
  simp only [Matrix.sum_apply, rankOneMatrix_apply, Matrix.smul_apply, Complex.real_smul]
  rw [sum_icVector_entry]
  push_cast
  ring

/-- The informationally complete POVM. -/
def icPOVM (a : Type) [Fintype a] [DecidableEq a] : POVM (a ⊕ (a × a × Fin 4)) a where
  effects := icEffect a
  pos ι := (rankOneMatrix_pos (icVector a ι)).smul (by positivity)
  sum_eq_one := by
    have hne : (8 * (Fintype.card a : ℝ) + 1) ≠ 0 := by positivity
    simp only [icEffect, ← Finset.smul_sum]
    rw [sum_rankOneMatrix_icVector, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-! ### Separation -/

private lemma trace_mul_rankOneMatrix {a : Type} [Fintype a] (X : CMatrix a) (v : a → ℂ) :
    (X * rankOneMatrix v).trace = ∑ p : a, star (v p) * ∑ q : a, X p q * v q := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOneMatrix_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

private lemma sum_mul_ite_single {a : Type} [Fintype a] [DecidableEq a] (f : a → ℂ) (i : a) :
    (∑ q : a, f q * (if q = i then (1 : ℂ) else 0)) = f i := by
  simp only [mul_ite, mul_one, mul_zero]
  exact Fintype.sum_ite_eq' i f

private lemma sum_ite_single_mul {a : Type} [Fintype a] [DecidableEq a] (f : a → ℂ) (i : a) :
    (∑ p : a, (if p = i then (1 : ℂ) else 0) * f p) = f i := by
  simp only [ite_mul, one_mul, zero_mul]
  exact Fintype.sum_ite_eq' i f

private lemma trace_mul_rankOne_icVector_inl {a : Type} [Fintype a] [DecidableEq a]
    (X : CMatrix a) (i : a) :
    (X * rankOneMatrix (icVector a (Sum.inl i))).trace = X i i := by
  rw [trace_mul_rankOneMatrix]
  have hq : ∀ p : a, (∑ q : a, X p q * icVector a (Sum.inl i) q) = X p i := by
    intro p
    simp_rw [icVector_inl_apply]
    exact sum_mul_ite_single (fun q => X p q) i
  have hp : ∀ p : a, star (icVector a (Sum.inl i) p) * X p i =
      (if p = i then (1 : ℂ) else 0) * X p i := by
    intro p
    rw [icVector_inl_apply, star_ite_one]
  simp_rw [hq, hp]
  exact sum_ite_single_mul (fun p => X p i) i

private lemma trace_mul_rankOne_icVector_inr {a : Type} [Fintype a] [DecidableEq a]
    (X : CMatrix a) (i j : a) (s : Fin 4) :
    (X * rankOneMatrix (icVector a (Sum.inr (i, j, s)))).trace =
      X i i + icPhase s * X i j + star (icPhase s) * X j i +
        (icPhase s * star (icPhase s)) * X j j := by
  rw [trace_mul_rankOneMatrix]
  have hq : ∀ p : a, (∑ q : a, X p q * icVector a (Sum.inr (i, j, s)) q) =
      X p i + icPhase s * X p j := by
    intro p
    have h : ∀ q : a, X p q * icVector a (Sum.inr (i, j, s)) q =
        X p q * (if q = i then (1 : ℂ) else 0) +
          icPhase s * (X p q * (if q = j then (1 : ℂ) else 0)) := by
      intro q
      rw [icVector_inr_apply]
      ring
    simp_rw [h]
    rw [Finset.sum_add_distrib, sum_mul_ite_single, ← Finset.mul_sum, sum_mul_ite_single]
  have hp : ∀ p : a, star (icVector a (Sum.inr (i, j, s)) p) * (X p i + icPhase s * X p j) =
      (if p = i then (1 : ℂ) else 0) * (X p i + icPhase s * X p j) +
        star (icPhase s) * ((if p = j then (1 : ℂ) else 0) * (X p i + icPhase s * X p j)) := by
    intro p
    rw [star_icVector_inr_apply]
    ring
  simp_rw [hq, hp]
  rw [Finset.sum_add_distrib, sum_ite_single_mul, ← Finset.mul_sum, sum_ite_single_mul]
  ring

/-- The effects of `icPOVM` separate Hermitian matrices. -/
private lemma icPOVM_separates {a : Type} [Fintype a] [DecidableEq a] {X : CMatrix a}
    (hX : X.IsHermitian) (h : ∀ ι, (X * icEffect a ι).trace.re = 0) : X = 0 := by
  have hc : (8 * (Fintype.card a : ℝ) + 1)⁻¹ ≠ 0 := by positivity
  have h' : ∀ ι, (X * rankOneMatrix (icVector a ι)).trace.re = 0 := by
    intro ι
    have hι := h ι
    simp only [icEffect, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hι
    exact (mul_eq_zero.mp hι).resolve_left hc
  have hsym : ∀ p q : a, X q p = star (X p q) := by
    intro p q
    rw [← Matrix.conjTranspose_apply, hX.eq]
  have hdiag : ∀ i : a, X i i = 0 := by
    intro i
    have h1 := h' (Sum.inl i)
    rw [trace_mul_rankOne_icVector_inl] at h1
    apply Complex.ext
    · exact h1
    · have h2 : star (X i i) = X i i := (hsym i i).symm
      have h3 := congrArg Complex.im h2
      simp only [Complex.star_def, Complex.conj_im] at h3
      simp only [Complex.zero_im]
      linarith
  ext i j
  simp only [Matrix.zero_apply]
  apply Complex.ext
  · have h0 := h' (Sum.inr (i, j, 0))
    rw [trace_mul_rankOne_icVector_inr] at h0
    simp only [icPhase, star_one, hdiag i, hdiag j, hsym i j, mul_zero, zero_add, add_zero,
      one_mul, mul_one] at h0
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at h0 ⊢
    linarith
  · have h2 := h' (Sum.inr (i, j, 2))
    rw [trace_mul_rankOne_icVector_inr] at h2
    simp only [icPhase, Complex.star_def, Complex.conj_I, hdiag i, hdiag j, hsym i j, mul_zero,
      zero_add, add_zero] at h2
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.zero_im, neg_zero, zero_mul,
      zero_sub] at h2 ⊢
    linarith

/-- The informationally complete POVM, with its outcome type relabelled to `Fin card`. -/
noncomputable def exists_infoCompletePOVM (a : Type) [Fintype a] [DecidableEq a] :
    InfoCompletePOVM a :=
  let e := Fintype.equivFin (a ⊕ (a × a × Fin 4))
  { card := Fintype.card (a ⊕ (a × a × Fin 4))
    povm := povmReindexOutcome (icPOVM a) e
    separates := by
      intro X hX h
      refine icPOVM_separates hX (fun ι => ?_)
      have hι := h (e ι)
      simp only [povmReindexOutcome, Equiv.symm_apply_apply] at hι
      exact hι }

/-! ### `Prod a b` as one pair, and the product law of two local measurements -/

/-- `Prod a b` read as one pair. -/
def pairOneEquiv (a b : Type) : Prod a b ≃ Prod (TensorPower a 1) (TensorPower b 1) :=
  (Equiv.prodPUnit a).symm.prodCongr (Equiv.prodPUnit b).symm

/-- Outcome law of the product of two local measurements on one pair. -/
def localLaw {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {cardA cardB : ℕ} (MA : POVM (Fin cardA) a) (MB : POVM (Fin cardB) b) (σ : State (Prod a b)) :
    Fin cardA × Fin cardB → ℝ :=
  fun o => (σ.matrix * Matrix.kronecker (MA.effects o.1) (MB.effects o.2)).trace.re

private lemma trace_mul_im_eq_zero_of_isHermitian {a : Type} [Fintype a] {X K : CMatrix a}
    (hX : X.IsHermitian) (hK : K.IsHermitian) : (X * K).trace.im = 0 := by
  have h : star ((X * K).trace) = (X * K).trace := by
    calc star ((X * K).trace) = ((X * K)ᴴ).trace := (Matrix.trace_conjTranspose (X * K)).symm
      _ = (Kᴴ * Xᴴ).trace := by rw [Matrix.conjTranspose_mul]
      _ = (K * X).trace := by rw [hK.eq, hX.eq]
      _ = (X * K).trace := Matrix.trace_mul_comm K X
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- The effects of an informationally complete POVM separate arbitrary matrices
when the traces vanish as complex numbers. -/
private lemma eq_zero_of_trace_mul_effects {a : Type} [Fintype a] [DecidableEq a]
    (I : InfoCompletePOVM a) {Y : CMatrix a} (hY : ∀ o, (Y * I.povm.effects o).trace = 0) : Y = 0 := by
  have hYh : ∀ o, (Yᴴ * I.povm.effects o).trace = 0 := by
    intro o
    have hE : (I.povm.effects o).IsHermitian := (I.povm.pos o).isHermitian
    have h : (Yᴴ * I.povm.effects o).trace = star ((Y * I.povm.effects o).trace) := by
      calc (Yᴴ * I.povm.effects o).trace = (Yᴴ * (I.povm.effects o)ᴴ).trace := by rw [hE.eq]
        _ = ((I.povm.effects o * Y)ᴴ).trace := by rw [Matrix.conjTranspose_mul]
        _ = star ((I.povm.effects o * Y).trace) := Matrix.trace_conjTranspose _
        _ = star ((Y * I.povm.effects o).trace) := by rw [Matrix.trace_mul_comm]
    rw [h, hY o, star_zero]
  have hsum : Y + Yᴴ = 0 := by
    refine I.separates ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
    · intro o
      simp only [Matrix.add_mul, Matrix.trace_add, hY o, hYh o, add_zero, Complex.zero_re]
  have hYeq : Yᴴ = -Y := eq_neg_of_add_eq_zero_right hsum
  have hIY : (Complex.I • Y).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hYeq, Complex.star_def, Complex.conj_I,
      smul_neg, neg_smul, neg_neg]
  have hIY0 : Complex.I • Y = 0 := by
    refine I.separates hIY (fun o => ?_)
    simp only [Matrix.smul_mul, Matrix.trace_smul, hY o, smul_zero, Complex.zero_re]
  have hY0 : Y = (-Complex.I) • (Complex.I • Y) := by
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [hY0, hIY0, smul_zero]

private lemma trace_partialTraceB_mul_eq {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (X : CMatrix (Prod a b)) (E : CMatrix a) (F : CMatrix b) :
    (partialTraceB (X * Matrix.kronecker (1 : CMatrix a) F) * E).trace =
      (X * Matrix.kronecker E F).trace := by
  have hk : Matrix.kronecker (1 : CMatrix a) F * Matrix.kronecker E (1 : CMatrix b) =
      Matrix.kronecker E F := by
    simp only [Matrix.kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [← trace_mul_kronecker_one_right_eq_partialTraceB (X * Matrix.kronecker (1 : CMatrix a) F) E]
  rw [Matrix.mul_assoc, hk]

private lemma partialTraceB_mul_kronecker_one_apply {a b : Type} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (X : CMatrix (Prod a b)) (F : CMatrix b) (i i' : a) :
    partialTraceB (X * Matrix.kronecker (1 : CMatrix a) F) i i' =
      ∑ j : b, ∑ l : b, X (i, j) (i', l) * F l j := by
  simp only [partialTraceB, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, one_mul]
  exact Fintype.sum_ite_eq' i' (fun k : a => X (i, j) (k, l) * F l j)

private lemma partialTraceB_mul_kronecker_one_isHermitian {a b : Type} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] {X : CMatrix (Prod a b)} (hX : X.IsHermitian) {F : CMatrix b}
    (hF : F.IsHermitian) :
    (partialTraceB (X * Matrix.kronecker (1 : CMatrix a) F)).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i i'
  simp only [Matrix.conjTranspose_apply, partialTraceB_mul_kronecker_one_apply, star_sum, star_mul']
  simp_rw [← Matrix.conjTranspose_apply, hX.eq, hF.eq]
  rw [Finset.sum_comm]

/-- The product law of two informationally complete local measurements determines the state. -/
theorem product_law_injective {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (IA : InfoCompletePOVM a) (IB : InfoCompletePOVM b) (σ σ' : State (Prod a b))
    (h : ∀ o, localLaw IA.povm IB.povm σ o = localLaw IA.povm IB.povm σ' o) : σ = σ' := by
  apply State.ext
  set X : CMatrix (Prod a b) := σ.matrix - σ'.matrix with hXdef
  have hX : X.IsHermitian := σ.pos.isHermitian.sub σ'.pos.isHermitian
  have htr : ∀ (s : Fin IA.card) (t : Fin IB.card),
      (X * Matrix.kronecker (IA.povm.effects s) (IB.povm.effects t)).trace = 0 := by
    intro s t
    have hst := h (s, t)
    simp only [localLaw] at hst
    have hre : (X * Matrix.kronecker (IA.povm.effects s) (IB.povm.effects t)).trace.re = 0 := by
      simp only [X, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
      linarith
    have hK : (Matrix.kronecker (IA.povm.effects s) (IB.povm.effects t)).IsHermitian :=
      ((IA.povm.pos s).kronecker (IB.povm.pos t)).isHermitian
    apply Complex.ext
    · simpa using hre
    · simpa using trace_mul_im_eq_zero_of_isHermitian hX hK
  have hZ : ∀ t : Fin IB.card,
      partialTraceB (X * Matrix.kronecker (1 : CMatrix a) (IB.povm.effects t)) = 0 := by
    intro t
    refine IA.separates
      (partialTraceB_mul_kronecker_one_isHermitian hX (IB.povm.pos t).isHermitian) (fun s => ?_)
    rw [trace_partialTraceB_mul_eq, htr s t, Complex.zero_re]
  have hB : ∀ i i' : a, (Matrix.of fun j l : b => X (i, j) (i', l)) = 0 := by
    intro i i'
    refine eq_zero_of_trace_mul_effects IB (fun t => ?_)
    have hBt : ((Matrix.of fun j l : b => X (i, j) (i', l)) * IB.povm.effects t).trace =
        partialTraceB (X * Matrix.kronecker (1 : CMatrix a) (IB.povm.effects t)) i i' := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [partialTraceB_mul_kronecker_one_apply]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => rfl
    rw [hBt, hZ t, Matrix.zero_apply]
  have hX0 : X = 0 := by
    ext ⟨i, j⟩ ⟨i', l⟩
    simp only [Matrix.zero_apply]
    exact congrArg (fun M : CMatrix b => M j l) (hB i i')
  rw [hXdef] at hX0
  exact sub_eq_zero.mp hX0

/-- The separating measurement and score of lines 1005–1009. -/
structure SeparatingMeasurement (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) where
  score : LocalScore a b ρ
  cardA : ℕ
  cardB : ℕ
  povmA : POVM (Fin cardA) a
  povmB : POVM (Fin cardB) b
  equiv : Fin cardA × Fin cardB ≃ Fin score.card
  hmean : ∑ o : Fin cardA × Fin cardB, localLaw povmA povmB ρ o * score.score (equiv o) = score.mean
  hsep : ∀ σ ∈ separableSet a b 1,
    ∑ o : Fin cardA × Fin cardB,
      localLaw povmA povmB (σ.reindex (pairOneEquiv a b).symm) o * score.score (equiv o) ≤
        score.mean - score.gap

/-! ### The law of the product measurement on matrices -/

/-- The outcome law of the product of two local measurements on one pair, read
on the matrix of a state of `Pair a b 1`: the matrix is transported to
`Prod a b` by `pairOneEquiv`. -/
private def localLawMatrix {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {cardA cardB : ℕ} (MA : POVM (Fin cardA) a) (MB : POVM (Fin cardB) b)
    (M : CMatrix (Pair a b 1)) : Fin cardA × Fin cardB → ℝ :=
  fun o => (WireFam.matReindex (pairOneEquiv a b).symm M *
    Matrix.kronecker (MA.effects o.1) (MB.effects o.2)).trace.re

/-- On the matrix of a state, `localLawMatrix` is `localLaw` of the state
reindexed to `Prod a b`. -/
private theorem localLawMatrix_state {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {cardA cardB : ℕ} (MA : POVM (Fin cardA) a) (MB : POVM (Fin cardB) b)
    (σ : State (Pair a b 1)) :
    localLawMatrix MA MB σ.matrix = localLaw MA MB (σ.reindex (pairOneEquiv a b).symm) := rfl

/-- The sum of the kronecker products over a product index type is the kronecker
product of the sums. -/
private theorem sum_kronecker_prod {a b : Type} [Fintype a] [Fintype b] {m n : ℕ}
    (A : Fin m → CMatrix a) (B : Fin n → CMatrix b) :
    (∑ o : Fin m × Fin n, Matrix.kronecker (A o.1) (B o.2)) =
      Matrix.kronecker (∑ s, A s) (∑ t, B t) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.kronecker, Matrix.kronecker_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  exact (Finset.sum_mul_sum _ _ _ _).symm

/-- The outcome law of a product measurement is normalized. -/
private theorem sum_localLaw {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {cardA cardB : ℕ} (MA : POVM (Fin cardA) a) (MB : POVM (Fin cardB) b) (τ : State (Prod a b)) :
    ∑ o : Fin cardA × Fin cardB, localLaw MA MB τ o = 1 := by
  have hk : (∑ o : Fin cardA × Fin cardB,
      Matrix.kronecker (MA.effects o.1) (MB.effects o.2)) = 1 := by
    rw [sum_kronecker_prod, MA.sum_eq_one, MB.sum_eq_one]
    exact Matrix.one_kronecker_one
  simp only [localLaw]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hk, Matrix.mul_one,
    τ.trace_re_eq_one]

/-! ### Continuity and convexity of the law image -/

/-- The real part of the trace of a real linear combination of matrices times a
fixed matrix. -/
private theorem trace_re_add_smul_mul {X : Type} [Fintype X] [DecidableEq X] (A B T : CMatrix X)
    (r s : ℝ) :
    ((r • A + s • B) * T).trace.re = r * (A * T).trace.re + s * (B * T).trace.re := by
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Complex.add_re]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

/-- Reindexing a matrix is real-linear. -/
private theorem matReindex_add_smul {X Y : Type} (e : X ≃ Y) (M₁ M₂ : CMatrix X) (r s : ℝ) :
    WireFam.matReindex e (r • M₁ + s • M₂) =
      r • WireFam.matReindex e M₁ + s • WireFam.matReindex e M₂ := by
  ext i j
  simp only [WireFam.matReindex_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]

/-- The law map on matrices is real-linear. -/
private theorem localLawMatrix_add_smul {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {cardA cardB : ℕ} (MA : POVM (Fin cardA) a) (MB : POVM (Fin cardB) b)
    (M₁ M₂ : CMatrix (Pair a b 1)) (r s : ℝ) :
    localLawMatrix MA MB (r • M₁ + s • M₂) =
      r • localLawMatrix MA MB M₁ + s • localLawMatrix MA MB M₂ := by
  ext o
  simp only [localLawMatrix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [matReindex_add_smul, trace_re_add_smul_mul]

/-- The law map on matrices is continuous. -/
private theorem continuous_localLawMatrix {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {cardA cardB : ℕ} (MA : POVM (Fin cardA) a) (MB : POVM (Fin cardB) b) :
    Continuous (localLawMatrix MA MB) := by
  refine continuous_pi fun o => ?_
  unfold localLawMatrix
  refine Complex.continuous_re.comp (Continuous.matrix_trace ?_)
  have hsub : Continuous (fun M : CMatrix (Pair a b 1) =>
      WireFam.matReindex (pairOneEquiv a b).symm M) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact ((continuous_apply ((pairOneEquiv a b).symm.symm j)).comp
      (continuous_apply ((pairOneEquiv a b).symm.symm i))).congr fun _ => rfl
  exact hsub.matrix_mul continuous_const

/-- The laws of the separable states of one pair form a convex set. -/
private theorem convex_image_localLawMatrix {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {cardA cardB : ℕ} (MA : POVM (Fin cardA) a) (MB : POVM (Fin cardB) b) :
    Convex ℝ (localLawMatrix MA MB '' separableMatrixSet a b 1) := by
  rintro x ⟨M₁, hM₁, rfl⟩ y ⟨M₂, hM₂, rfl⟩ r s hr hs hrs
  refine ⟨r • M₁ + s • M₂, convex_separableMatrixSet a b 1 hM₁ hM₂ hr hs hrs, ?_⟩
  exact localLawMatrix_add_smul MA MB M₁ M₂ r s

/-- The laws of the separable states of one pair form a closed set. -/
private theorem isClosed_image_localLawMatrix {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {cardA cardB : ℕ} (MA : POVM (Fin cardA) a) (MB : POVM (Fin cardB) b) :
    IsClosed (localLawMatrix MA MB '' separableMatrixSet a b 1) :=
  ((isCompact_separableMatrixSet a b 1).image (continuous_localLawMatrix MA MB)).isClosed

/-! ### The separation -/

/-- The separating measurement and the score of lines 1005–1009: the two
informationally complete local measurements of `exists_infoCompletePOVM`, with
a score in `[0,1]` whose mean on `ρ` exceeds its mean on every separable state
of one pair by a positive gap. -/
noncomputable def exists_separatingMeasurement {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ : State (Prod a b)) (hent : ¬ Decoupling.Converse.IsSeparable ρ) :
    SeparatingMeasurement a b ρ := by
  haveI ha : Nonempty a := ρ.nonempty.map Prod.fst
  haveI hb : Nonempty b := ρ.nonempty.map Prod.snd
  let IA : InfoCompletePOVM a := exists_infoCompletePOVM a
  let IB : InfoCompletePOVM b := exists_infoCompletePOVM b
  let K : Set (Fin IA.card × Fin IB.card → ℝ) :=
    localLawMatrix IA.povm IB.povm '' separableMatrixSet a b 1
  have hKconv : Convex ℝ K := convex_image_localLawMatrix IA.povm IB.povm
  have hKclosed : IsClosed K := isClosed_image_localLawMatrix IA.povm IB.povm
  have hKne : K.Nonempty := by
    obtain ⟨τ₀, hτ₀⟩ := separableSet_nonempty a b 1
    exact ⟨localLawMatrix IA.povm IB.povm τ₀.matrix, τ₀.matrix, ⟨τ₀, hτ₀, rfl⟩, rfl⟩
  have hnotmem : localLaw IA.povm IB.povm ρ ∉ K := by
    rintro ⟨_, ⟨σ, hσ, rfl⟩, hM⟩
    have hlaw : ∀ o, localLaw IA.povm IB.povm (σ.reindex (pairOneEquiv a b).symm) o =
        localLaw IA.povm IB.povm ρ o := fun o => congrFun hM o
    have heq : σ.reindex (pairOneEquiv a b).symm = ρ :=
      product_law_injective IA IB (σ.reindex (pairOneEquiv a b).symm) ρ hlaw
    have hsep : IsSeparable (σ.reindex (pairOneEquiv a b).symm) :=
      (isSeparable_reindex_iff_prodCongr (ρ := σ) (Equiv.prodPUnit a) (Equiv.prodPUnit b)).mpr hσ
    rw [heq] at hsep
    exact hent hsep
  have hHB : ∃ (f : StrongDual ℝ (Fin IA.card × Fin IB.card → ℝ)) (v : ℝ),
      (∀ y ∈ K, f y < v) ∧ v < f (localLaw IA.povm IB.povm ρ) :=
    geometric_hahn_banach_closed_point hKconv hKclosed hnotmem
  let f : StrongDual ℝ (Fin IA.card × Fin IB.card → ℝ) := hHB.choose
  let v : ℝ := hHB.choose_spec.choose
  have hKv : ∀ y ∈ K, f y < v := hHB.choose_spec.choose_spec.1
  have hv : v < f (localLaw IA.povm IB.povm ρ) := hHB.choose_spec.choose_spec.2
  let g : Fin IA.card × Fin IB.card → ℝ := fun o => f (Pi.single o 1)
  haveI hne : Nonempty (Fin IA.card × Fin IB.card) := by
    have ha' : 0 < IA.card := by
      change 0 < Fintype.card (a ⊕ (a × a × Fin 4))
      exact Fintype.card_pos_iff.mpr (Nonempty.map Sum.inl ha)
    have hb' : 0 < IB.card := by
      change 0 < Fintype.card (b ⊕ (b × b × Fin 4))
      exact Fintype.card_pos_iff.mpr (Nonempty.map Sum.inl hb)
    exact ⟨(⟨0, ha'⟩, ⟨0, hb'⟩)⟩
  let gmin : ℝ := Finset.univ.inf' Finset.univ_nonempty g
  let gmax : ℝ := Finset.univ.sup' Finset.univ_nonempty g
  have hdecomp : ∀ y : Fin IA.card × Fin IB.card → ℝ, f y = ∑ o, y o * g o := by
    intro y
    have hy : y = ∑ o, y o • Pi.single o (1 : ℝ) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      exact (Fintype.sum_ite_eq i y).symm
    calc f y = f (∑ o, y o • Pi.single o (1 : ℝ)) := by rw [← hy]
      _ = ∑ o, f (y o • Pi.single o (1 : ℝ)) := map_sum f _ _
      _ = ∑ o, y o * g o := by
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [map_smul, smul_eq_mul]
  have hsum1 : ∀ y ∈ K, ∑ o, y o = 1 := by
    rintro y ⟨_, ⟨σ, _, rfl⟩, rfl⟩
    exact sum_localLaw IA.povm IB.povm (σ.reindex (pairOneEquiv a b).symm)
  have hD : 0 < gmax - gmin := by
    by_contra hle
    have hle' : gmax - gmin ≤ 0 := le_of_not_gt hle
    have hconst : ∀ o, g o = gmin := by
      intro o
      have h1 : gmin ≤ g o := Finset.inf'_le g (Finset.mem_univ o)
      have h2 : g o ≤ gmax := Finset.le_sup' g (Finset.mem_univ o)
      linarith
    have hfy : ∀ y : Fin IA.card × Fin IB.card → ℝ, ∑ o, y o = 1 → f y = gmin := by
      intro y hy
      rw [hdecomp y, Finset.sum_congr rfl (fun o _ => by rw [hconst o]), ← Finset.sum_mul, hy,
        one_mul]
    obtain ⟨y₀, hy₀⟩ := hKne
    have h1 : f y₀ = gmin := hfy y₀ (hsum1 y₀ hy₀)
    have h2 : f (localLaw IA.povm IB.povm ρ) = gmin :=
      hfy _ (sum_localLaw IA.povm IB.povm ρ)
    linarith [hKv y₀ hy₀, hv]
  let D : ℝ := gmax - gmin
  let meanVal : ℝ := (f (localLaw IA.povm IB.povm ρ) - gmin) / D
  let gapVal : ℝ := (f (localLaw IA.povm IB.povm ρ) - v) / D
  let scoreVal : Fin (IA.card * IB.card) → ℝ := fun i => (g (finProdFinEquiv.symm i) - gmin) / D
  have hsc : ∀ o : Fin IA.card × Fin IB.card, scoreVal (finProdFinEquiv o) = (g o - gmin) / D := by
    intro o
    simp only [scoreVal, Equiv.symm_apply_apply]
  have hlo : ∀ i : Fin (IA.card * IB.card), 0 ≤ scoreVal i := by
    intro i
    exact div_nonneg (sub_nonneg.mpr (Finset.inf'_le g (Finset.mem_univ _))) (le_of_lt hD)
  have hhi : ∀ i : Fin (IA.card * IB.card), scoreVal i ≤ 1 := by
    intro i
    rw [div_le_iff₀ hD]
    have h2 : g (finProdFinEquiv.symm i) ≤ gmax := Finset.le_sup' g (Finset.mem_univ _)
    linarith
  let S : LocalScore a b ρ :=
    { card := IA.card * IB.card
      score := scoreVal
      mean := meanVal
      gap := gapVal
      hgap := div_pos (sub_pos.mpr hv) hD
      hscore0 := hlo
      hscore1 := hhi }
  refine
    { score := S
      cardA := IA.card
      cardB := IB.card
      povmA := IA.povm
      povmB := IB.povm
      equiv := finProdFinEquiv
      hmean := ?_
      hsep := ?_ }
  · change ∑ o : Fin IA.card × Fin IB.card,
        localLaw IA.povm IB.povm ρ o * scoreVal (finProdFinEquiv o) = meanVal
    simp_rw [hsc]
    have h2 : (∑ o : Fin IA.card × Fin IB.card,
          localLaw IA.povm IB.povm ρ o * ((g o - gmin) / D)) =
        ((∑ o : Fin IA.card × Fin IB.card, localLaw IA.povm IB.povm ρ o * g o) -
          gmin * (∑ o : Fin IA.card × Fin IB.card, localLaw IA.povm IB.povm ρ o)) / D := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun o _ => by ring
    rw [h2, ← hdecomp (localLaw IA.povm IB.povm ρ), sum_localLaw IA.povm IB.povm ρ, mul_one]
  · intro σ hσ
    let y : Fin IA.card × Fin IB.card → ℝ :=
      localLaw IA.povm IB.povm (σ.reindex (pairOneEquiv a b).symm)
    have hy : y ∈ K := ⟨σ.matrix, ⟨σ, hσ, rfl⟩, rfl⟩
    have hlt : f y < v := hKv y hy
    have hsum1y : ∑ o, y o = 1 := hsum1 y hy
    change ∑ o : Fin IA.card × Fin IB.card, y o * scoreVal (finProdFinEquiv o) ≤ meanVal - gapVal
    simp_rw [hsc]
    have h2 : (∑ o : Fin IA.card × Fin IB.card, y o * ((g o - gmin) / D)) =
        ((∑ o : Fin IA.card × Fin IB.card, y o * g o) -
          gmin * (∑ o : Fin IA.card × Fin IB.card, y o)) / D := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun o _ => by ring
    have hcalc : (∑ o : Fin IA.card × Fin IB.card, y o * ((g o - gmin) / D)) =
        (f y - gmin) / D := by
      rw [h2, ← hdecomp y, hsum1y, mul_one]
    have hle : (f y - gmin) / D ≤ (v - gmin) / D :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hD)
    have hmg : meanVal - gapVal = (v - gmin) / D := by
      dsimp only [meanVal, gapVal]
      rw [← sub_div]
      ring
    rw [hcalc, hmg]
    exact hle

end

end Decoupling.Converse
