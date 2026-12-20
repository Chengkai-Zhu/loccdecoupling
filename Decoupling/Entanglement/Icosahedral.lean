import QIT.Entanglement.PPT
import QIT.Util.SDP.HermitianPSDTraceDuality
import QIT.Entanglement.Separable
import Decoupling.LOCC.Core
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The icosahedral PPT bound-entangled example

This module formalizes Proposition `sm:prop:ico` of the supplement: the
rank-4 / rank-5 projector pair `P, Q` built from the six icosahedral axes
`a_i` and their Galois conjugates `b_i`, the LOCC-implementable twirl
`𝒯`, and the sharp separability threshold `p ≤ 8/9` of the family
`σ_p = p P/4 + (1 - p) Q/5`.

The finite algebraic data (the six axes, the 60 icosahedral rotations, the
scaled projectors `6Q`, `6P` and all finite matrix identities) are
represented in the quadratic integer ring `ℤ[φ]` (`IPhi`, with
`φ² = φ + 1`) and verified by kernel computation (`decide`).  The embedding
`ic : ℤ[φ] →+* ℂ` sends `φ` to `(1 + √5)/2`.

The main exported statements are:
* `innerA_mul_innerB`, `innerA_sq`, `innerB_sq`, `inner_prodAmp`,
  `prodGram_eq_formula`, `prodGram_mul_self`, `prodGram_trace`,
  `prodGram_rank` (the six axis vectors, their inner products and Gram
  matrix `(6I - J)/5`);
* `icoQ_isProj`, `icoP_isProj`, `rank_icoQ`, `rank_icoP`,
  `partialTransposeB_icoQ`, `partialTransposeB_icoP`, `icoQ_eq_paper`
  (the rank-5/rank-4 orthogonal projectors `Q = (5/6) Σ A_i ⊗ B_i`,
  `P = I - Q`, fixed by partial transposition);
* the finite icosahedral group data `icoMats`, `icoUc`, `icoVc`, `icoW`,
  `icoRotations_mul_closed`, `icoRotations_inv_closed`,
  `icoAxis_action_summary`, `icoOrder_counts`, `icoTraceW_counts`,
  `trace_icoW_eq_int`, `icoUc_entries_Qsqrt5`, `icoVc_eq_automorphism`
  (explicit 60 rotations, closure, action on the six axes, orders and
  traces, and the Galois automorphism `φ ↦ 1 - φ`);
* `icoTwirlLin_eq_twirl`, `trace_icoTwirlLin`, `icoTwirlLin_range_eq_span`,
  `icoTwirl_implemented_by_LOCC`, `icoTwirlProtocol_realization_apply`,
  `icoTwirlProtocol_maxBellCost` (the group average equals Eq. `eq:twirl`
  and is realized by a genuine adaptive LOCC protocol with deterministic
  Bell cap `0`);
* `ico_isPPT_sigma` (PPT for every `p ∈ [0,1]`);
* `squared_overlap_1_45`, `sigmaZero_separable`, `sigma89_separable`,
  `separable_P_weight_le`, `isSeparable_sigma_iff` (the exact separability
  threshold `p ≤ 8/9`, for all `p ∈ [0,1]`).
-/

open scoped BigOperators ComplexOrder MatrixOrder NNReal Matrix
open QIT
open Decoupling.LOCC

namespace Decoupling.Entanglement.Icosahedral

universe w

noncomputable section

/-! ## The ring `ℤ[φ]` and the embedding into `ℂ` -/

/-- Element `a + b φ` of `ℤ[φ]`, where `φ = (1 + √5)/2` satisfies `φ² = φ + 1`. -/
structure IPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace IPhi

def zero : IPhi := ⟨0, 0⟩
def one : IPhi := ⟨1, 0⟩
def add (x y : IPhi) : IPhi := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : IPhi) : IPhi := ⟨-x.a, -x.b⟩
def mul (x y : IPhi) : IPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

@[ext] theorem ext {x y : IPhi} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

instance : Zero IPhi := ⟨zero⟩
instance : One IPhi := ⟨one⟩
instance : Add IPhi := ⟨add⟩
instance : Neg IPhi := ⟨neg⟩
instance : Mul IPhi := ⟨mul⟩

@[simp] lemma zero_a : (0 : IPhi).a = 0 := rfl
@[simp] lemma zero_b : (0 : IPhi).b = 0 := rfl
@[simp] lemma one_a : (1 : IPhi).a = 1 := rfl
@[simp] lemma one_b : (1 : IPhi).b = 0 := rfl
@[simp] lemma add_a (x y : IPhi) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : IPhi) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : IPhi) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : IPhi) : (-x).b = -x.b := rfl
@[simp] lemma mul_a (x y : IPhi) : (x * y).a = x.a * y.a + x.b * y.b := rfl
@[simp] lemma mul_b (x y : IPhi) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl

instance : CommRing IPhi :=
  CommRing.ofMinimalAxioms
    (by intros x y z; ext <;> simp <;> ring)
    (by intros x; ext <;> simp)
    (by intros x; ext <;> simp)
    (by intros x y z; ext <;> simp <;> ring)
    (by intros x y; ext <;> simp <;> ring)
    (by intros x; ext <;> simp)
    (by intros x y z; ext <;> simp <;> ring)

/-- The field automorphism `φ ↦ 1 - φ` of `ℤ[φ]`. -/
def isigFun (x : IPhi) : IPhi := ⟨x.a + x.b, -x.b⟩

@[simp] lemma isigFun_a (x : IPhi) : (isigFun x).a = x.a + x.b := rfl
@[simp] lemma isigFun_b (x : IPhi) : (isigFun x).b = -x.b := rfl

/-- The Galois automorphism `√5 ↦ -√5`, i.e. `φ ↦ 1 - φ`, as a ring endomorphism
of `ℤ[φ]`. -/
def isig : IPhi →+* IPhi where
  toFun := isigFun
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' := by intro x y; ext <;> simp [isigFun] <;> ring
  map_mul' := by intro x y; ext <;> simp [isigFun, mul_a, mul_b] <;> ring

@[simp] lemma isig_apply (x : IPhi) : isig x = isigFun x := rfl

lemma isig_isig (x : IPhi) : isig (isig x) = x := by
  ext <;> simp [isigFun]

end IPhi

/-- `φ = (1 + √5)/2` as a real number. -/
def phiR : ℝ := (1 + Real.sqrt 5) / 2

lemma phiR_sq : phiR ^ 2 = phiR + 1 := by
  unfold phiR
  have h : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]

lemma phiR_pos : 0 < phiR := by
  unfold phiR
  have := Real.sqrt_nonneg 5
  linarith

lemma phiR_lt_two : phiR < 2 := by
  unfold phiR
  have := sqrt5_lt_three
  linarith

lemma two_add_phiR_pos : 0 < 2 + phiR := by linarith [phiR_pos]

lemma three_sub_phiR_pos : 0 < 3 - phiR := by linarith [phiR_lt_two]

/-- The embedding `ℤ[φ] → ℝ`, sending `φ ↦ (1+√5)/2`. -/
def icRealFun (x : IPhi) : ℝ := (x.a : ℝ) + (x.b : ℝ) * phiR

def icReal : IPhi →+* ℝ where
  toFun := icRealFun
  map_one' := by unfold icRealFun; simp
  map_zero' := by unfold icRealFun; simp
  map_add' := by intro x y; simp [icRealFun]; ring
  map_mul' := by
    intro x y
    simp only [icRealFun, IPhi.mul_a, IPhi.mul_b]
    push_cast
    ring_nf
    rw [phiR_sq]
    ring

/-- The embedding `ic : ℤ[φ] →+* ℂ` sending `φ ↦ (1+√5)/2`. -/
def ic : IPhi →+* ℂ := Complex.ofRealHom.comp icReal

@[simp] lemma star_ic (x : IPhi) : star (ic x) = ic x := by
  simp [ic]

lemma ic_apply (x : IPhi) : ic x = ((icRealFun x : ℝ) : ℂ) := rfl

@[simp] lemma ic_zero : ic 0 = 0 := map_zero ic
@[simp] lemma ic_one : ic 1 = 1 := map_one ic

lemma ic_add (x y : IPhi) : ic (x + y) = ic x + ic y := map_add ic x y
lemma ic_mul (x y : IPhi) : ic (x * y) = ic x * ic y := map_mul ic x y

/-- In `ℤ[φ]`, `2 + φ`. -/
def I2p : IPhi := ⟨2, 1⟩
/-- In `ℤ[φ]`, `3 - φ`. -/
def I3m : IPhi := ⟨3, -1⟩
/-- In `ℤ[φ]`, `5`. -/
def I5 : IPhi := ⟨5, 0⟩

@[simp] lemma ic_I2p : ic I2p = ((2 + phiR : ℝ) : ℂ) := by
  simp [ic, icReal, icRealFun, I2p]

@[simp] lemma ic_I3m : ic I3m = ((3 - phiR : ℝ) : ℂ) := by
  simp [ic, icReal, icRealFun, I3m]; ring

@[simp] lemma ic_I5 : ic I5 = 5 := by
  simp [ic, icReal, icRealFun, I5]

lemma ic_six : ic (6 : IPhi) = 6 := by
  have h : (6 : IPhi) = (⟨6, 0⟩ : IPhi) := by decide
  rw [h]
  norm_num [ic, icReal, icRealFun]

lemma ic_two : ic (⟨2, 0⟩ : IPhi) = 2 := by
  norm_num [ic, icReal, icRealFun]

lemma ic_five : ic (5 : IPhi) = 5 := by
  have h : (5 : IPhi) = (⟨5, 0⟩ : IPhi) := by decide
  rw [h]
  norm_num [ic, icReal, icRealFun]

lemma ic_I2p_mul_I3m : ic I2p * ic I3m = 5 := by
  rw [ic_I2p, ic_I3m]
  have hR : (2 + phiR : ℝ) * (3 - phiR) = 5 := by
    linear_combination -phiR_sq
  exact_mod_cast hR

lemma I2p_mul_I3m : I2p * I3m = I5 := by decide

/-! ## Matrices over `ℤ[φ]` and the complex embedding -/

abbrev Qutrit := Fin 3
abbrev Bipartite := Prod Qutrit Qutrit

abbrev Mat3 := Matrix Qutrit Qutrit IPhi
abbrev Mat9 := Matrix Bipartite Bipartite IPhi

/-- The six vectors `(0, 0), (1, 0), (0, 1)`, i.e. `0, 1, φ`, as a `Fin 3`-vector. -/
def vec3 (x y z : IPhi) : Qutrit → IPhi := fun j => match j.val with
  | 0 => x
  | 1 => y
  | _ => z

/-- Enumeration of the six axes `a_0, ..., a_5`: index `2s + ε` is the `s`-fold
cyclic coordinate shift of `(0, 1, (-1)^ε φ)`. -/
def aRaw : Fin 6 → Qutrit → IPhi := fun i => match i.val with
  | 0 => vec3 ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩
  | 1 => vec3 ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, -1⟩
  | 2 => vec3 ⟨0, 1⟩ ⟨0, 0⟩ ⟨1, 0⟩
  | 3 => vec3 ⟨0, -1⟩ ⟨0, 0⟩ ⟨1, 0⟩
  | 4 => vec3 ⟨1, 0⟩ ⟨0, 1⟩ ⟨0, 0⟩
  | 5 => vec3 ⟨1, 0⟩ ⟨0, -1⟩ ⟨0, 0⟩
  | _ => vec3 ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩

/-- The Galois conjugate raw axes `b_i`: `b_i` is `a_i` with `φ` replaced by `1 - φ`. -/
def bRaw (i : Fin 6) (j : Qutrit) : IPhi := IPhi.isig (aRaw i j)

/-- Dot product of two raw vectors over `ℤ[φ]`. -/
def rawDot (i j : Fin 6) : IPhi :=
  aRaw i 0 * aRaw j 0 + aRaw i 1 * aRaw j 1 + aRaw i 2 * aRaw j 2

/-- Dot product of two conjugate raw vectors over `ℤ[φ]`. -/
def rawDotB (i j : Fin 6) : IPhi :=
  bRaw i 0 * bRaw j 0 + bRaw i 1 * bRaw j 1 + bRaw i 2 * bRaw j 2

lemma rawDot_diag : ∀ i : Fin 6, rawDot i i = I2p := by decide
lemma rawDotB_diag : ∀ i : Fin 6, rawDotB i i = I3m := by decide

/-- `⟨a_i|a_j⟩⟨b_i|b_j⟩ = -1/5` for `i ≠ j` (and `1` for `i = j`), in raw form
`(a_i·a_j)(b_i·b_j) = -1` for `i ≠ j` and `5` for `i = j`. -/
lemma rawDot_mul_rawDotB :
    ∀ i j : Fin 6, rawDot i j * rawDotB i j = if i = j then I5 else ⟨-1, 0⟩ := by decide

/-- `|⟨a_i|a_j⟩|² = 1/5` for `i ≠ j` in raw form: `5 (a_i·a_j)² = (2+φ)²`. -/
lemma rawDot_sq :
    ∀ i j : Fin 6, 5 * (rawDot i j * rawDot i j) =
      (if i = j then (5 : IPhi) else 1) * (I2p * I2p) := by decide

/-- `|⟨b_i|b_j⟩|² = 1/5` for `i ≠ j` in raw form: `5 (b_i·b_j)² = (3-φ)²`. -/
lemma rawDotB_sq :
    ∀ i j : Fin 6, 5 * (rawDotB i j * rawDotB i j) =
      (if i = j then (5 : IPhi) else 1) * (I3m * I3m) := by decide

/-- Norm normalization of the axes: `‖a_i‖² = 2 + φ`. -/
lemma rawDot_diag_eq (i : Fin 6) : rawDot i i = I2p := rawDot_diag i

/-- Norm normalization of the conjugate axes: `‖b_i‖² = 3 - φ`. -/
lemma rawDotB_diag_eq (i : Fin 6) : rawDotB i i = I3m := rawDotB_diag i

/-- The real normalization `√(2 + φ)` of the `a_i`. -/
def normA : ℝ := Real.sqrt (2 + phiR)
/-- The real normalization `√(3 - φ)` of the `b_i`. -/
def normB : ℝ := Real.sqrt (3 - phiR)

lemma normA_pos : 0 < normA := Real.sqrt_pos.mpr two_add_phiR_pos
lemma normB_pos : 0 < normB := Real.sqrt_pos.mpr three_sub_phiR_pos

lemma normA_sq_real : normA ^ 2 = 2 + phiR := Real.sq_sqrt two_add_phiR_pos.le
lemma normB_sq_real : normB ^ 2 = 3 - phiR := Real.sq_sqrt three_sub_phiR_pos.le

lemma normA_sq : (normA : ℂ) ^ 2 = ic I2p := by
  rw [ic_I2p]
  have : (normA : ℂ) ^ 2 = ((normA ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, normA_sq_real]

lemma normB_sq : (normB : ℂ) ^ 2 = ic I3m := by
  rw [ic_I3m]
  have : (normB : ℂ) ^ 2 = ((normB ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, normB_sq_real]

/-- Complex amplitudes of the normalized unit vectors `a_i = raw_i / √(2+φ)`. -/
def aAmp (i : Fin 6) : Qutrit → ℂ := fun c => ic (aRaw i c) * ((normA : ℂ))⁻¹

/-- Complex amplitudes of the normalized unit vectors `b_i = braw_i / √(3-φ)`. -/
def bAmp (i : Fin 6) : Qutrit → ℂ := fun c => ic (bRaw i c) * ((normB : ℂ))⁻¹

lemma star_aAmp (i : Fin 6) (c : Qutrit) : star (aAmp i c) = aAmp i c := by
  simp [aAmp, star_ic]

lemma star_bAmp (i : Fin 6) (c : Qutrit) : star (bAmp i c) = bAmp i c := by
  simp [bAmp, star_ic]

/-- Inner product `⟨a_i, a_j⟩` of the normalized axes. -/
def innerA (i j : Fin 6) : ℂ := ic (rawDot i j) * (ic I2p)⁻¹

/-- Inner product `⟨b_i, b_j⟩` of the normalized conjugate axes. -/
def innerB (i j : Fin 6) : ℂ := ic (rawDotB i j) * (ic I3m)⁻¹

lemma innerA_diag (i : Fin 6) : innerA i i = 1 := by
  rw [innerA, rawDot_diag]
  have h : ic I2p ≠ 0 := by
    rw [ic_I2p]
    exact_mod_cast two_add_phiR_pos.ne'
  exact mul_inv_cancel₀ h

lemma innerB_diag (i : Fin 6) : innerB i i = 1 := by
  rw [innerB, rawDotB_diag]
  have h : ic I3m ≠ 0 := by
    rw [ic_I3m]
    exact_mod_cast three_sub_phiR_pos.ne'
  exact mul_inv_cancel₀ h

lemma innerA_compute (i j : Fin 6) :
    ∑ c : Qutrit, (aAmp i c) * star (aAmp j c) = innerA i j := by
  rw [Fin.sum_univ_three]
  simp only [star_aAmp]
  have hnum : ic (aRaw i 0) * ic (aRaw j 0) + ic (aRaw i 1) * ic (aRaw j 1) +
      ic (aRaw i 2) * ic (aRaw j 2) = ic (rawDot i j) := by
    rw [rawDot, map_add, map_add, map_mul, map_mul, map_mul]
  have hn0 : (normA : ℂ) ≠ 0 := by exact_mod_cast normA_pos.ne'
  have hstep : aAmp i 0 * aAmp j 0 + aAmp i 1 * aAmp j 1 + aAmp i 2 * aAmp j 2
      = (ic (rawDot i j)) * (((normA : ℂ) ^ 2)⁻¹) := by
    simp only [aAmp]
    rw [← hnum]
    field_simp [hn0]
  rw [hstep, normA_sq, innerA]

lemma innerB_compute (i j : Fin 6) :
    ∑ c : Qutrit, (bAmp i c) * star (bAmp j c) = innerB i j := by
  rw [Fin.sum_univ_three]
  simp only [star_bAmp]
  have hnum : ic (bRaw i 0) * ic (bRaw j 0) + ic (bRaw i 1) * ic (bRaw j 1) +
      ic (bRaw i 2) * ic (bRaw j 2) = ic (rawDotB i j) := by
    rw [rawDotB, map_add, map_add, map_mul, map_mul, map_mul]
  have hn0 : (normB : ℂ) ≠ 0 := by exact_mod_cast normB_pos.ne'
  have hstep : bAmp i 0 * bAmp j 0 + bAmp i 1 * bAmp j 1 + bAmp i 2 * bAmp j 2
      = (ic (rawDotB i j)) * (((normB : ℂ) ^ 2)⁻¹) := by
    simp only [bAmp]
    rw [← hnum]
    field_simp [hn0]
  rw [hstep, normB_sq, innerB]

/-- The inner product identity `⟨a_i|a_j⟩⟨b_i|b_j⟩ = -1/5` for `i ≠ j`. -/
theorem innerA_mul_innerB (i j : Fin 6) (hij : i ≠ j) :
    innerA i j * innerB i j = -1 / 5 := by
  rw [innerA, innerB]
  have h := rawDot_mul_rawDotB i j
  rw [ite_eq_right hij] at h
  have h5 : ic (rawDot i j) * ic (rawDotB i j) = -1 := by
    rw [← ic_mul, h]
    simp [ic, icReal, icRealFun]
  have hden : ic I2p * ic I3m = 5 := ic_I2p_mul_I3m
  have hI2 : ic I2p ≠ 0 := by
    rw [ic_I2p]; exact_mod_cast two_add_phiR_pos.ne'
  have hI3 : ic I3m ≠ 0 := by
    rw [ic_I3m]; exact_mod_cast three_sub_phiR_pos.ne'
  have hprod : (ic I2p * ic I3m) ≠ 0 := by rw [hden]; norm_num
  field_simp [hI2, hI3]
  rw [h5, hden]
  norm_num

/-- `|⟨a_i|a_j⟩|² = 1/5` for `i ≠ j`. -/
theorem innerA_sq (i j : Fin 6) (hij : i ≠ j) :
    innerA i j ^ 2 = 1 / 5 := by
  rw [innerA]
  have h := rawDot_sq i j
  rw [ite_eq_right hij] at h
  have h' : (5 : IPhi) * (rawDot i j * rawDot i j) = I2p * I2p := by
    simpa using h
  have hcast : ic (rawDot i j) ^ 2 * 5 = ic I2p ^ 2 := by
    have hc := congrArg ic h'
    simp only [map_mul] at hc
    have e1 : ic (rawDot i j) * ic (rawDot i j) = ic (rawDot i j) ^ 2 := by ring
    have e2 : ic I2p * ic I2p = ic I2p ^ 2 := by ring
    rw [e1, e2, ic_five] at hc
    linear_combination hc
  have hI2 : ic I2p ≠ 0 := by
    rw [ic_I2p]; exact_mod_cast two_add_phiR_pos.ne'
  rw [mul_pow, inv_pow]
  field_simp [hI2]
  linear_combination hcast

/-- `|⟨b_i|b_j⟩|² = 1/5` for `i ≠ j`. -/
theorem innerB_sq (i j : Fin 6) (hij : i ≠ j) :
    innerB i j ^ 2 = 1 / 5 := by
  rw [innerB]
  have h := rawDotB_sq i j
  rw [ite_eq_right hij] at h
  have h' : (5 : IPhi) * (rawDotB i j * rawDotB i j) = I3m * I3m := by
    simpa using h
  have hcast : ic (rawDotB i j) ^ 2 * 5 = ic I3m ^ 2 := by
    have hc := congrArg ic h'
    simp only [map_mul] at hc
    have e1 : ic (rawDotB i j) * ic (rawDotB i j) = ic (rawDotB i j) ^ 2 := by ring
    have e2 : ic I3m * ic I3m = ic I3m ^ 2 := by ring
    rw [e1, e2, ic_five] at hc
    linear_combination hc
  have hI3 : ic I3m ≠ 0 := by
    rw [ic_I3m]; exact_mod_cast three_sub_phiR_pos.ne'
  rw [mul_pow, inv_pow]
  field_simp [hI3]
  linear_combination hcast

/-- The six states `|a_i⟩⟨a_i|` on a qutrit. -/
def aPure (i : Fin 6) : PureVector Qutrit where
  amp := aAmp i
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    have h := innerA_compute i i
    rw [dotProduct]
    simpa [innerA_diag] using h

/-- The six states `|b_i⟩⟨b_i|` on a qutrit. -/
def bPure (i : Fin 6) : PureVector Qutrit where
  amp := bAmp i
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    have h := innerB_compute i i
    rw [dotProduct]
    simpa [innerB_diag] using h

/-- The pure qutrit state `A_i = |a_i⟩⟨a_i|`. -/
def aState (i : Fin 6) : State Qutrit := (aPure i).state

/-- The pure qutrit state `B_i = |b_i⟩⟨b_i|`. -/
def bState (i : Fin 6) : State Qutrit := (bPure i).state

lemma aState_matrix_apply (i : Fin 6) (r c : Qutrit) :
    (aState i).matrix r c = ic (aRaw i r * aRaw i c) * (ic I2p)⁻¹ := by
  have h0 : (aState i).matrix r c = aAmp i r * star (aAmp i c) := by
    simp [aState, aPure, PureVector.state_matrix_apply]
  rw [h0, star_aAmp]
  have hn0 : (normA : ℂ) ≠ 0 := by exact_mod_cast normA_pos.ne'
  calc aAmp i r * aAmp i c
      = (ic (aRaw i r) * ic (aRaw i c)) * (((normA : ℂ))⁻¹ * ((normA : ℂ))⁻¹) := by
          simp only [aAmp]; ring
    _ = ic (aRaw i r * aRaw i c) * (((normA : ℂ)) ^ 2)⁻¹ := by
          rw [← ic_mul, ← mul_inv]
          field_simp [hn0]
    _ = ic (aRaw i r * aRaw i c) * (ic I2p)⁻¹ := by rw [normA_sq]

lemma bState_matrix_apply (i : Fin 6) (r c : Qutrit) :
    (bState i).matrix r c = ic (bRaw i r * bRaw i c) * (ic I3m)⁻¹ := by
  have h0 : (bState i).matrix r c = bAmp i r * star (bAmp i c) := by
    simp [bState, bPure, PureVector.state_matrix_apply]
  rw [h0, star_bAmp]
  have hn0 : (normB : ℂ) ≠ 0 := by exact_mod_cast normB_pos.ne'
  calc bAmp i r * bAmp i c
      = (ic (bRaw i r) * ic (bRaw i c)) * (((normB : ℂ))⁻¹ * ((normB : ℂ))⁻¹) := by
          simp only [bAmp]; ring
    _ = ic (bRaw i r * bRaw i c) * (((normB : ℂ)) ^ 2)⁻¹ := by
          rw [← ic_mul, ← mul_inv]
          field_simp [hn0]
    _ = ic (bRaw i r * bRaw i c) * (ic I3m)⁻¹ := by rw [normB_sq]

/-! ## Partial transpose, `Q`, `P` and the state family `σ_p` -/

/-- The product vectors `rawA_i ⊗ rawB_i` in `ℤ[φ]^9`. -/
def rawProd (i : Fin 6) : Bipartite → IPhi := fun x => aRaw i x.1 * bRaw i x.2

/-- The scaled operator `6Q = Σ_i |rawProd_i⟩⟨rawProd_i|` with entries in `ℤ[φ]`. -/
def Qsc : Mat9 := fun x y => ∑ i : Fin 6, rawProd i x * rawProd i y

/-- The scaled operator `6P = 6I - 6Q` with entries in `ℤ[φ]`. -/
def Psc : Mat9 := (6 : IPhi) • (1 : Mat9) - Qsc

/-- Partial transposition on the second factor over `ℤ[φ]`. -/
def pTBInt (A : Mat9) : Mat9 := fun x y => A (x.1, y.2) (y.1, x.2)

lemma Qsc_mul_self : Qsc * Qsc = (6 : IPhi) • Qsc := by decide
lemma Qsc_symm : Qsc = Qsc.transpose := by decide
lemma Qsc_pTB : pTBInt Qsc = Qsc := by decide
lemma Qsc_trace : Matrix.trace Qsc = (⟨30, 0⟩ : IPhi) := by decide
lemma Psc_mul_self : Psc * Psc = (6 : IPhi) • Psc := by decide
lemma Psc_symm : Psc = Psc.transpose := by decide
lemma Psc_trace : Matrix.trace Psc = (⟨24, 0⟩ : IPhi) := by decide
lemma Psc_mul_Qsc : Psc * Qsc = 0 := by decide
lemma Qsc_mul_Psc : Qsc * Psc = 0 := by decide

lemma smul_icMap (c : IPhi) (A : Mat9) :
    ic.mapMatrix (c • A) = (ic c) • ic.mapMatrix A := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, ic_mul]


/-- The rank-5 projector `Q = (1/6) Σ_i |raw_i⟩⟨raw_i|`. -/
def icoQ : CMatrix Bipartite := (1 / 6 : ℂ) • ic.mapMatrix Qsc

/-- The rank-4 projection `P = I - Q`. -/
def icoP : CMatrix Bipartite := 1 - icoQ

lemma icoP_eq_scaled : icoP = (1 / 6 : ℂ) • ic.mapMatrix Psc := by
  rw [icoP, icoQ, Psc, map_sub, smul_icMap, map_one, ic_six]
  rw [smul_sub, smul_smul, show (1 / 6 : ℂ) * 6 = 1 by norm_num, one_smul]

lemma icoQ_mul_self : icoQ * icoQ = icoQ := by
  rw [icoQ, Matrix.smul_mul, Matrix.mul_smul, ← map_mul (ic.mapMatrix) Qsc Qsc,
    Qsc_mul_self, smul_icMap, ic_six]
  rw [smul_smul, smul_smul]
  norm_num

lemma icoQ_isHermitian : icoQ.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose]
  ext i j
  simp only [icoQ, Matrix.smul_apply, Matrix.transpose_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  have h := congrFun (congrFun Qsc_symm j) i
  simp only [Matrix.transpose_apply] at h
  rw [h]
  simp


/-! ## Basic positive-semidefiniteness and rank lemmas -/

/-- A Hermitian idempotent matrix is positive semidefinite. -/
lemma posSemidef_of_isHermitian_mul_self {n : Type} [Fintype n] [DecidableEq n]
    (A : CMatrix n) (hH : A.IsHermitian) (hI : A * A = A) : A.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH
  intro x
  have hAA : A = Matrix.conjTranspose A * A := by
    rw [hH.eq, hI]
  have hmul : A *ᵥ x = Matrix.conjTranspose A *ᵥ (A *ᵥ x) := by
    conv_lhs => rw [hAA]
    rw [Matrix.mulVec_mulVec]
  have hvec : star x ⬝ᵥ (A *ᵥ x) = star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    calc star x ⬝ᵥ (A *ᵥ x)
        = star x ⬝ᵥ (Matrix.conjTranspose A *ᵥ (A *ᵥ x)) := by
            conv_lhs => rw [hmul]
      _ = Matrix.vecMul (star x) (Matrix.conjTranspose A) ⬝ᵥ (A *ᵥ x) := by
            rw [Matrix.dotProduct_mulVec]
      _ = star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
            rw [← Matrix.star_mulVec (M := A) (v := x)]
  rw [hvec]
  exact dotProduct_star_self_nonneg _

/-- For a Hermitian idempotent matrix, its trace equals its rank. -/
lemma rank_eq_trace_of_proj {n : Type} [Fintype n] [DecidableEq n]
    (A : CMatrix n) (_hH : A.IsHermitian) (hI : A * A = A) :
    A.trace = (A.rank : ℂ) := by
  have hlin : IsIdempotentElem A.mulVecLin := by
    show A.mulVecLin * A.mulVecLin = A.mulVecLin
    apply LinearMap.ext
    intro v
    change A.mulVecLin (A.mulVecLin v) = A.mulVecLin v
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hI]
  have hproj : LinearMap.IsProj (LinearMap.range A.mulVecLin) A.mulVecLin :=
    (LinearMap.isProj_range_iff_isIdempotentElem (f := A.mulVecLin)).mpr hlin
  have htr := hproj.trace
  have hmat : LinearMap.trace ℂ (n → ℂ) A.mulVecLin = A.trace := by
    rw [← Matrix.trace_toLin'_eq A]
    rfl
  have hrank : A.rank = Module.finrank ℂ (LinearMap.range A.mulVecLin) := rfl
  rw [← hmat, htr, hrank]

/-! ## The operator `Q = (5/6) Σ_i A_i ⊗ B_i`, its positivity and rank -/

lemma trace_icMap (A : Mat9) : (ic.mapMatrix A).trace = ic (Matrix.trace A) := by
  simp [Matrix.trace, Matrix.diag]

lemma Qsc_eq_sum :
    Qsc = ∑ i : Fin 6, Matrix.vecMulVec (rawProd i) (rawProd i) := by
  apply Matrix.ext
  intro x y
  simp only [Qsc, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.vecMulVec_apply]

lemma icQsc_eq_sum_rankOne :
    ic.mapMatrix Qsc = ∑ i : Fin 6, rankOneMatrix (fun x => ic (rawProd i x)) := by
  rw [Qsc_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Matrix.ext
  intro x y
  simp [Matrix.vecMulVec_apply, rankOneMatrix_apply, star_ic, map_mul]

lemma hsix_nonneg : (0 : ℂ) ≤ (1 / 6 : ℂ) :=
  Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩

lemma icoQ_posSemidef : icoQ.PosSemidef := by
  rw [icoQ, icQsc_eq_sum_rankOne]
  rw [show (1 / 6 : ℂ) • (∑ i : Fin 6, rankOneMatrix (fun x => ic (rawProd i x)))
      = ∑ i : Fin 6, (1 / 6 : ℂ) • rankOneMatrix (fun x => ic (rawProd i x)) from by
        rw [Finset.smul_sum]]
  exact Matrix.posSemidef_sum Finset.univ fun i _ =>
    (rankOneMatrix_pos (fun x => ic (rawProd i x))).smul hsix_nonneg

/-- The identification `Q = (5/6) Σ_i A_i ⊗ B_i` of Eq. `sm:eq:ico`. -/
theorem icoQ_eq_paper :
    icoQ = (5 / 6 : ℂ) • ∑ i : Fin 6,
      Matrix.kronecker (aState i).matrix (bState i).matrix := by
  ext x y
  rcases x with ⟨a, b⟩
  rcases y with ⟨a', b'⟩
  have hI2 : ic I2p ≠ 0 := by
    rw [ic_I2p]; exact_mod_cast two_add_phiR_pos.ne'
  have hI3 : ic I3m ≠ 0 := by
    rw [ic_I3m]; exact_mod_cast three_sub_phiR_pos.ne'
  have hden : ic I2p * ic I3m = 5 := ic_I2p_mul_I3m
  have hterm (i : Fin 6) :
      ic (rawProd i (a, b)) * ic (rawProd i (a', b')) =
        (ic (aRaw i a * aRaw i a') * (ic I2p)⁻¹) *
          (ic (bRaw i b * bRaw i b') * (ic I3m)⁻¹) * (ic I2p * ic I3m) := by
    simp only [rawProd, map_mul]
    field_simp [hI2, hI3]
  simp only [icoQ, Matrix.smul_apply, Matrix.sum_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Qsc,
    aState_matrix_apply, bState_matrix_apply, smul_eq_mul]
  rw [map_sum]
  have hL : ∑ i : Fin 6, ic (rawProd i (a, b) * rawProd i (a', b')) =
      (ic I2p * ic I3m) * ∑ i : Fin 6,
        (ic (aRaw i a * aRaw i a') * (ic I2p)⁻¹) *
          (ic (bRaw i b * bRaw i b') * (ic I3m)⁻¹) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, hterm i]
    ring
  rw [hL, hden]
  ring

lemma trace_icoQ : Matrix.trace icoQ = 5 := by
  rw [icoQ, Matrix.trace_smul, trace_icMap, Qsc_trace]
  simp [ic, icReal, icRealFun]
  norm_num

lemma icoP_isHermitian : icoP.IsHermitian := by
  rw [Matrix.IsHermitian, icoP, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    icoQ_isHermitian.eq]

lemma icoP_mul_self : icoP * icoP = icoP := by
  rw [icoP]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, icoQ_mul_self]
  abel

lemma icoP_posSemidef : icoP.PosSemidef :=
  posSemidef_of_isHermitian_mul_self icoP icoP_isHermitian icoP_mul_self

lemma trace_icoP : Matrix.trace icoP = 4 := by
  rw [icoP, Matrix.trace_sub, Matrix.trace_one, trace_icoQ]
  have hcard : Fintype.card Bipartite = 9 := by simp [Bipartite, Qutrit]
  rw [hcard]
  norm_num

/-- `rank Q = 5`. -/
theorem rank_icoQ : Matrix.rank icoQ = 5 := by
  have h := rank_eq_trace_of_proj icoQ icoQ_isHermitian icoQ_mul_self
  rw [trace_icoQ] at h
  have hre := congrArg Complex.re h
  simp only [Complex.natCast_re] at hre
  exact_mod_cast hre.symm

/-- `rank P = 4`. -/
theorem rank_icoP : Matrix.rank icoP = 4 := by
  have h := rank_eq_trace_of_proj icoP icoP_isHermitian icoP_mul_self
  rw [trace_icoP] at h
  have hre := congrArg Complex.re h
  simp only [Complex.natCast_re] at hre
  exact_mod_cast hre.symm

/-- Both `Q` and `P` are orthogonal projections. -/
theorem icoQ_isProj : icoQ * icoQ = icoQ ∧ icoQᴴ = icoQ :=
  ⟨icoQ_mul_self, icoQ_isHermitian.eq⟩

theorem icoP_isProj : icoP * icoP = icoP ∧ icoPᴴ = icoP :=
  ⟨icoP_mul_self, icoP_isHermitian.eq⟩

/-! ## Partial transpose and PPT -/

lemma partialTransposeB_icoQ :
    partialTransposeB (a := Qutrit) (b := Qutrit) icoQ = icoQ := by
  ext x y
  rcases x with ⟨a, b⟩
  rcases y with ⟨a', b'⟩
  have h := congrFun (congrFun Qsc_pTB (a, b')) (a', b)
  simp only [pTBInt] at h
  simp only [icoQ, partialTransposeB_apply, Matrix.smul_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, smul_eq_mul, h]

lemma partialTransposeB_icoP :
    partialTransposeB (a := Qutrit) (b := Qutrit) icoP = icoP := by
  apply Matrix.ext
  intro x y
  rcases x with ⟨a, b⟩
  rcases y with ⟨a', b'⟩
  simp only [icoP, partialTransposeB_apply, Matrix.sub_apply, Matrix.one_apply]
  have h := congrFun (congrFun partialTransposeB_icoQ (a, b')) (a', b)
  simp only [partialTransposeB_apply] at h
  by_cases ha : a = a' <;> by_cases hb : b = b'
  · subst ha; subst hb; simp
  · have hb' : b' ≠ b := fun hh => hb hh.symm
    rw [← ha] at h ⊢
    simp [hb, hb', h]
  · rw [← hb] at h ⊢
  · have ha' : a' ≠ a := fun hh => ha hh.symm
    have hb' : b' ≠ b := fun hh => hb hh.symm
    simp [ha, hb, hb', h]

/-! ## The state family `σ_p` and PPT -/

/-- The mixture `σ_p = p P/4 + (1-p) Q/5`. -/
def sigmaMatrix (p : ℝ) : CMatrix Bipartite :=
  (((p / 4 : ℝ)) : ℂ) • icoP + ((((1 - p) / 5 : ℝ)) : ℂ) • icoQ

lemma sigmaMatrix_pos (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (sigmaMatrix p).PosSemidef := by
  rw [sigmaMatrix]
  have h1 : (0 : ℂ) ≤ (((p / 4 : ℝ)) : ℂ) := by
    rw [Complex.nonneg_iff]
    exact ⟨by rw [Complex.ofReal_re]; exact div_nonneg hp0 (by norm_num), by simp⟩
  have h2 : (0 : ℂ) ≤ ((((1 - p) / 5 : ℝ)) : ℂ) := by
    rw [Complex.nonneg_iff]
    exact ⟨by rw [Complex.ofReal_re]; exact div_nonneg (by linarith) (by norm_num), by simp⟩
  exact (icoP_posSemidef.smul h1).add (icoQ_posSemidef.smul h2)

lemma sigmaMatrix_trace (p : ℝ) : Matrix.trace (sigmaMatrix p) = 1 := by
  rw [sigmaMatrix, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_icoP, trace_icoQ]
  simp only [smul_eq_mul]
  have hp : (p : ℂ) / 4 * 4 + (1 - p : ℂ) / 5 * 5 = 1 := by
    ring
  -- scalars are real casts; normalize
  have h4 : (((p / 4 : ℝ)) : ℂ) * 4 = (p : ℂ) := by push_cast; ring
  have h5 : ((((1 - p) / 5 : ℝ)) : ℂ) * 5 = ((1 - p : ℝ) : ℂ) := by push_cast; ring
  rw [h4, h5]
  push_cast
  ring

/-- The state `σ_p = p P/4 + (1-p) Q/5` for `p ∈ [0,1]`. -/
def sigmaState (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) : State Bipartite where
  matrix := sigmaMatrix p
  pos := sigmaMatrix_pos p hp.1 hp.2
  trace_eq_one := sigmaMatrix_trace p

/-- `σ_p` is PPT for every `p ∈ [0,1]` (Proposition `sm:prop:ico`). -/
theorem ico_isPPT_sigma (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsPPT (sigmaState p ⟨hp0, hp1⟩) := by
  rw [IsPPT]
  change (partialTransposeB (sigmaMatrix p)).PosSemidef
  have hpt : partialTransposeB (a := Qutrit) (b := Qutrit) (sigmaMatrix p) = sigmaMatrix p := by
    rw [sigmaMatrix]
    apply Matrix.ext
    intro x y
    rcases x with ⟨a, b⟩
    rcases y with ⟨a', b'⟩
    simp only [partialTransposeB_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hp' := congrFun (congrFun partialTransposeB_icoP (a, b')) (a', b)
    simp only [partialTransposeB_apply] at hp'
    have hq' := congrFun (congrFun partialTransposeB_icoQ (a, b')) (a', b)
    simp only [partialTransposeB_apply] at hq'
    rw [← hp', ← hq']
  rw [hpt]
  exact sigmaMatrix_pos p hp0 hp1


lemma phiR_irrational : Irrational phiR := by
  simpa [phiR, Real.goldenRatio] using Real.goldenRatio_irrational

lemma ic_injective : Function.Injective ic := by
  intro x y h
  have hR : icRealFun x = icRealFun y := by
    have h' : (icReal x : ℂ) = (icReal y : ℂ) := h
    exact_mod_cast h'
  have hlin : ((x.a : ℝ) - y.a) + ((x.b : ℝ) - y.b) * phiR = 0 := by
    simp only [icRealFun] at hR
    linarith
  have hb : x.b = y.b := by
    by_contra hb
    have hbR : ((x.b : ℝ) - y.b) ≠ 0 := by
      intro hz
      apply hb
      exact_mod_cast sub_eq_zero.mp hz
    have hphi : phiR = -((x.a : ℝ) - y.a) / ((x.b : ℝ) - y.b) := by
      field_simp [hbR]
      linarith
    have hq : phiR = (( (-((x.a : ℚ) - y.a)) / ((x.b : ℚ) - y.b) : ℚ) : ℝ) := by
      rw [hphi]
      push_cast
      field_simp [hbR]
    exact phiR_irrational ⟨_, hq.symm⟩
  have ha : x.a = y.a := by
    have hlin' : ((x.a : ℝ) - y.a) = 0 := by
      rw [hb] at hlin
      simpa using hlin
    exact_mod_cast sub_eq_zero.mp hlin'
  exact IPhi.ext ha hb

/-! ## Explicit icosahedral rotation data -/

/-- The 60 rotations of the icosahedron, scaled by 2 and represented in `ℤ[φ]`
(entry `⟨a, b⟩` denotes `(a + b φ)/2`). -/
def icoMats : Fin 60 → Mat3 := fun i => match i.val with
  | 0 => !![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩]
  | 1 => !![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩; ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩]
  | 2 => !![⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩]
  | 3 => !![⟨-1, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩; ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 1⟩; ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩]
  | 4 => !![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩; ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  | 5 => !![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩; ⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩]
  | 6 => !![⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩; ⟨-1, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩; ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 1⟩]
  | 7 => !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩; ⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩]
  | 8 => !![⟨1, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩; ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, -1⟩; ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩]
  | 9 => !![⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 1⟩; ⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩; ⟨-1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩]
  | 10 => !![⟨1, -1⟩, ⟨0, 1⟩, ⟨1, 0⟩; ⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩; ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩]
  | 11 => !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩; ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩; ⟨1, -1⟩, ⟨0, 1⟩, ⟨1, 0⟩]
  | 12 => !![⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩; ⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  | 13 => !![⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 1⟩; ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩; ⟨-1, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩]
  | 14 => !![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩; ⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  | 15 => !![⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩; ⟨1, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩; ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, -1⟩]
  | 16 => !![⟨-1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩; ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 1⟩; ⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩]
  | 17 => !![⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩; ⟨1, -1⟩, ⟨0, 1⟩, ⟨1, 0⟩; ⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩]
  | 18 => !![⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩; ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  | 19 => !![⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩; ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩]
  | 20 => !![⟨1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩; ⟨1, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩; ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 1⟩]
  | 21 => !![⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, -1⟩; ⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩; ⟨-1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩]
  | 22 => !![⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩; ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, -1⟩; ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩]
  | 23 => !![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, -1⟩; ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩; ⟨1, -1⟩, ⟨0, 1⟩, ⟨1, 0⟩]
  | 24 => !![⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩; ⟨-1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩; ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩]
  | 25 => !![⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩; ⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩; ⟨1, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩]
  | 26 => !![⟨-1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩; ⟨0, -1⟩, ⟨1, 0⟩, ⟨1, -1⟩; ⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩]
  | 27 => !![⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩; ⟨1, -1⟩, ⟨0, 1⟩, ⟨1, 0⟩; ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, -1⟩]
  | 28 => !![⟨0, -1⟩, ⟨1, 0⟩, ⟨1, -1⟩; ⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩; ⟨-1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩]
  | 29 => !![⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩]
  | 30 => !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, -1⟩; ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩; ⟨1, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩]
  | 31 => !![⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩; ⟨-1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩; ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 1⟩]
  | 32 => !![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩]
  | 33 => !![⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 1⟩; ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩; ⟨1, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩]
  | 34 => !![⟨-1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩; ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, -1⟩; ⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩]
  | 35 => !![⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩; ⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩; ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, -1⟩]
  | 36 => !![⟨1, -1⟩, ⟨0, 1⟩, ⟨1, 0⟩; ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, -1⟩; ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩]
  | 37 => !![⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩; ⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩; ⟨-1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩]
  | 38 => !![⟨1, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩; ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩; ⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩]
  | 39 => !![⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩; ⟨-1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩; ⟨0, -1⟩, ⟨1, 0⟩, ⟨1, -1⟩]
  | 40 => !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, -1⟩; ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩; ⟨-1, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩]
  | 41 => !![⟨1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩; ⟨-1, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩; ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, -1⟩]
  | 42 => !![⟨1, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩; ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, -1⟩; ⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩]
  | 43 => !![⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩; ⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩; ⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩]
  | 44 => !![⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩; ⟨1, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩; ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩]
  | 45 => !![⟨0, -1⟩, ⟨1, 0⟩, ⟨1, -1⟩; ⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩; ⟨1, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩]
  | 46 => !![⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩; ⟨1, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩; ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 1⟩]
  | 47 => !![⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, -1⟩; ⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩; ⟨1, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩]
  | 48 => !![⟨1, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩; ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 1⟩; ⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩]
  | 49 => !![⟨1, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩; ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 1⟩; ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩]
  | 50 => !![⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩; ⟨-1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩; ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, -1⟩]
  | 51 => !![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, -1⟩; ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩; ⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩]
  | 52 => !![⟨-1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩; ⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩; ⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩]
  | 53 => !![⟨-1, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩; ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, -1⟩; ⟨1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩]
  | 54 => !![⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩; ⟨1, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩; ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, -1⟩]
  | 55 => !![⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩; ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩; ⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩]
  | 56 => !![⟨1, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩; ⟨0, -1⟩, ⟨1, 0⟩, ⟨1, -1⟩; ⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩]
  | 57 => !![⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 1⟩; ⟨-1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩; ⟨1, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩]
  | 58 => !![⟨-1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩; ⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩; ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩]
  | 59 => !![⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩; ⟨1, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩; ⟨0, -1⟩, ⟨1, 0⟩, ⟨1, -1⟩]
  | _ => !![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩]

def icoStep1 : Fin 60 → Fin 60 := fun i => match i.val with
  | 0 => (1 : Fin 60)
  | 1 => (4 : Fin 60)
  | 2 => (7 : Fin 60)
  | 3 => (9 : Fin 60)
  | 4 => (0 : Fin 60)
  | 5 => (14 : Fin 60)
  | 6 => (16 : Fin 60)
  | 7 => (18 : Fin 60)
  | 8 => (21 : Fin 60)
  | 9 => (24 : Fin 60)
  | 10 => (23 : Fin 60)
  | 11 => (27 : Fin 60)
  | 12 => (29 : Fin 60)
  | 13 => (31 : Fin 60)
  | 14 => (32 : Fin 60)
  | 15 => (34 : Fin 60)
  | 16 => (37 : Fin 60)
  | 17 => (36 : Fin 60)
  | 18 => (2 : Fin 60)
  | 19 => (12 : Fin 60)
  | 20 => (42 : Fin 60)
  | 21 => (44 : Fin 60)
  | 22 => (11 : Fin 60)
  | 23 => (35 : Fin 60)
  | 24 => (3 : Fin 60)
  | 25 => (15 : Fin 60)
  | 26 => (33 : Fin 60)
  | 27 => (22 : Fin 60)
  | 28 => (20 : Fin 60)
  | 29 => (19 : Fin 60)
  | 30 => (50 : Fin 60)
  | 31 => (52 : Fin 60)
  | 32 => (5 : Fin 60)
  | 33 => (54 : Fin 60)
  | 34 => (25 : Fin 60)
  | 35 => (10 : Fin 60)
  | 36 => (51 : Fin 60)
  | 37 => (6 : Fin 60)
  | 38 => (30 : Fin 60)
  | 39 => (49 : Fin 60)
  | 40 => (46 : Fin 60)
  | 41 => (48 : Fin 60)
  | 42 => (28 : Fin 60)
  | 43 => (58 : Fin 60)
  | 44 => (8 : Fin 60)
  | 45 => (41 : Fin 60)
  | 46 => (56 : Fin 60)
  | 47 => (39 : Fin 60)
  | 48 => (45 : Fin 60)
  | 49 => (47 : Fin 60)
  | 50 => (38 : Fin 60)
  | 51 => (17 : Fin 60)
  | 52 => (13 : Fin 60)
  | 53 => (57 : Fin 60)
  | 54 => (26 : Fin 60)
  | 55 => (43 : Fin 60)
  | 56 => (40 : Fin 60)
  | 57 => (59 : Fin 60)
  | 58 => (55 : Fin 60)
  | 59 => (53 : Fin 60)
  | _ => (1 : Fin 60)
def icoStep2 : Fin 60 → Fin 60 := fun i => match i.val with
  | 0 => (2 : Fin 60)
  | 1 => (5 : Fin 60)
  | 2 => (0 : Fin 60)
  | 3 => (10 : Fin 60)
  | 4 => (12 : Fin 60)
  | 5 => (1 : Fin 60)
  | 6 => (17 : Fin 60)
  | 7 => (19 : Fin 60)
  | 8 => (22 : Fin 60)
  | 9 => (25 : Fin 60)
  | 10 => (3 : Fin 60)
  | 11 => (13 : Fin 60)
  | 12 => (4 : Fin 60)
  | 13 => (11 : Fin 60)
  | 14 => (18 : Fin 60)
  | 15 => (35 : Fin 60)
  | 16 => (38 : Fin 60)
  | 17 => (6 : Fin 60)
  | 18 => (14 : Fin 60)
  | 19 => (7 : Fin 60)
  | 20 => (43 : Fin 60)
  | 21 => (45 : Fin 60)
  | 22 => (8 : Fin 60)
  | 23 => (40 : Fin 60)
  | 24 => (46 : Fin 60)
  | 25 => (9 : Fin 60)
  | 26 => (42 : Fin 60)
  | 27 => (41 : Fin 60)
  | 28 => (47 : Fin 60)
  | 29 => (32 : Fin 60)
  | 30 => (51 : Fin 60)
  | 31 => (44 : Fin 60)
  | 32 => (29 : Fin 60)
  | 33 => (55 : Fin 60)
  | 34 => (56 : Fin 60)
  | 35 => (15 : Fin 60)
  | 36 => (53 : Fin 60)
  | 37 => (57 : Fin 60)
  | 38 => (16 : Fin 60)
  | 39 => (54 : Fin 60)
  | 40 => (23 : Fin 60)
  | 41 => (27 : Fin 60)
  | 42 => (26 : Fin 60)
  | 43 => (20 : Fin 60)
  | 44 => (31 : Fin 60)
  | 45 => (21 : Fin 60)
  | 46 => (24 : Fin 60)
  | 47 => (28 : Fin 60)
  | 48 => (52 : Fin 60)
  | 49 => (58 : Fin 60)
  | 50 => (59 : Fin 60)
  | 51 => (30 : Fin 60)
  | 52 => (48 : Fin 60)
  | 53 => (36 : Fin 60)
  | 54 => (39 : Fin 60)
  | 55 => (33 : Fin 60)
  | 56 => (34 : Fin 60)
  | 57 => (37 : Fin 60)
  | 58 => (49 : Fin 60)
  | 59 => (50 : Fin 60)
  | _ => (2 : Fin 60)
def icoStep3 : Fin 60 → Fin 60 := fun i => match i.val with
  | 0 => (3 : Fin 60)
  | 1 => (6 : Fin 60)
  | 2 => (8 : Fin 60)
  | 3 => (11 : Fin 60)
  | 4 => (13 : Fin 60)
  | 5 => (15 : Fin 60)
  | 6 => (10 : Fin 60)
  | 7 => (20 : Fin 60)
  | 8 => (23 : Fin 60)
  | 9 => (4 : Fin 60)
  | 10 => (26 : Fin 60)
  | 11 => (28 : Fin 60)
  | 12 => (30 : Fin 60)
  | 13 => (17 : Fin 60)
  | 14 => (33 : Fin 60)
  | 15 => (36 : Fin 60)
  | 16 => (0 : Fin 60)
  | 17 => (39 : Fin 60)
  | 18 => (40 : Fin 60)
  | 19 => (41 : Fin 60)
  | 20 => (22 : Fin 60)
  | 21 => (18 : Fin 60)
  | 22 => (38 : Fin 60)
  | 23 => (37 : Fin 60)
  | 24 => (47 : Fin 60)
  | 25 => (48 : Fin 60)
  | 26 => (31 : Fin 60)
  | 27 => (24 : Fin 60)
  | 28 => (16 : Fin 60)
  | 29 => (49 : Fin 60)
  | 30 => (27 : Fin 60)
  | 31 => (1 : Fin 60)
  | 32 => (53 : Fin 60)
  | 33 => (35 : Fin 60)
  | 34 => (32 : Fin 60)
  | 35 => (44 : Fin 60)
  | 36 => (52 : Fin 60)
  | 37 => (42 : Fin 60)
  | 38 => (46 : Fin 60)
  | 39 => (9 : Fin 60)
  | 40 => (43 : Fin 60)
  | 41 => (58 : Fin 60)
  | 42 => (2 : Fin 60)
  | 43 => (59 : Fin 60)
  | 44 => (57 : Fin 60)
  | 45 => (34 : Fin 60)
  | 46 => (7 : Fin 60)
  | 47 => (12 : Fin 60)
  | 48 => (29 : Fin 60)
  | 49 => (51 : Fin 60)
  | 50 => (19 : Fin 60)
  | 51 => (25 : Fin 60)
  | 52 => (54 : Fin 60)
  | 53 => (55 : Fin 60)
  | 54 => (5 : Fin 60)
  | 55 => (45 : Fin 60)
  | 56 => (50 : Fin 60)
  | 57 => (14 : Fin 60)
  | 58 => (56 : Fin 60)
  | 59 => (21 : Fin 60)
  | _ => (3 : Fin 60)
def icoInvIdx : Fin 60 → Fin 60 := fun i => match i.val with
  | 0 => (0 : Fin 60)
  | 1 => (4 : Fin 60)
  | 2 => (2 : Fin 60)
  | 3 => (16 : Fin 60)
  | 4 => (1 : Fin 60)
  | 5 => (18 : Fin 60)
  | 6 => (6 : Fin 60)
  | 7 => (12 : Fin 60)
  | 8 => (38 : Fin 60)
  | 9 => (9 : Fin 60)
  | 10 => (42 : Fin 60)
  | 11 => (28 : Fin 60)
  | 12 => (7 : Fin 60)
  | 13 => (37 : Fin 60)
  | 14 => (19 : Fin 60)
  | 15 => (50 : Fin 60)
  | 16 => (3 : Fin 60)
  | 17 => (20 : Fin 60)
  | 18 => (5 : Fin 60)
  | 19 => (14 : Fin 60)
  | 20 => (17 : Fin 60)
  | 21 => (25 : Fin 60)
  | 22 => (26 : Fin 60)
  | 23 => (47 : Fin 60)
  | 24 => (31 : Fin 60)
  | 25 => (21 : Fin 60)
  | 26 => (22 : Fin 60)
  | 27 => (39 : Fin 60)
  | 28 => (11 : Fin 60)
  | 29 => (29 : Fin 60)
  | 30 => (30 : Fin 60)
  | 31 => (24 : Fin 60)
  | 32 => (32 : Fin 60)
  | 33 => (51 : Fin 60)
  | 34 => (34 : Fin 60)
  | 35 => (54 : Fin 60)
  | 36 => (49 : Fin 60)
  | 37 => (13 : Fin 60)
  | 38 => (8 : Fin 60)
  | 39 => (27 : Fin 60)
  | 40 => (57 : Fin 60)
  | 41 => (59 : Fin 60)
  | 42 => (10 : Fin 60)
  | 43 => (43 : Fin 60)
  | 44 => (44 : Fin 60)
  | 45 => (45 : Fin 60)
  | 46 => (46 : Fin 60)
  | 47 => (23 : Fin 60)
  | 48 => (56 : Fin 60)
  | 49 => (36 : Fin 60)
  | 50 => (15 : Fin 60)
  | 51 => (33 : Fin 60)
  | 52 => (52 : Fin 60)
  | 53 => (53 : Fin 60)
  | 54 => (35 : Fin 60)
  | 55 => (55 : Fin 60)
  | 56 => (48 : Fin 60)
  | 57 => (40 : Fin 60)
  | 58 => (58 : Fin 60)
  | 59 => (41 : Fin 60)
  | _ => (0 : Fin 60)

def icoAxisPerm : Fin 60 → Fin 6 → Fin 6 := fun i => match i.val with
  | 0 => ![(0 : Fin 6), (1 : Fin 6), (2 : Fin 6), (3 : Fin 6), (4 : Fin 6), (5 : Fin 6)]
  | 1 => ![(2 : Fin 6), (3 : Fin 6), (4 : Fin 6), (5 : Fin 6), (0 : Fin 6), (1 : Fin 6)]
  | 2 => ![(1 : Fin 6), (0 : Fin 6), (3 : Fin 6), (2 : Fin 6), (4 : Fin 6), (5 : Fin 6)]
  | 3 => ![(0 : Fin 6), (2 : Fin 6), (4 : Fin 6), (1 : Fin 6), (5 : Fin 6), (3 : Fin 6)]
  | 4 => ![(4 : Fin 6), (5 : Fin 6), (0 : Fin 6), (1 : Fin 6), (2 : Fin 6), (3 : Fin 6)]
  | 5 => ![(3 : Fin 6), (2 : Fin 6), (5 : Fin 6), (4 : Fin 6), (0 : Fin 6), (1 : Fin 6)]
  | 6 => ![(2 : Fin 6), (4 : Fin 6), (0 : Fin 6), (3 : Fin 6), (1 : Fin 6), (5 : Fin 6)]
  | 7 => ![(3 : Fin 6), (2 : Fin 6), (4 : Fin 6), (5 : Fin 6), (1 : Fin 6), (0 : Fin 6)]
  | 8 => ![(1 : Fin 6), (3 : Fin 6), (4 : Fin 6), (0 : Fin 6), (5 : Fin 6), (2 : Fin 6)]
  | 9 => ![(4 : Fin 6), (1 : Fin 6), (5 : Fin 6), (3 : Fin 6), (0 : Fin 6), (2 : Fin 6)]
  | 10 => ![(2 : Fin 6), (0 : Fin 6), (1 : Fin 6), (4 : Fin 6), (5 : Fin 6), (3 : Fin 6)]
  | 11 => ![(0 : Fin 6), (4 : Fin 6), (5 : Fin 6), (2 : Fin 6), (3 : Fin 6), (1 : Fin 6)]
  | 12 => ![(5 : Fin 6), (4 : Fin 6), (1 : Fin 6), (0 : Fin 6), (2 : Fin 6), (3 : Fin 6)]
  | 13 => ![(4 : Fin 6), (0 : Fin 6), (2 : Fin 6), (5 : Fin 6), (3 : Fin 6), (1 : Fin 6)]
  | 14 => ![(5 : Fin 6), (4 : Fin 6), (0 : Fin 6), (1 : Fin 6), (3 : Fin 6), (2 : Fin 6)]
  | 15 => ![(3 : Fin 6), (5 : Fin 6), (0 : Fin 6), (2 : Fin 6), (1 : Fin 6), (4 : Fin 6)]
  | 16 => ![(0 : Fin 6), (3 : Fin 6), (1 : Fin 6), (5 : Fin 6), (2 : Fin 6), (4 : Fin 6)]
  | 17 => ![(4 : Fin 6), (2 : Fin 6), (3 : Fin 6), (0 : Fin 6), (1 : Fin 6), (5 : Fin 6)]
  | 18 => ![(4 : Fin 6), (5 : Fin 6), (1 : Fin 6), (0 : Fin 6), (3 : Fin 6), (2 : Fin 6)]
  | 19 => ![(2 : Fin 6), (3 : Fin 6), (5 : Fin 6), (4 : Fin 6), (1 : Fin 6), (0 : Fin 6)]
  | 20 => ![(3 : Fin 6), (4 : Fin 6), (1 : Fin 6), (2 : Fin 6), (0 : Fin 6), (5 : Fin 6)]
  | 21 => ![(4 : Fin 6), (0 : Fin 6), (5 : Fin 6), (2 : Fin 6), (1 : Fin 6), (3 : Fin 6)]
  | 22 => ![(3 : Fin 6), (1 : Fin 6), (0 : Fin 6), (4 : Fin 6), (5 : Fin 6), (2 : Fin 6)]
  | 23 => ![(1 : Fin 6), (4 : Fin 6), (5 : Fin 6), (3 : Fin 6), (2 : Fin 6), (0 : Fin 6)]
  | 24 => ![(5 : Fin 6), (3 : Fin 6), (0 : Fin 6), (2 : Fin 6), (4 : Fin 6), (1 : Fin 6)]
  | 25 => ![(1 : Fin 6), (4 : Fin 6), (3 : Fin 6), (5 : Fin 6), (0 : Fin 6), (2 : Fin 6)]
  | 26 => ![(2 : Fin 6), (1 : Fin 6), (5 : Fin 6), (0 : Fin 6), (3 : Fin 6), (4 : Fin 6)]
  | 27 => ![(5 : Fin 6), (2 : Fin 6), (3 : Fin 6), (1 : Fin 6), (0 : Fin 6), (4 : Fin 6)]
  | 28 => ![(0 : Fin 6), (5 : Fin 6), (3 : Fin 6), (4 : Fin 6), (1 : Fin 6), (2 : Fin 6)]
  | 29 => ![(1 : Fin 6), (0 : Fin 6), (2 : Fin 6), (3 : Fin 6), (5 : Fin 6), (4 : Fin 6)]
  | 30 => ![(5 : Fin 6), (1 : Fin 6), (2 : Fin 6), (4 : Fin 6), (3 : Fin 6), (0 : Fin 6)]
  | 31 => ![(2 : Fin 6), (5 : Fin 6), (3 : Fin 6), (1 : Fin 6), (4 : Fin 6), (0 : Fin 6)]
  | 32 => ![(0 : Fin 6), (1 : Fin 6), (3 : Fin 6), (2 : Fin 6), (5 : Fin 6), (4 : Fin 6)]
  | 33 => ![(5 : Fin 6), (0 : Fin 6), (3 : Fin 6), (4 : Fin 6), (2 : Fin 6), (1 : Fin 6)]
  | 34 => ![(0 : Fin 6), (2 : Fin 6), (1 : Fin 6), (4 : Fin 6), (3 : Fin 6), (5 : Fin 6)]
  | 35 => ![(5 : Fin 6), (3 : Fin 6), (2 : Fin 6), (0 : Fin 6), (1 : Fin 6), (4 : Fin 6)]
  | 36 => ![(3 : Fin 6), (0 : Fin 6), (1 : Fin 6), (5 : Fin 6), (4 : Fin 6), (2 : Fin 6)]
  | 37 => ![(1 : Fin 6), (5 : Fin 6), (2 : Fin 6), (4 : Fin 6), (0 : Fin 6), (3 : Fin 6)]
  | 38 => ![(3 : Fin 6), (0 : Fin 6), (5 : Fin 6), (1 : Fin 6), (2 : Fin 6), (4 : Fin 6)]
  | 39 => ![(4 : Fin 6), (3 : Fin 6), (1 : Fin 6), (2 : Fin 6), (5 : Fin 6), (0 : Fin 6)]
  | 40 => ![(4 : Fin 6), (1 : Fin 6), (3 : Fin 6), (5 : Fin 6), (2 : Fin 6), (0 : Fin 6)]
  | 41 => ![(2 : Fin 6), (5 : Fin 6), (1 : Fin 6), (3 : Fin 6), (0 : Fin 6), (4 : Fin 6)]
  | 42 => ![(1 : Fin 6), (2 : Fin 6), (0 : Fin 6), (5 : Fin 6), (3 : Fin 6), (4 : Fin 6)]
  | 43 => ![(4 : Fin 6), (3 : Fin 6), (2 : Fin 6), (1 : Fin 6), (0 : Fin 6), (5 : Fin 6)]
  | 44 => ![(5 : Fin 6), (2 : Fin 6), (1 : Fin 6), (3 : Fin 6), (4 : Fin 6), (0 : Fin 6)]
  | 45 => ![(0 : Fin 6), (4 : Fin 6), (2 : Fin 6), (5 : Fin 6), (1 : Fin 6), (3 : Fin 6)]
  | 46 => ![(3 : Fin 6), (5 : Fin 6), (2 : Fin 6), (0 : Fin 6), (4 : Fin 6), (1 : Fin 6)]
  | 47 => ![(5 : Fin 6), (0 : Fin 6), (4 : Fin 6), (3 : Fin 6), (1 : Fin 6), (2 : Fin 6)]
  | 48 => ![(1 : Fin 6), (3 : Fin 6), (0 : Fin 6), (4 : Fin 6), (2 : Fin 6), (5 : Fin 6)]
  | 49 => ![(1 : Fin 6), (2 : Fin 6), (5 : Fin 6), (0 : Fin 6), (4 : Fin 6), (3 : Fin 6)]
  | 50 => ![(2 : Fin 6), (4 : Fin 6), (3 : Fin 6), (0 : Fin 6), (5 : Fin 6), (1 : Fin 6)]
  | 51 => ![(1 : Fin 6), (5 : Fin 6), (4 : Fin 6), (2 : Fin 6), (3 : Fin 6), (0 : Fin 6)]
  | 52 => ![(3 : Fin 6), (1 : Fin 6), (4 : Fin 6), (0 : Fin 6), (2 : Fin 6), (5 : Fin 6)]
  | 53 => ![(0 : Fin 6), (3 : Fin 6), (5 : Fin 6), (1 : Fin 6), (4 : Fin 6), (2 : Fin 6)]
  | 54 => ![(3 : Fin 6), (4 : Fin 6), (2 : Fin 6), (1 : Fin 6), (5 : Fin 6), (0 : Fin 6)]
  | 55 => ![(0 : Fin 6), (5 : Fin 6), (4 : Fin 6), (3 : Fin 6), (2 : Fin 6), (1 : Fin 6)]
  | 56 => ![(2 : Fin 6), (0 : Fin 6), (4 : Fin 6), (1 : Fin 6), (3 : Fin 6), (5 : Fin 6)]
  | 57 => ![(5 : Fin 6), (1 : Fin 6), (4 : Fin 6), (2 : Fin 6), (0 : Fin 6), (3 : Fin 6)]
  | 58 => ![(2 : Fin 6), (1 : Fin 6), (0 : Fin 6), (5 : Fin 6), (4 : Fin 6), (3 : Fin 6)]
  | 59 => ![(4 : Fin 6), (2 : Fin 6), (0 : Fin 6), (3 : Fin 6), (5 : Fin 6), (1 : Fin 6)]
  | _ => ![(0 : Fin 6), (1 : Fin 6), (2 : Fin 6), (3 : Fin 6), (4 : Fin 6), (5 : Fin 6)]
def icoAxisSign : Fin 60 → Fin 6 → Bool := fun i => match i.val with
  | 0 => ![true, true, true, true, true, true]
  | 1 => ![true, true, true, true, true, true]
  | 2 => ![false, false, true, true, false, false]
  | 3 => ![true, false, true, false, false, false]
  | 4 => ![true, true, true, true, true, true]
  | 5 => ![false, false, true, true, false, false]
  | 6 => ![true, false, true, false, false, false]
  | 7 => ![true, true, false, false, false, false]
  | 8 => ![false, false, false, true, true, false]
  | 9 => ![true, false, false, false, true, false]
  | 10 => ![true, false, false, true, true, true]
  | 11 => ![true, false, false, true, true, true]
  | 12 => ![false, false, true, true, false, false]
  | 13 => ![true, false, true, false, false, false]
  | 14 => ![true, true, false, false, false, false]
  | 15 => ![false, false, false, true, true, false]
  | 16 => ![true, false, false, false, true, false]
  | 17 => ![true, false, false, true, true, true]
  | 18 => ![false, false, false, false, true, true]
  | 19 => ![false, false, false, false, true, true]
  | 20 => ![true, true, false, false, true, true]
  | 21 => ![false, true, true, false, false, false]
  | 22 => ![true, true, true, false, false, true]
  | 23 => ![false, true, true, true, true, false]
  | 24 => ![false, false, true, false, true, false]
  | 25 => ![true, false, false, false, false, true]
  | 26 => ![true, true, true, true, false, false]
  | 27 => ![false, true, true, true, true, false]
  | 28 => ![true, true, true, true, false, false]
  | 29 => ![true, true, false, false, false, false]
  | 30 => ![false, false, false, true, true, false]
  | 31 => ![true, false, false, false, true, false]
  | 32 => ![false, false, false, false, true, true]
  | 33 => ![true, true, false, false, true, true]
  | 34 => ![false, true, true, false, false, false]
  | 35 => ![true, true, true, false, false, true]
  | 36 => ![false, true, true, true, true, false]
  | 37 => ![false, false, true, false, true, false]
  | 38 => ![true, false, false, false, false, true]
  | 39 => ![true, true, true, true, false, false]
  | 40 => ![false, true, true, true, false, true]
  | 41 => ![false, true, true, true, false, true]
  | 42 => ![false, false, true, true, true, true]
  | 43 => ![false, false, false, false, false, false]
  | 44 => ![true, false, false, false, false, true]
  | 45 => ![false, true, false, true, true, true]
  | 46 => ![true, true, false, true, false, true]
  | 47 => ![false, false, true, true, true, true]
  | 48 => ![true, true, false, true, false, true]
  | 49 => ![true, true, false, false, true, true]
  | 50 => ![false, true, true, false, false, false]
  | 51 => ![true, true, true, false, false, true]
  | 52 => ![false, false, true, false, true, false]
  | 53 => ![false, true, true, true, false, true]
  | 54 => ![false, false, true, true, true, true]
  | 55 => ![false, false, false, false, false, false]
  | 56 => ![false, true, false, true, true, true]
  | 57 => ![true, true, false, true, false, true]
  | 58 => ![false, false, false, false, false, false]
  | 59 => ![false, true, false, true, true, true]
  | _ => ![true, true, true, true, true, true]

def icoOrder : Fin 60 → ℕ := fun i => match i.val with
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | 3 => 5
  | 4 => 3
  | 5 => 3
  | 6 => 2
  | 7 => 3
  | 8 => 3
  | 9 => 2
  | 10 => 3
  | 11 => 5
  | 12 => 3
  | 13 => 5
  | 14 => 3
  | 15 => 3
  | 16 => 5
  | 17 => 5
  | 18 => 3
  | 19 => 3
  | 20 => 5
  | 21 => 3
  | 22 => 5
  | 23 => 5
  | 24 => 5
  | 25 => 3
  | 26 => 5
  | 27 => 3
  | 28 => 5
  | 29 => 2
  | 30 => 2
  | 31 => 5
  | 32 => 2
  | 33 => 3
  | 34 => 2
  | 35 => 5
  | 36 => 5
  | 37 => 5
  | 38 => 3
  | 39 => 3
  | 40 => 5
  | 41 => 5
  | 42 => 3
  | 43 => 2
  | 44 => 2
  | 45 => 2
  | 46 => 2
  | 47 => 5
  | 48 => 5
  | 49 => 5
  | 50 => 3
  | 51 => 3
  | 52 => 2
  | 53 => 2
  | 54 => 5
  | 55 => 2
  | 56 => 5
  | 57 => 5
  | 58 => 2
  | 59 => 5
  | _ => 1

def icoWord : Fin 60 → List (Fin 3) := fun i => match i.val with
  | 0 => []
  | 1 => [(0 : Fin 3)]
  | 2 => [(1 : Fin 3)]
  | 3 => [(2 : Fin 3)]
  | 4 => [(0 : Fin 3), (0 : Fin 3)]
  | 5 => [(0 : Fin 3), (1 : Fin 3)]
  | 6 => [(0 : Fin 3), (2 : Fin 3)]
  | 7 => [(1 : Fin 3), (0 : Fin 3)]
  | 8 => [(1 : Fin 3), (2 : Fin 3)]
  | 9 => [(2 : Fin 3), (0 : Fin 3)]
  | 10 => [(2 : Fin 3), (1 : Fin 3)]
  | 11 => [(2 : Fin 3), (2 : Fin 3)]
  | 12 => [(0 : Fin 3), (0 : Fin 3), (1 : Fin 3)]
  | 13 => [(0 : Fin 3), (0 : Fin 3), (2 : Fin 3)]
  | 14 => [(0 : Fin 3), (1 : Fin 3), (0 : Fin 3)]
  | 15 => [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)]
  | 16 => [(0 : Fin 3), (2 : Fin 3), (0 : Fin 3)]
  | 17 => [(0 : Fin 3), (2 : Fin 3), (1 : Fin 3)]
  | 18 => [(1 : Fin 3), (0 : Fin 3), (0 : Fin 3)]
  | 19 => [(1 : Fin 3), (0 : Fin 3), (1 : Fin 3)]
  | 20 => [(1 : Fin 3), (0 : Fin 3), (2 : Fin 3)]
  | 21 => [(1 : Fin 3), (2 : Fin 3), (0 : Fin 3)]
  | 22 => [(1 : Fin 3), (2 : Fin 3), (1 : Fin 3)]
  | 23 => [(1 : Fin 3), (2 : Fin 3), (2 : Fin 3)]
  | 24 => [(2 : Fin 3), (0 : Fin 3), (0 : Fin 3)]
  | 25 => [(2 : Fin 3), (0 : Fin 3), (1 : Fin 3)]
  | 26 => [(2 : Fin 3), (1 : Fin 3), (2 : Fin 3)]
  | 27 => [(2 : Fin 3), (2 : Fin 3), (0 : Fin 3)]
  | 28 => [(2 : Fin 3), (2 : Fin 3), (2 : Fin 3)]
  | 29 => [(0 : Fin 3), (0 : Fin 3), (1 : Fin 3), (0 : Fin 3)]
  | 30 => [(0 : Fin 3), (0 : Fin 3), (1 : Fin 3), (2 : Fin 3)]
  | 31 => [(0 : Fin 3), (0 : Fin 3), (2 : Fin 3), (0 : Fin 3)]
  | 32 => [(0 : Fin 3), (1 : Fin 3), (0 : Fin 3), (0 : Fin 3)]
  | 33 => [(0 : Fin 3), (1 : Fin 3), (0 : Fin 3), (2 : Fin 3)]
  | 34 => [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3), (0 : Fin 3)]
  | 35 => [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3), (1 : Fin 3)]
  | 36 => [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3), (2 : Fin 3)]
  | 37 => [(0 : Fin 3), (2 : Fin 3), (0 : Fin 3), (0 : Fin 3)]
  | 38 => [(0 : Fin 3), (2 : Fin 3), (0 : Fin 3), (1 : Fin 3)]
  | 39 => [(0 : Fin 3), (2 : Fin 3), (1 : Fin 3), (2 : Fin 3)]
  | 40 => [(1 : Fin 3), (0 : Fin 3), (0 : Fin 3), (2 : Fin 3)]
  | 41 => [(1 : Fin 3), (0 : Fin 3), (1 : Fin 3), (2 : Fin 3)]
  | 42 => [(1 : Fin 3), (0 : Fin 3), (2 : Fin 3), (0 : Fin 3)]
  | 43 => [(1 : Fin 3), (0 : Fin 3), (2 : Fin 3), (1 : Fin 3)]
  | 44 => [(1 : Fin 3), (2 : Fin 3), (0 : Fin 3), (0 : Fin 3)]
  | 45 => [(1 : Fin 3), (2 : Fin 3), (0 : Fin 3), (1 : Fin 3)]
  | 46 => [(2 : Fin 3), (0 : Fin 3), (0 : Fin 3), (1 : Fin 3)]
  | 47 => [(2 : Fin 3), (0 : Fin 3), (0 : Fin 3), (2 : Fin 3)]
  | 48 => [(2 : Fin 3), (0 : Fin 3), (1 : Fin 3), (2 : Fin 3)]
  | 49 => [(0 : Fin 3), (0 : Fin 3), (1 : Fin 3), (0 : Fin 3), (2 : Fin 3)]
  | 50 => [(0 : Fin 3), (0 : Fin 3), (1 : Fin 3), (2 : Fin 3), (0 : Fin 3)]
  | 51 => [(0 : Fin 3), (0 : Fin 3), (1 : Fin 3), (2 : Fin 3), (1 : Fin 3)]
  | 52 => [(0 : Fin 3), (0 : Fin 3), (2 : Fin 3), (0 : Fin 3), (0 : Fin 3)]
  | 53 => [(0 : Fin 3), (1 : Fin 3), (0 : Fin 3), (0 : Fin 3), (2 : Fin 3)]
  | 54 => [(0 : Fin 3), (1 : Fin 3), (0 : Fin 3), (2 : Fin 3), (0 : Fin 3)]
  | 55 => [(0 : Fin 3), (1 : Fin 3), (0 : Fin 3), (2 : Fin 3), (1 : Fin 3)]
  | 56 => [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3), (0 : Fin 3), (1 : Fin 3)]
  | 57 => [(0 : Fin 3), (2 : Fin 3), (0 : Fin 3), (0 : Fin 3), (1 : Fin 3)]
  | 58 => [(1 : Fin 3), (0 : Fin 3), (1 : Fin 3), (2 : Fin 3), (2 : Fin 3)]
  | 59 => [(1 : Fin 3), (0 : Fin 3), (2 : Fin 3), (1 : Fin 3), (2 : Fin 3)]
  | _ => []

def icoGenIdx : Fin 3 → Fin 60 := fun s => match s.val with
  | 0 => (1 : Fin 60)
  | 1 => (2 : Fin 60)
  | _ => (3 : Fin 60)

def icoStep : Fin 3 → Fin 60 → Fin 60 := fun s => match s.val with
  | 0 => icoStep1
  | 1 => icoStep2
  | _ => icoStep3

def mvI (A : Mat3) (v : Fin 3 → IPhi) : Fin 3 → IPhi :=
  fun i => A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2

def vscaleI (c : IPhi) (v : Fin 3 → IPhi) : Fin 3 → IPhi := fun i => c * v i

def signI (b : Bool) : IPhi := if b then (⟨1, 0⟩ : IPhi) else ⟨-1, 0⟩

def icoSignC (b : Bool) : ℂ := if b then 1 else -1

lemma icoMats_zero : icoMats 0 = (⟨2, 0⟩ : IPhi) • (1 : Mat3) := by decide

lemma icoMats_mul_step : ∀ (s : Fin 3) (i : Fin 60),
    icoMats i * icoMats (icoGenIdx s) = (⟨2, 0⟩ : IPhi) • icoMats (icoStep s i) := by decide

lemma icoMats_transpose : ∀ i : Fin 60, (icoMats i).transpose = icoMats (icoInvIdx i) := by decide

lemma icoMats_orth : ∀ i : Fin 60,
    icoMats i * (icoMats i).transpose = (⟨2, 0⟩ : IPhi) • icoMats 0 := by decide

lemma icoMats_orth' : ∀ i : Fin 60,
    (icoMats i).transpose * icoMats i = (⟨2, 0⟩ : IPhi) • icoMats 0 := by decide

lemma icoMats_axis : ∀ (g : Fin 60) (k : Fin 6),
    mvI (icoMats g) (aRaw k) =
      vscaleI ((⟨2, 0⟩ : IPhi) * signI (icoAxisSign g k)) (aRaw (icoAxisPerm g k)) := by decide

lemma icoInvIdx_invol : ∀ i : Fin 60, icoInvIdx (icoInvIdx i) = i := by decide

lemma icoAxisPerm_bijective : ∀ g : Fin 60,
    Function.Injective (icoAxisPerm g) ∧ Function.Surjective (icoAxisPerm g) := by decide

def icoEvalIdx : List (Fin 3) → Fin 60 → Fin 60
  | [], i => i
  | s :: w, i => icoEvalIdx w (icoStep s i)

lemma icoWord_eval : ∀ i : Fin 60, icoEvalIdx (icoWord i) 0 = i := by decide

def icoMulIdx (i j : Fin 60) : Fin 60 := icoEvalIdx (icoWord j) i

lemma icoMats_distinct : ∀ i j : Fin 60, icoMats i = icoMats j → i = j := by decide


/-! ## The local rotations `U_g`, `V_g = σ(U_g)` and `W_g = U_g ⊗ V_g` -/

/-- Half-scaled entrywise image of a matrix over `ℤ[φ]` in a complex matrix. -/
def icoHalfMat (f : IPhi →+* ℂ) (A : Mat3) : CMatrix Qutrit :=
  (1 / 2 : ℂ) • A.map f

/-- Complex matrix of the rotation `U_g`. -/
def icoUc (g : Fin 60) : CMatrix Qutrit := icoHalfMat ic (icoMats g)

/-- Complex matrix of the Galois-conjugate rotation `V_g`. -/
def icoVc (g : Fin 60) : CMatrix Qutrit := icoHalfMat (ic.comp IPhi.isig) (icoMats g)

/-- The product unitary `W_g = U_g ⊗ V_g` on two qutrits. -/
def icoW (g : Fin 60) : CMatrix Bipartite :=
  Matrix.kronecker (icoUc g) (icoVc g)

lemma icV_two : (ic.comp IPhi.isig) (⟨2, 0⟩ : IPhi) = 2 := by
  change ic (IPhi.isig ⟨2, 0⟩) = 2
  have h : IPhi.isig ⟨2, 0⟩ = ⟨2, 0⟩ := by decide
  rw [h]
  exact ic_two

lemma icoHalfMat_mul (f : IPhi →+* ℂ) (hf2 : f ⟨2, 0⟩ = 2)
    (A B C : Mat3) (h : A * B = (⟨2, 0⟩ : IPhi) • C) :
    icoHalfMat f A * icoHalfMat f B = icoHalfMat f C := by
  unfold icoHalfMat
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul, h]
  have hmap : ((⟨2, 0⟩ : IPhi) • C).map f = (2 : ℂ) • C.map f := by
    ext i j
    simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hf2]
  rw [hmap, smul_smul]
  norm_num

lemma icoHalfMat_conjTranspose (f : IPhi →+* ℂ)
    (hfstar : ∀ x : IPhi, star (f x) = f x) (A : Mat3) :
    (icoHalfMat f A)ᴴ = icoHalfMat f A.transpose := by
  ext r c
  simp only [Matrix.conjTranspose_apply, icoHalfMat, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Matrix.transpose_apply, star_mul', hfstar]
  have hs12 : star (1 / 2 : ℂ) = 1 / 2 := by
    simp
  rw [hs12]

lemma star_comp_isig (x : IPhi) : star ((ic.comp IPhi.isig) x) = (ic.comp IPhi.isig) x :=
  star_ic (IPhi.isig x)

lemma icoHalfMat_scaled_one (f : IPhi →+* ℂ) (hf2 : f ⟨2, 0⟩ = 2) :
    icoHalfMat f ((⟨2, 0⟩ : IPhi) • (1 : Mat3)) = 1 := by
  unfold icoHalfMat
  have hmap : ((⟨2, 0⟩ : IPhi) • (1 : Mat3)).map f = (2 : ℂ) • (1 : CMatrix Qutrit) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j
    · simp [h, hf2]
    · simp [h, map_zero f]
  rw [hmap, smul_smul]
  simp

lemma icoUc_zero : icoUc 0 = 1 := by
  rw [icoUc, icoMats_zero]
  exact icoHalfMat_scaled_one ic ic_two

lemma icoVc_zero : icoVc 0 = 1 := by
  rw [icoVc, icoMats_zero]
  exact icoHalfMat_scaled_one (ic.comp IPhi.isig) icV_two

lemma icoUc_mul_step : ∀ (s : Fin 3) (i : Fin 60),
    icoUc i * icoUc (icoGenIdx s) = icoUc (icoStep s i) := by
  intro s i
  exact icoHalfMat_mul ic ic_two (icoMats i) (icoMats (icoGenIdx s)) (icoMats (icoStep s i))
    (icoMats_mul_step s i)

lemma icoVc_mul_step : ∀ (s : Fin 3) (i : Fin 60),
    icoVc i * icoVc (icoGenIdx s) = icoVc (icoStep s i) := by
  intro s i
  exact icoHalfMat_mul (ic.comp IPhi.isig) icV_two (icoMats i) (icoMats (icoGenIdx s))
    (icoMats (icoStep s i)) (icoMats_mul_step s i)

def icoEvalProd (A : Fin 60 → CMatrix Qutrit) : List (Fin 3) → CMatrix Qutrit
  | [] => 1
  | s :: w => A (icoGenIdx s) * icoEvalProd A w

lemma icoEvalIdx_mul (A : Fin 60 → CMatrix Qutrit)
    (hstep : ∀ (s : Fin 3) (i : Fin 60), A i * A (icoGenIdx s) = A (icoStep s i)) :
    ∀ (w : List (Fin 3)) (i : Fin 60), A i * icoEvalProd A w = A (icoEvalIdx w i)
  | [], i => by simp [icoEvalProd, icoEvalIdx]
  | s :: w, i => by
      rw [icoEvalProd, ← Matrix.mul_assoc, hstep s i,
        icoEvalIdx_mul A hstep w (icoStep s i)]
      rfl

lemma icoMulIdx_eq (A : Fin 60 → CMatrix Qutrit)
    (hstep : ∀ (s : Fin 3) (i : Fin 60), A i * A (icoGenIdx s) = A (icoStep s i))
    (hzero : A 0 = 1) (i j : Fin 60) :
    A i * A j = A (icoMulIdx i j) := by
  have hw : A j = icoEvalProd A (icoWord j) := by
    have h1 := icoEvalIdx_mul A hstep (icoWord j) 0
    rw [hzero, one_mul, icoWord_eval j] at h1
    exact h1.symm
  rw [hw, icoEvalIdx_mul A hstep (icoWord j) i]
  rfl

lemma icoUc_mul (i j : Fin 60) : icoUc i * icoUc j = icoUc (icoMulIdx i j) :=
  icoMulIdx_eq icoUc icoUc_mul_step icoUc_zero i j

lemma icoVc_mul (i j : Fin 60) : icoVc i * icoVc j = icoVc (icoMulIdx i j) :=
  icoMulIdx_eq icoVc icoVc_mul_step icoVc_zero i j

lemma icoUc_conjTranspose (i : Fin 60) :
    (icoUc i)ᴴ = icoUc (icoInvIdx i) := by
  rw [icoUc, icoHalfMat_conjTranspose ic star_ic, icoMats_transpose i]
  rfl

lemma icoVc_conjTranspose (i : Fin 60) :
    (icoVc i)ᴴ = icoVc (icoInvIdx i) := by
  rw [icoVc, icoHalfMat_conjTranspose (ic.comp IPhi.isig) star_comp_isig,
    icoMats_transpose i]
  rfl

lemma icoUc_mul_conjTranspose (i : Fin 60) : icoUc i * (icoUc i)ᴴ = 1 := by
  change icoHalfMat ic (icoMats i) * (icoHalfMat ic (icoMats i))ᴴ = 1
  have h := icoHalfMat_mul ic ic_two (icoMats i) ((icoMats i).transpose) (icoMats 0)
    (icoMats_orth i)
  rw [← icoHalfMat_conjTranspose ic star_ic] at h
  have h0 : icoHalfMat ic (icoMats 0) = 1 := by
    rw [icoMats_zero]; exact icoHalfMat_scaled_one ic ic_two
  rw [h0] at h
  exact h

lemma icoUc_conjTranspose_mul (i : Fin 60) : (icoUc i)ᴴ * icoUc i = 1 := by
  change (icoHalfMat ic (icoMats i))ᴴ * icoHalfMat ic (icoMats i) = 1
  have h := icoHalfMat_mul ic ic_two ((icoMats i).transpose) (icoMats i) (icoMats 0)
    (icoMats_orth' i)
  rw [← icoHalfMat_conjTranspose ic star_ic] at h
  have h0 : icoHalfMat ic (icoMats 0) = 1 := by
    rw [icoMats_zero]; exact icoHalfMat_scaled_one ic ic_two
  rw [h0] at h
  exact h

lemma icoVc_mul_conjTranspose (i : Fin 60) : icoVc i * (icoVc i)ᴴ = 1 := by
  change icoHalfMat (ic.comp IPhi.isig) (icoMats i) *
    (icoHalfMat (ic.comp IPhi.isig) (icoMats i))ᴴ = 1
  have h := icoHalfMat_mul (ic.comp IPhi.isig) icV_two (icoMats i) ((icoMats i).transpose)
    (icoMats 0) (icoMats_orth i)
  rw [← icoHalfMat_conjTranspose (ic.comp IPhi.isig) star_comp_isig] at h
  have h0 : icoHalfMat (ic.comp IPhi.isig) (icoMats 0) = 1 := by
    rw [icoMats_zero]; exact icoHalfMat_scaled_one (ic.comp IPhi.isig) icV_two
  rw [h0] at h
  exact h

lemma icoVc_conjTranspose_mul (i : Fin 60) : (icoVc i)ᴴ * icoVc i = 1 := by
  change (icoHalfMat (ic.comp IPhi.isig) (icoMats i))ᴴ *
    icoHalfMat (ic.comp IPhi.isig) (icoMats i) = 1
  have h := icoHalfMat_mul (ic.comp IPhi.isig) icV_two ((icoMats i).transpose) (icoMats i)
    (icoMats 0) (icoMats_orth' i)
  rw [← icoHalfMat_conjTranspose (ic.comp IPhi.isig) star_comp_isig] at h
  have h0 : icoHalfMat (ic.comp IPhi.isig) (icoMats 0) = 1 := by
    rw [icoMats_zero]; exact icoHalfMat_scaled_one (ic.comp IPhi.isig) icV_two
  rw [h0] at h
  exact h

lemma icoUc_mul_invIdx (i : Fin 60) : icoUc i * icoUc (icoInvIdx i) = 1 := by
  rw [← icoUc_conjTranspose i]
  exact icoUc_mul_conjTranspose i

lemma icoVc_mul_invIdx (i : Fin 60) : icoVc i * icoVc (icoInvIdx i) = 1 := by
  rw [← icoVc_conjTranspose i]
  exact icoVc_mul_conjTranspose i

/-! ## Permutation action on the axes and conjugation of the projectors -/

lemma isig_signI (b : Bool) : IPhi.isig (signI b) = signI b := by
  cases b <;> simp [signI, IPhi.isigFun]

lemma ic_signI (b : Bool) : ic (signI b) = icoSignC b := by
  cases b <;> norm_num [signI, icoSignC, ic, icReal, icRealFun]

lemma ic_isig_signI (b : Bool) : (ic.comp IPhi.isig) (signI b) = icoSignC b := by
  change ic (IPhi.isig (signI b)) = icoSignC b
  rw [isig_signI]
  exact ic_signI b

lemma icoSignC_star_mul (b : Bool) : icoSignC b * star (icoSignC b) = 1 := by
  cases b <;> norm_num [icoSignC, Complex.star_def]

lemma map_mvI (f : IPhi →+* ℂ) (A : Mat3) (v : Fin 3 → IPhi) (r : Qutrit) :
    ∑ c : Qutrit, f (A r c) * f (v c) = f (mvI A v r) := by
  rw [mvI, Fin.sum_univ_three]
  simp only [map_add, map_mul]

lemma mvI_map_isig (A : Mat3) (v : Fin 3 → IPhi) :
    mvI (A.map IPhi.isig) (fun c => IPhi.isig (v c)) =
      fun r => IPhi.isig (mvI A v r) := by
  funext r
  simp only [mvI, Matrix.map_apply]
  rw [map_add, map_add, map_mul, map_mul, map_mul]

lemma icoUc_mulVec_aAmp (g : Fin 60) (k : Fin 6) :
    icoUc g *ᵥ aAmp k = icoSignC (icoAxisSign g k) • aAmp (icoAxisPerm g k) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hL : ∑ c : Qutrit, icoUc g r c * aAmp k c =
      ((1 / 2 : ℂ) * ((normA : ℂ))⁻¹) *
        ∑ c : Qutrit, ic (icoMats g r c) * ic (aRaw k c) := by
    simp only [icoUc, icoHalfMat, aAmp, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [hL, map_mvI ic (icoMats g) (aRaw k) r, icoMats_axis g k]
  change ((1 / 2 : ℂ) * ((normA : ℂ))⁻¹) *
      ic ((⟨2, 0⟩ : IPhi) * signI (icoAxisSign g k) * aRaw (icoAxisPerm g k) r)
    = icoSignC (icoAxisSign g k) * (ic (aRaw (icoAxisPerm g k) r) * ((normA : ℂ))⁻¹)
  rw [map_mul, map_mul, ic_two, ic_signI]
  ring

lemma ic_bRaw (k : Fin 6) (c : Qutrit) :
    ic (bRaw k c) = (ic.comp IPhi.isig) (aRaw k c) := rfl

lemma icoVc_mulVec_bAmp (g : Fin 60) (k : Fin 6) :
    icoVc g *ᵥ bAmp k = icoSignC (icoAxisSign g k) • bAmp (icoAxisPerm g k) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hL : ∑ c : Qutrit, icoVc g r c * bAmp k c =
      ((1 / 2 : ℂ) * ((normB : ℂ))⁻¹) *
        ∑ c : Qutrit, (ic.comp IPhi.isig) (icoMats g r c) * ic (bRaw k c) := by
    simp only [icoVc, icoHalfMat, bAmp, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [hL]
  simp only [ic_bRaw]
  rw [map_mvI (ic.comp IPhi.isig) (icoMats g) (aRaw k) r, icoMats_axis g k]
  change ((1 / 2 : ℂ) * ((normB : ℂ))⁻¹) *
      (ic.comp IPhi.isig) ((⟨2, 0⟩ : IPhi) * signI (icoAxisSign g k) * aRaw (icoAxisPerm g k) r)
    = icoSignC (icoAxisSign g k) * (ic (bRaw (icoAxisPerm g k) r) * ((normB : ℂ))⁻¹)
  have hcomp : (ic.comp IPhi.isig) ((⟨2, 0⟩ : IPhi) * signI (icoAxisSign g k) *
      aRaw (icoAxisPerm g k) r) = 2 * icoSignC (icoAxisSign g k) * ic (bRaw (icoAxisPerm g k) r) := by
    rw [map_mul, map_mul, icV_two, ic_isig_signI]
    rfl
  rw [hcomp]
  ring

lemma rankOne_smul_of_unit (c : ℂ) (hc : c * star c = 1) (v : Qutrit → ℂ) :
    rankOneMatrix (c • v) = rankOneMatrix v := by
  ext i j
  simp only [rankOneMatrix_apply, Pi.smul_apply, smul_eq_mul]
  rw [star_mul]
  calc (c * v i) * (star (v j) * star c)
      = (c * star c) * (v i * star (v j)) := by ring
    _ = v i * star (v j) := by rw [hc, one_mul]

lemma icoUc_conj_aState (g : Fin 60) (k : Fin 6) :
    icoUc g * (aState k).matrix * (icoUc g)ᴴ = (aState (icoAxisPerm g k)).matrix := by
  have h1 : (aState k).matrix = rankOneMatrix (aAmp k) := by simp [aState, aPure]
  have h2 : (aState (icoAxisPerm g k)).matrix = rankOneMatrix (aAmp (icoAxisPerm g k)) := by
    simp [aState, aPure]
  rw [h1, h2]
  rw [← rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose
    (M := icoUc g) (v := aAmp k)]
  rw [icoUc_mulVec_aAmp, rankOne_smul_of_unit _ (icoSignC_star_mul _)]

lemma icoVc_conj_bState (g : Fin 60) (k : Fin 6) :
    icoVc g * (bState k).matrix * (icoVc g)ᴴ = (bState (icoAxisPerm g k)).matrix := by
  have h1 : (bState k).matrix = rankOneMatrix (bAmp k) := by simp [bState, bPure]
  have h2 : (bState (icoAxisPerm g k)).matrix = rankOneMatrix (bAmp (icoAxisPerm g k)) := by
    simp [bState, bPure]
  rw [h1, h2]
  rw [← rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose
    (M := icoVc g) (v := bAmp k)]
  rw [icoVc_mulVec_bAmp, rankOne_smul_of_unit _ (icoSignC_star_mul _)]

lemma kronecker_mul_kronecker (A B C D : CMatrix Qutrit) :
    Matrix.kronecker A C * Matrix.kronecker B D = Matrix.kronecker (A * B) (C * D) := by
  simp only [Matrix.kronecker]
  rw [← Matrix.mul_kronecker_mul]

lemma kronecker_conj (A B : CMatrix Qutrit) :
    (Matrix.kronecker A B)ᴴ = Matrix.kronecker Aᴴ Bᴴ := by
  simp only [Matrix.kronecker]
  exact Matrix.conjTranspose_kronecker A B

lemma icoW_mul (i j : Fin 60) : icoW i * icoW j = icoW (icoMulIdx i j) := by
  unfold icoW
  rw [kronecker_mul_kronecker, icoUc_mul, icoVc_mul]

lemma icoW_conjTranspose (i : Fin 60) : (icoW i)ᴴ = icoW (icoInvIdx i) := by
  unfold icoW
  rw [kronecker_conj, icoUc_conjTranspose, icoVc_conjTranspose]

lemma kronecker_one_one : Matrix.kronecker (1 : CMatrix Qutrit) (1 : CMatrix Qutrit) = 1 := by
  ext x y
  rcases x with ⟨a, b⟩
  rcases y with ⟨a', b'⟩
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]

lemma icoW_mul_conjTranspose (i : Fin 60) : icoW i * (icoW i)ᴴ = 1 := by
  unfold icoW
  rw [kronecker_conj, kronecker_mul_kronecker,
    icoUc_mul_conjTranspose, icoVc_mul_conjTranspose, kronecker_one_one]

lemma icoW_conjTranspose_mul (i : Fin 60) : (icoW i)ᴴ * icoW i = 1 := by
  unfold icoW
  rw [kronecker_conj, kronecker_mul_kronecker,
    icoUc_conjTranspose_mul, icoVc_conjTranspose_mul, kronecker_one_one]

lemma icoW_mul_invIdx (i : Fin 60) : icoW i * icoW (icoInvIdx i) = 1 := by
  rw [← icoW_conjTranspose i]
  exact icoW_mul_conjTranspose i

lemma icoUc_injective : Function.Injective icoUc := by
  intro i j h
  apply icoMats_distinct i j
  apply Matrix.ext
  intro r c
  have hrc := congrFun (congrFun h r) c
  simp only [icoUc, icoHalfMat, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hrc
  have h2 : ic (icoMats i r c) = ic (icoMats j r c) := by
    exact mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) hrc
  exact ic_injective h2

lemma icoMulIdx_left_bijective (g : Fin 60) :
    Function.Bijective (fun h => icoMulIdx g h) := by
  apply Function.Injective.bijective_of_finite
  intro h1 h2 hmul
  change icoMulIdx g h1 = icoMulIdx g h2 at hmul
  have hc : icoUc g * icoUc h1 = icoUc g * icoUc h2 := by
    rw [icoUc_mul, icoUc_mul, hmul]
  have h' : icoUc h1 = icoUc h2 := by
    calc icoUc h1 = (1 : CMatrix Qutrit) * icoUc h1 := by rw [one_mul]
      _ = ((icoUc g)ᴴ * icoUc g) * icoUc h1 := by rw [icoUc_conjTranspose_mul]
      _ = (icoUc g)ᴴ * (icoUc g * icoUc h1) := by rw [Matrix.mul_assoc]
      _ = (icoUc g)ᴴ * (icoUc g * icoUc h2) := by rw [hc]
      _ = ((icoUc g)ᴴ * icoUc g) * icoUc h2 := by rw [Matrix.mul_assoc]
      _ = (1 : CMatrix Qutrit) * icoUc h2 := by rw [icoUc_conjTranspose_mul]
      _ = icoUc h2 := by rw [one_mul]
  exact icoUc_injective h'

def icoAxisEquiv (g : Fin 60) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (icoAxisPerm g) (icoAxisPerm_bijective g)

lemma kron_mul_conj (U A V B : CMatrix Qutrit) :
    Matrix.kronecker U V * Matrix.kronecker A B * (Matrix.kronecker U V)ᴴ =
      Matrix.kronecker (U * A * (U)ᴴ) (V * B * (V)ᴴ) := by
  rw [kronecker_conj, kronecker_mul_kronecker, kronecker_mul_kronecker]

lemma icoW_fixes_Q (g : Fin 60) : icoW g * icoQ * (icoW g)ᴴ = icoQ := by
  have hmain : ∑ k : Fin 6, icoW g * Matrix.kronecker (aState k).matrix (bState k).matrix *
        (icoW g)ᴴ =
      ∑ j : Fin 6, Matrix.kronecker (aState j).matrix (bState j).matrix := by
    calc ∑ k : Fin 6, icoW g * Matrix.kronecker (aState k).matrix (bState k).matrix *
            (icoW g)ᴴ
        = ∑ k : Fin 6, Matrix.kronecker (aState (icoAxisPerm g k)).matrix
            (bState (icoAxisPerm g k)).matrix := by
            apply Finset.sum_congr rfl
            intro k _
            rw [icoW, kron_mul_conj, icoUc_conj_aState, icoVc_conj_bState]
      _ = ∑ k : Fin 6, Matrix.kronecker (aState (icoAxisEquiv g k)).matrix
            (bState (icoAxisEquiv g k)).matrix := rfl
      _ = ∑ j : Fin 6, Matrix.kronecker (aState j).matrix (bState j).matrix :=
            Equiv.sum_comp (icoAxisEquiv g) (fun j : Fin 6 =>
              Matrix.kronecker (aState j).matrix (bState j).matrix)
  calc icoW g * icoQ * (icoW g)ᴴ
      = (5 / 6 : ℂ) • (∑ k : Fin 6, icoW g * Matrix.kronecker (aState k).matrix
            (bState k).matrix * (icoW g)ᴴ) := by
          rw [icoQ_eq_paper]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    _ = (5 / 6 : ℂ) • (∑ j : Fin 6, Matrix.kronecker (aState j).matrix
            (bState j).matrix) := by rw [hmain]
    _ = icoQ := by rw [icoQ_eq_paper]

lemma icoW_fixes_P (g : Fin 60) : icoW g * icoP * (icoW g)ᴴ = icoP := by
  rw [icoP]
  calc icoW g * (1 - icoQ) * (icoW g)ᴴ
      = icoW g * 1 * (icoW g)ᴴ - icoW g * icoQ * (icoW g)ᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
    _ = 1 - icoQ := by
          rw [Matrix.mul_one, icoW_mul_conjTranspose, icoW_fixes_Q]


/-! ## Trace of conjugation maps and the twirl linear map -/

/-- Conjugation of matrices by `W` as a complex-linear map. -/
def conjMap {n : Type} [Fintype n] [DecidableEq n] (W : CMatrix n) :
    MatrixMap n n where
  toFun X := W * X * Matrix.conjTranspose W
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

lemma stdBasis_repr_apply {n : Type} [Fintype n] [DecidableEq n]
    (M : CMatrix n) (x : n × n) :
    (Matrix.stdBasis ℂ n n).repr M x = M x.1 x.2 := by
  classical
  refine Module.Basis.repr_apply_eq (b := Matrix.stdBasis ℂ n n)
    (f := fun M x => M x.1 x.2) ?_ ?_ ?_ M x
  · intro A B; rfl
  · intro c A; rfl
  · intro ij
    rcases ij with ⟨i, j⟩
    ext y
    simp [Matrix.stdBasis_eq_single, Matrix.single, Finsupp.single_apply, Prod.ext_iff]

lemma mul_single_mul_apply {n : Type} [Fintype n] [DecidableEq n]
    (W : CMatrix n) (a b i j : n) :
    (W * Matrix.single a b (1 : ℂ) * Matrix.conjTranspose W) i j = W i a * star (W j b) := by
  rw [Matrix.mul_apply]
  have hinner : ∀ l, (W * Matrix.single a b (1 : ℂ)) i l = if l = b then W i a else 0 := by
    intro l
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hl : l = b
      · subst hl; simp [Matrix.single]
      · have hbl : ¬ (b = l) := fun h => hl h.symm
        simp [Matrix.single, hl, hbl]
    · intro k _ hk
      have hak : ¬ (a = k) := fun h => hk h.symm
      simp [Matrix.single, hak]
    · intro h; simp at h
  simp only [hinner, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single b]
  · simp
  · intro l _ hl
    simp [hl]
  · intro h; simp at h

/-- Trace of the conjugation map `X ↦ W X Wᴴ` on matrices. -/
lemma trace_conjMap {n : Type} [Fintype n] [DecidableEq n] (W : CMatrix n) :
    LinearMap.trace ℂ (CMatrix n) (conjMap W) =
      W.trace * (Matrix.conjTranspose W).trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ n n)]
  rw [Matrix.trace]
  show (∑ x : n × n, (LinearMap.toMatrix (Matrix.stdBasis ℂ n n)
      (Matrix.stdBasis ℂ n n) (conjMap W)) x x) = _
  have hdiag : ∀ x : n × n,
      (LinearMap.toMatrix (Matrix.stdBasis ℂ n n) (Matrix.stdBasis ℂ n n) (conjMap W)) x x =
        W x.1 x.1 * Matrix.conjTranspose W x.2 x.2 := by
    intro x
    rw [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single, stdBasis_repr_apply]
    change (W * Matrix.single x.1 x.2 (1 : ℂ) * Matrix.conjTranspose W) x.1 x.2 =
      W x.1 x.1 * Matrix.conjTranspose W x.2 x.2
    rw [mul_single_mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_congr rfl (fun x _ => hdiag x)]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag]
  rw [Finset.sum_mul_sum]

/-- The twirling linear map `𝒢(X) = 60⁻¹ Σ_g W_g X W_gᴴ` on two qutrits. -/
def icoTwirlLin : MatrixMap Bipartite Bipartite where
  toFun X := (1 / 60 : ℂ) • ∑ g : Fin 60, icoW g * X * (icoW g)ᴴ
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, smul_smul,
      RingHom.id_apply]
    rw [mul_comm]

lemma icoTwirlLin_apply (X : CMatrix Bipartite) :
    icoTwirlLin X = (1 / 60 : ℂ) • ∑ g : Fin 60, icoW g * X * (icoW g)ᴴ := rfl

lemma icoTwirlLin_eq_sum_conj :
    icoTwirlLin = (1 / 60 : ℂ) • ∑ g : Fin 60, conjMap (icoW g) := by
  apply LinearMap.ext
  intro X
  simp [icoTwirlLin, conjMap, Finset.smul_sum]

lemma trace_map_ringHom_IPhi (f : IPhi →+* ℂ) (A : Mat3) :
    (A.map f).trace = f A.trace := by
  simp [Matrix.trace, Matrix.diag]

lemma trace_icoUc (g : Fin 60) :
    (icoUc g).trace = (1 / 2 : ℂ) * ic (Matrix.trace (icoMats g)) := by
  rw [icoUc, icoHalfMat, Matrix.trace_smul, trace_map_ringHom_IPhi]
  simp [smul_eq_mul]

lemma trace_icoVc (g : Fin 60) :
    (icoVc g).trace = (1 / 2 : ℂ) * ic (IPhi.isig (Matrix.trace (icoMats g))) := by
  rw [icoVc, icoHalfMat, Matrix.trace_smul, trace_map_ringHom_IPhi]
  simp [smul_eq_mul]

lemma star_icoHalfMat (f : IPhi →+* ℂ) (hfstar : ∀ x : IPhi, star (f x) = f x)
    (A : Mat3) (i j : Qutrit) :
    star (icoHalfMat f A i j) = icoHalfMat f A i j := by
  simp only [icoHalfMat, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [star_mul', hfstar]
  have hs : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [hs]

lemma star_icoUc (g : Fin 60) (i j : Qutrit) : star (icoUc g i j) = icoUc g i j :=
  star_icoHalfMat ic star_ic (icoMats g) i j

lemma star_icoVc (g : Fin 60) (i j : Qutrit) : star (icoVc g i j) = icoVc g i j :=
  star_icoHalfMat (ic.comp IPhi.isig) star_comp_isig (icoMats g) i j

lemma star_icoW (g : Fin 60) (x y : Bipartite) : star (icoW g x y) = icoW g x y := by
  simp only [icoW, Matrix.kronecker, Matrix.kroneckerMap_apply]
  rw [star_mul', star_icoUc, star_icoVc]

lemma trace_conjTranspose_eq_trace_of_real {n : Type} [Fintype n] [DecidableEq n]
    (W : CMatrix n) (hW : ∀ i j, star (W i j) = W i j) :
    (Matrix.conjTranspose W).trace = W.trace := by
  simp [Matrix.trace, Matrix.diag, hW]

lemma trace_kronecker_CMat (A B : CMatrix Qutrit) :
    (Matrix.kronecker A B).trace = A.trace * B.trace := by
  simp only [Matrix.kronecker]
  exact Matrix.trace_kronecker A B

/-- Scaled trace product `(2 Tr U_g)(2 Tr V_g)` in `ℤ[φ]`; four times the trace of `W_g`. -/
def icoTrProd (g : Fin 60) : IPhi :=
  Matrix.trace (icoMats g) * IPhi.isig (Matrix.trace (icoMats g))

lemma trace_icoW (g : Fin 60) :
    (icoW g).trace = (1 / 4 : ℂ) * ic (icoTrProd g) := by
  rw [icoW, trace_kronecker_CMat, trace_icoUc, trace_icoVc]
  unfold icoTrProd
  rw [map_mul]
  ring

lemma sum_trW_sq_iPhi :
    (∑ g : Fin 60, icoTrProd g * icoTrProd g) = (⟨1920, 0⟩ : IPhi) := by decide

lemma trace_icoTwirlLin :
    LinearMap.trace ℂ (CMatrix Bipartite) icoTwirlLin = 2 := by
  rw [icoTwirlLin_eq_sum_conj]
  simp only [map_smul, map_sum, smul_eq_mul]
  have hterm : ∀ g : Fin 60, LinearMap.trace ℂ (CMatrix Bipartite) (conjMap (icoW g)) =
      (1 / 16 : ℂ) * ic (icoTrProd g * icoTrProd g) := by
    intro g
    rw [trace_conjMap, trace_conjTranspose_eq_trace_of_real (icoW g) (star_icoW g), trace_icoW g]
    have hm : ic (icoTrProd g * icoTrProd g) = ic (icoTrProd g) * ic (icoTrProd g) :=
      map_mul ic _ _
    rw [hm]
    ring
  simp only [hterm]
  rw [← Finset.mul_sum, ← map_sum, sum_trW_sq_iPhi]
  have h1920 : ic (⟨1920, 0⟩ : IPhi) = 1920 := by
    norm_num [ic, icReal, icRealFun]
  rw [h1920]
  norm_num

/-! ## The group average is the twirl -/

/-- The unnormalized group average sum `Σ_g W_g X W_gᴴ`. -/
def icoTwirlSum (X : CMatrix Bipartite) : CMatrix Bipartite :=
  ∑ g : Fin 60, icoW g * X * (icoW g)ᴴ

lemma icoTwirl_apply_sum (X : CMatrix Bipartite) :
    icoTwirlLin X = (1 / 60 : ℂ) • icoTwirlSum X := rfl

lemma icoW_conj_conj (g h : Fin 60) (X : CMatrix Bipartite) :
    icoW g * (icoW h * X * (icoW h)ᴴ) * (icoW g)ᴴ =
      icoW (icoMulIdx g h) * X * (icoW (icoMulIdx g h))ᴴ := by
  rw [← icoW_mul g h, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma icoTwirlSum_comp (X : CMatrix Bipartite) :
    ∑ g : Fin 60, icoW g * icoTwirlSum X * (icoW g)ᴴ = (60 : ℂ) • icoTwirlSum X := by
  unfold icoTwirlSum
  simp_rw [Matrix.mul_sum, Matrix.sum_mul]
  have hinner : ∀ g : Fin 60,
      ∑ h : Fin 60, icoW g * (icoW h * X * (icoW h)ᴴ) * (icoW g)ᴴ =
        ∑ k : Fin 60, icoW k * X * (icoW k)ᴴ := by
    intro g
    let e : Fin 60 ≃ Fin 60 :=
      Equiv.ofBijective (fun h => icoMulIdx g h) (icoMulIdx_left_bijective g)
    calc ∑ h : Fin 60, icoW g * (icoW h * X * (icoW h)ᴴ) * (icoW g)ᴴ
        = ∑ h : Fin 60, icoW (icoMulIdx g h) * X * (icoW (icoMulIdx g h))ᴴ := by
            apply Finset.sum_congr rfl
            intro h _
            exact icoW_conj_conj g h X
      _ = ∑ k : Fin 60, icoW k * X * (icoW k)ᴴ :=
            Equiv.sum_comp e (fun k : Fin 60 => icoW k * X * (icoW k)ᴴ)
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  change (60 : ℕ) • icoTwirlSum X = (60 : ℂ) • icoTwirlSum X
  exact (Nat.cast_smul_eq_nsmul (R := ℂ) 60 (icoTwirlSum X)).symm

lemma icoTwirlLin_idem : icoTwirlLin * icoTwirlLin = icoTwirlLin := by
  apply LinearMap.ext
  intro X
  change icoTwirlLin (icoTwirlLin X) = icoTwirlLin X
  rw [icoTwirlLin_apply, icoTwirlLin_apply]
  change (1 / 60 : ℂ) • (∑ g : Fin 60, icoW g *
      ((1 / 60 : ℂ) • icoTwirlSum X) * (icoW g)ᴴ) = (1 / 60 : ℂ) • icoTwirlSum X
  have hpush : (∑ g : Fin 60, icoW g * ((1 / 60 : ℂ) • icoTwirlSum X) * (icoW g)ᴴ) =
      (1 / 60 : ℂ) • ∑ g : Fin 60, icoW g * icoTwirlSum X * (icoW g)ᴴ := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hpush, icoTwirlSum_comp, smul_smul, smul_smul]
  congr 1
  norm_num

lemma icoW_conjTranspose_fixes_P (g : Fin 60) :
    (icoW g)ᴴ * icoP * icoW g = icoP := by
  calc (icoW g)ᴴ * icoP * icoW g
      = (icoW g)ᴴ * (icoW g * icoP * (icoW g)ᴴ) * icoW g := by rw [icoW_fixes_P g]
    _ = ((icoW g)ᴴ * icoW g) * icoP * ((icoW g)ᴴ * icoW g) := by
          simp only [Matrix.mul_assoc]
    _ = icoP := by
          rw [icoW_conjTranspose_mul]
          simp

lemma icoW_conjTranspose_fixes_Q (g : Fin 60) :
    (icoW g)ᴴ * icoQ * icoW g = icoQ := by
  calc (icoW g)ᴴ * icoQ * icoW g
      = (icoW g)ᴴ * (icoW g * icoQ * (icoW g)ᴴ) * icoW g := by rw [icoW_fixes_Q g]
    _ = ((icoW g)ᴴ * icoW g) * icoQ * ((icoW g)ᴴ * icoW g) := by
          simp only [Matrix.mul_assoc]
    _ = icoQ := by
          rw [icoW_conjTranspose_mul]
          simp

lemma trace_icoP_icoTwirlLin (X : CMatrix Bipartite) :
    (icoP * icoTwirlLin X).trace = (icoP * X).trace := by
  have hcyc : ∀ g : Fin 60,
      (icoP * (icoW g * X * (icoW g)ᴴ)).trace = (icoP * X).trace := by
    intro g
    calc (icoP * (icoW g * X * (icoW g)ᴴ)).trace
        = ((icoP * icoW g) * (X * (icoW g)ᴴ)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((X * (icoW g)ᴴ) * (icoP * icoW g)).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (X * ((icoW g)ᴴ * icoP * icoW g)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (X * icoP).trace := by rw [icoW_conjTranspose_fixes_P g]
      _ = (icoP * X).trace := by rw [Matrix.trace_mul_comm]
  rw [icoTwirlLin_apply, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum,
    Matrix.trace_sum]
  simp only [hcyc, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul (R := ℂ)]
  simp

lemma trace_icoQ_icoTwirlLin (X : CMatrix Bipartite) :
    (icoQ * icoTwirlLin X).trace = (icoQ * X).trace := by
  have hcyc : ∀ g : Fin 60,
      (icoQ * (icoW g * X * (icoW g)ᴴ)).trace = (icoQ * X).trace := by
    intro g
    calc (icoQ * (icoW g * X * (icoW g)ᴴ)).trace
        = ((icoQ * icoW g) * (X * (icoW g)ᴴ)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((X * (icoW g)ᴴ) * (icoQ * icoW g)).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (X * ((icoW g)ᴴ * icoQ * icoW g)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (X * icoQ).trace := by rw [icoW_conjTranspose_fixes_Q g]
      _ = (icoQ * X).trace := by rw [Matrix.trace_mul_comm]
  rw [icoTwirlLin_apply, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum,
    Matrix.trace_sum]
  simp only [hcyc, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul (R := ℂ)]
  simp

lemma trace_icoP_sq : (icoP * icoP).trace = 4 := by
  rw [icoP_mul_self, trace_icoP]

lemma trace_icoQ_sq : (icoQ * icoQ).trace = 5 := by
  rw [icoQ_mul_self, trace_icoQ]

lemma trace_icoP_mul_icoQ : (icoP * icoQ).trace = 0 := by
  rw [icoP, Matrix.sub_mul, Matrix.one_mul, icoQ_mul_self, sub_self, Matrix.trace_zero]

lemma trace_icoQ_mul_icoP : (icoQ * icoP).trace = 0 := by
  rw [Matrix.trace_mul_comm, trace_icoP_mul_icoQ]

lemma icoTwirlLin_icoP : icoTwirlLin icoP = icoP := by
  rw [icoTwirl_apply_sum]
  unfold icoTwirlSum
  simp only [icoW_fixes_P, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul (R := ℂ)]
  rw [smul_smul]
  norm_num

lemma icoTwirlLin_icoQ : icoTwirlLin icoQ = icoQ := by
  rw [icoTwirl_apply_sum]
  unfold icoTwirlSum
  simp only [icoW_fixes_Q, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul (R := ℂ)]
  rw [smul_smul]
  norm_num

lemma icoP_Q_linearIndependent :
    LinearIndependent ℂ (![icoP, icoQ] : Fin 2 → CMatrix Bipartite) := by
  rw [linearIndependent_fin2]
  constructor
  · intro hQ0
    change icoQ = 0 at hQ0
    have h := rank_icoQ
    rw [hQ0, Matrix.rank_zero] at h
    norm_num at h
  · intro a ha
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
    by_cases ha0 : a = 0
    · rw [ha0, zero_smul] at ha
      have h := rank_icoP
      rw [← ha, Matrix.rank_zero] at h
      norm_num at h
    · have hQr : (a • icoQ).rank = icoQ.rank :=
        Matrix.rank_smul_of_mem_nonZeroDivisors icoQ (mem_nonZeroDivisors_of_ne_zero ha0)
      rw [ha, rank_icoP, rank_icoQ] at hQr
      norm_num at hQr

lemma range_icoP_Q :
    Set.range (![icoP, icoQ] : Fin 2 → CMatrix Bipartite) = {icoP, icoQ} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

lemma icoTwirlLin_range_eq_span :
    LinearMap.range icoTwirlLin =
      Submodule.span ℂ ({icoP, icoQ} : Set (CMatrix Bipartite)) := by
  have hidem : IsIdempotentElem icoTwirlLin := by
    show icoTwirlLin * icoTwirlLin = icoTwirlLin
    exact icoTwirlLin_idem
  have hproj : LinearMap.IsProj (LinearMap.range icoTwirlLin) icoTwirlLin :=
    (LinearMap.isProj_range_iff_isIdempotentElem (f := icoTwirlLin)).mpr hidem
  have htr := hproj.trace
  have hfr : Module.finrank ℂ (LinearMap.range icoTwirlLin) = 2 := by
    have hcast : (Module.finrank ℂ (LinearMap.range icoTwirlLin) : ℂ) =
        LinearMap.trace ℂ (CMatrix Bipartite) icoTwirlLin := htr.symm
    rw [trace_icoTwirlLin] at hcast
    exact_mod_cast hcast
  have hspan_fr : Module.finrank ℂ
      (Submodule.span ℂ ({icoP, icoQ} : Set (CMatrix Bipartite))) = 2 := by
    rw [← range_icoP_Q]
    rw [finrank_span_eq_card icoP_Q_linearIndependent]
    simp
  have hSle : Submodule.span ℂ ({icoP, icoQ} : Set (CMatrix Bipartite)) ≤
      LinearMap.range icoTwirlLin := by
    apply Submodule.span_le.mpr
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨icoP, icoTwirlLin_icoP⟩
    · exact ⟨icoQ, icoTwirlLin_icoQ⟩
  exact (Submodule.eq_of_le_of_finrank_eq hSle (by rw [hspan_fr, hfr])).symm

/-- The group average over the 60 icosahedral rotations is exactly the twirl
`𝒯(X) = Tr(PX) P/4 + Tr(QX) Q/5` of Eq. `eq:twirl`. -/
theorem icoTwirlLin_eq_twirl (X : CMatrix Bipartite) :
    icoTwirlLin X =
      ((icoP * X).trace / 4) • icoP + ((icoQ * X).trace / 5) • icoQ := by
  have hmem : icoTwirlLin X ∈ Submodule.span ℂ ({icoP, icoQ} : Set (CMatrix Bipartite)) := by
    rw [← icoTwirlLin_range_eq_span]
    exact LinearMap.mem_range_self icoTwirlLin X
  rcases (Submodule.mem_span_pair.mp hmem) with ⟨a, b, hab⟩
  have hP : a * 4 = (icoP * X).trace := by
    have h := trace_icoP_icoTwirlLin X
    rw [← hab, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, trace_icoP_sq, trace_icoP_mul_icoQ] at h
    simpa [smul_eq_mul] using h
  have hQ : b * 5 = (icoQ * X).trace := by
    have h := trace_icoQ_icoTwirlLin X
    rw [← hab, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, trace_icoQ_mul_icoP, trace_icoQ_sq] at h
    simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using h
  have ha : a = (icoP * X).trace / 4 := by rw [← hP]; ring
  have hb : b = (icoQ * X).trace / 5 := by rw [← hQ]; ring
  rw [← hab, ha, hb]


/-! ## LOCC implementation of the twirl via shared randomness -/

/-- Scaling a channel map by a real probability `c ∈ [0,1]` yields a trace
non-increasing completely positive map. -/
private lemma scaledChannel_traceNonincreasingCP {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (N : Channel α β) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    MatrixMap.TraceNonincreasingCP ((((c : ℝ)) : ℂ) • N.map) where
  completelyPositive := by
    rw [MatrixMap.IsCompletelyPositive]
    have hchoi : MatrixMap.choi ((((c : ℝ)) : ℂ) • N.map) =
        (((c : ℝ)) : ℂ) • MatrixMap.choi N.map := by
      ext i j
      simp only [MatrixMap.choi, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hchoi]
    apply N.completelyPositive.smul
    rw [Complex.nonneg_iff]
    exact ⟨by simp [hc0], by simp⟩
  traceNonincreasing := by
    intro X hX
    have hXre : 0 ≤ X.trace.re := by
      simpa using (Complex.le_def.mp hX.trace_nonneg).1
    have hN : ((N.map X).trace).re = X.trace.re := by rw [N.tracePreserving X]
    change (((((c : ℝ)) : ℂ) • N.map) X).trace.re ≤ X.trace.re
    rw [LinearMap.smul_apply, Matrix.trace_smul]
    have hre : (((((c : ℝ)) : ℂ) • (N.map X).trace).re) = c * ((N.map X).trace).re := by
      rw [smul_eq_mul]
      simp [Complex.mul_re]
    rw [hre, hN]
    calc c * X.trace.re ≤ 1 * X.trace.re := mul_le_mul_of_nonneg_right hc1 hXre
      _ = X.trace.re := one_mul _

/-- The unitary channel `X ↦ U X Uᴴ`. -/
def icoUnitaryChannel (U : CMatrix Qutrit)
    (hU : Matrix.conjTranspose U * U = 1) : Channel Qutrit Qutrit where
  map := MatrixMap.ofKraus (fun _ : Unit => U)
  completelyPositive := MatrixMap.ofKraus_isCompletelyPositive _
  tracePreserving := by
    apply MatrixMap.ofKraus_tracePreserving_of_krausAdjoint_one
    ext i j
    simp only [MatrixMap.krausAdjoint, Fintype.univ_punit, Finset.sum_singleton,
      Matrix.mul_one]
    exact congrFun (congrFun hU i) j
  mapsPositive := MatrixMap.ofKraus_mapsPositive _

lemma icoUnitaryChannel_map_apply (U : CMatrix Qutrit)
    (hU : Matrix.conjTranspose U * U = 1) (X : CMatrix Qutrit) :
    (icoUnitaryChannel U hU).map X = U * X * Matrix.conjTranspose U := by
  simp [icoUnitaryChannel, MatrixMap.ofKraus]

lemma icoUnitaryChannel_map_eq_conjMap (U : CMatrix Qutrit)
    (hU : Matrix.conjTranspose U * U = 1) :
    (icoUnitaryChannel U hU).map = conjMap U := by
  apply LinearMap.ext
  intro X
  rw [icoUnitaryChannel_map_apply]
  rfl

lemma conjMap_one : conjMap (1 : CMatrix Qutrit) = LinearMap.id := by
  apply LinearMap.ext
  intro X
  simp [conjMap]

lemma idChannel_eq_conjMap_one :
    (Channel.idChannel Qutrit).map = conjMap (1 : CMatrix Qutrit) := by
  apply LinearMap.ext
  intro X
  simp [Channel.idChannel, MatrixMap.ofKraus, conjMap]

lemma kron_smul_left_Q (c : ℂ) (Φ Ψ : MatrixMap Qutrit Qutrit) :
    MatrixMap.kron (c • Φ) Ψ = c • MatrixMap.kron Φ Ψ := by
  apply LinearMap.ext
  intro X
  apply Matrix.ext
  intro x y
  simp only [MatrixMap.kron, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
  change (∑ j : Qutrit, ∑ j' : Qutrit, ∑ i : Qutrit, ∑ i' : Qutrit,
      X (i, j) (i', j') * (c * Φ (Matrix.single i i' 1) x.1 y.1) *
        Ψ (Matrix.single j j' 1) x.2 y.2) =
    c * (∑ j : Qutrit, ∑ j' : Qutrit, ∑ i : Qutrit, ∑ i' : Qutrit,
      X (i, j) (i', j') * Φ (Matrix.single i i' 1) x.1 y.1 *
        Ψ (Matrix.single j j' 1) x.2 y.2)
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro j' _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro i' _
  ring

lemma kron_conjMap_eq (U V : CMatrix Qutrit) :
    MatrixMap.kron (conjMap U) (conjMap V) = conjMap (Matrix.kronecker U V) := by
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single (MatrixMap.kron (conjMap U) (conjMap V)) X,
    MatrixMap.map_eq_sum_single (conjMap (Matrix.kronecker U V)) X]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro i' _
  congr 1
  rcases i with ⟨a, b⟩
  rcases i' with ⟨a', b'⟩
  rw [single_prod_eq_kronecker_single, MatrixMap.kron_apply_kronecker]
  change Matrix.kronecker (U * Matrix.single a a' (1 : ℂ) * Matrix.conjTranspose U)
      (V * Matrix.single b b' (1 : ℂ) * Matrix.conjTranspose V) =
    Matrix.kronecker U V * Matrix.kronecker (Matrix.single a a' (1 : ℂ))
      (Matrix.single b b' (1 : ℂ)) * (Matrix.kronecker U V)ᴴ
  rw [kronecker_conj, kronecker_mul_kronecker, kronecker_mul_kronecker]

/-- The scalar `1/√60` used for the Kraus operators of the sampling channel. -/
def icoSqrt60Inv : ℝ := (Real.sqrt 60)⁻¹

lemma icoSqrt60Inv_sq : icoSqrt60Inv ^ 2 = 1 / 60 := by
  unfold icoSqrt60Inv
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

def icoKappa : ℂ := ((icoSqrt60Inv : ℝ) : ℂ)

lemma icoKappa_mul_star : icoKappa * star icoKappa = (1 / 60 : ℂ) := by
  have hst : star icoKappa = icoKappa := by simp [icoKappa]
  rw [hst]
  have h2 : icoSqrt60Inv * icoSqrt60Inv = 1 / 60 := by
    rw [← pow_two, icoSqrt60Inv_sq]
  calc icoKappa * icoKappa = ((icoSqrt60Inv * icoSqrt60Inv : ℝ) : ℂ) := by
        simp [icoKappa, Complex.ofReal_mul]
    _ = (1 / 60 : ℂ) := by rw [h2]; norm_num

/-- The Kraus operators `κ U_g`, `κ = 1/√60`. -/
def icoKraus (g : Fin 60) : CMatrix Qutrit := icoKappa • icoUc g

lemma icoKrausAdjoint_one :
    MatrixMap.krausAdjoint (fun g : Fin 60 => icoKraus g) (1 : CMatrix Qutrit) = 1 := by
  have hterm : ∀ g : Fin 60, (icoKraus g)ᴴ * 1 * icoKraus g =
      (1 / 60 : ℂ) • ((icoUc g)ᴴ * icoUc g) := by
    intro g
    simp only [icoKraus, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]
    rw [icoKappa_mul_star]
  calc MatrixMap.krausAdjoint (fun g : Fin 60 => icoKraus g) 1
      = ∑ g : Fin 60, (icoKraus g)ᴴ * (1 : CMatrix Qutrit) * icoKraus g := rfl
    _ = ∑ g : Fin 60, (1 / 60 : ℂ) • ((icoUc g)ᴴ * icoUc g) := by
          apply Finset.sum_congr rfl; intro g _; exact hterm g
    _ = (1 / 60 : ℂ) • ∑ g : Fin 60, (icoUc g)ᴴ * icoUc g := by
          rw [Finset.smul_sum]
    _ = (1 / 60 : ℂ) • ((60 : ℂ) • (1 : CMatrix Qutrit)) := by
          have hsum : ∑ g : Fin 60, (icoUc g)ᴴ * icoUc g =
              (60 : ℂ) • (1 : CMatrix Qutrit) := by
            simp only [icoUc_conjTranspose_mul, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin]
            change (60 : ℕ) • (1 : CMatrix Qutrit) = (60 : ℂ) • (1 : CMatrix Qutrit)
            exact (Nat.cast_smul_eq_nsmul (R := ℂ) 60 (1 : CMatrix Qutrit)).symm
          rw [hsum]
    _ = 1 := by rw [smul_smul]; norm_num

def icoSampleTotalChannel : Channel Qutrit Qutrit where
  map := MatrixMap.ofKraus (fun g : Fin 60 => icoKraus g)
  completelyPositive := MatrixMap.ofKraus_isCompletelyPositive _
  tracePreserving := MatrixMap.ofKraus_tracePreserving_of_krausAdjoint_one _ icoKrausAdjoint_one
  mapsPositive := MatrixMap.ofKraus_mapsPositive _

/-- Branch `g` of Alice's sampling instrument: draw `g` with probability `1/60` and
apply the rotation `U_g`. -/
def icoSampleBranch (g : Fin 60) : MatrixMap Qutrit Qutrit :=
  (((1 / 60 : ℝ)) : ℂ) • (icoUnitaryChannel (icoUc g) (icoUc_conjTranspose_mul g)).map

lemma icoSampleBranch_apply (g : Fin 60) (X : CMatrix Qutrit) :
    icoSampleBranch g X = (((1 / 60 : ℝ)) : ℂ) • (icoUc g * X * (icoUc g)ᴴ) := by
  simp [icoSampleBranch, icoUnitaryChannel_map_apply]

lemma icoSampleBranch_traceNonincreasingCP (g : Fin 60) :
    MatrixMap.TraceNonincreasingCP (icoSampleBranch g) :=
  scaledChannel_traceNonincreasingCP _ (by norm_num) (by norm_num)

/-- Alice's sampling instrument with outcome `g : Fin 60` broadcast to Bob. -/
def icoSampleInstrument : FiniteInstrument Qutrit Qutrit (Fin 60) where
  branch := icoSampleBranch
  branchTraceNonincreasingCP := icoSampleBranch_traceNonincreasingCP
  total := icoSampleTotalChannel
  sum_branch_eq_total := by
    apply LinearMap.ext
    intro X
    apply Matrix.ext
    intro i j
    simp only [LinearMap.sum_apply, Matrix.sum_apply, icoSampleBranch_apply,
      icoSampleTotalChannel, MatrixMap.ofKraus]
    change (∑ g : Fin 60, ((((1 / 60 : ℝ)) : ℂ) • (icoUc g * X * (icoUc g)ᴴ)) i j) =
      ((∑ g : Fin 60, icoKraus g * X * (icoKraus g)ᴴ) i j)
    rw [Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro g _
    calc ((((1 / 60 : ℝ)) : ℂ) • (icoUc g * X * (icoUc g)ᴴ)) i j
        = (((1 / 60 : ℝ)) : ℂ) * (icoUc g * X * (icoUc g)ᴴ) i j := by
            rw [Matrix.smul_apply, smul_eq_mul]
      _ = (icoKappa * star icoKappa) * (icoUc g * X * (icoUc g)ᴴ) i j := by
            rw [icoKappa_mul_star]; norm_num
      _ = ((icoKappa • icoUc g) * X * (icoKappa • icoUc g)ᴴ) i j := by
            simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.smul_apply, smul_eq_mul]
            ring

lemma icoBranch_kron_apply (g : Fin 60) (X : CMatrix Bipartite) :
    MatrixMap.kron (icoSampleBranch g) (conjMap (icoVc g)) X =
      (((1 / 60 : ℝ)) : ℂ) • (icoW g * X * (icoW g)ᴴ) := by
  unfold icoSampleBranch
  rw [icoUnitaryChannel_map_eq_conjMap (icoUc g)]
  rw [kron_smul_left_Q, LinearMap.smul_apply, kron_conjMap_eq]
  rfl

/-- The two-party adaptive LOCC protocol realizing the twirl: Alice samples `g`
uniformly, applies `U_g`, broadcasts `g`, and Bob applies `V_g`. -/
def icoTwirlProtocol : MultiRoundLOCC Qutrit Qutrit Qutrit Qutrit :=
  .alice icoSampleInstrument (fun _ => 0)
    (fun g => .terminal (Channel.idChannel Qutrit)
      (icoUnitaryChannel (icoVc g) (icoVc_conjTranspose_mul g)))

lemma icoTwirlProtocol_realization_apply (X : CMatrix Bipartite) :
    icoTwirlProtocol.realization.map X = icoTwirlLin X := by
  unfold icoTwirlProtocol
  simp only [MultiRoundLOCC.realization, instrumentChannel, Channel.prod,
    FiniteInstrument.prodIdRight, LinearMap.comp_apply, LinearMap.sum_apply]
  have hterm : ∀ g : Fin 60,
      MatrixMap.kron (Channel.idChannel Qutrit).map
        (icoUnitaryChannel (icoVc g) (icoVc_conjTranspose_mul g)).map
        (MatrixMap.kron (icoSampleInstrument.branch g) (Channel.idChannel Qutrit).map X) =
      (((1 / 60 : ℝ)) : ℂ) • (icoW g * X * (icoW g)ᴴ) := by
    intro g
    rw [idChannel_eq_conjMap_one, icoUnitaryChannel_map_eq_conjMap,
      MatrixMap.kron_comp_apply_general, conjMap_one, LinearMap.id_comp, LinearMap.comp_id]
    exact icoBranch_kron_apply g X
  simp only [hterm]
  rw [← Finset.smul_sum]
  have hcast : (((1 / 60 : ℝ)) : ℂ) = (1 / 60 : ℂ) := by norm_num
  rw [hcast, icoTwirl_apply_sum]
  unfold icoTwirlSum
  rfl

lemma icoTwirlProtocol_maxBellCost : icoTwirlProtocol.maxBellCost = 0 := by
  simp [icoTwirlProtocol, MultiRoundLOCC.maxBellCost]

/-- The twirl is implemented by a genuine adaptive multi-round LOCC tree with
shared randomness, with deterministic physical Bell-pair cost `0` (no
postselection and no one-way substitution). -/
theorem icoTwirl_implemented_by_LOCC :
    ∃ P : MultiRoundLOCC Qutrit Qutrit Qutrit Qutrit,
      P.WithinBellBudget 0 ∧
        ∀ X : CMatrix Bipartite, P.realization.map X = icoTwirlLin X := by
  refine ⟨icoTwirlProtocol, ?_, icoTwirlProtocol_realization_apply⟩
  rw [MultiRoundLOCC.WithinBellBudget, icoTwirlProtocol_maxBellCost]


/-! ## Centered Gram matrices and single-qutrit bounds -/

/-- `5 A_i = (3 - φ) raw_i ⊗ raw_i` in `ℤ[φ]`. -/
def A5 (i : Fin 6) : Mat3 := fun r c => I3m * (aRaw i r * aRaw i c)

/-- `5 B_i = (2 + φ) braw_i ⊗ braw_i` in `ℤ[φ]`. -/
def B5 (i : Fin 6) : Mat3 := fun r c => I2p * (bRaw i r * bRaw i c)

/-- The scaled centered matrix `15 (A_i - I/3)` in `ℤ[φ]`. -/
def X15 (i : Fin 6) : Mat3 := (⟨3, 0⟩ : IPhi) • A5 i - (⟨5, 0⟩ : IPhi) • (1 : Mat3)

/-- The scaled centered matrix `15 (B_i - I/3)` in `ℤ[φ]`. -/
def Y15 (i : Fin 6) : Mat3 := (⟨3, 0⟩ : IPhi) • B5 i - (⟨5, 0⟩ : IPhi) • (1 : Mat3)

lemma X15_symm : ∀ i : Fin 6, (X15 i).transpose = X15 i := by decide
lemma X15_sum_zero : (∑ i : Fin 6, X15 i) = 0 := by decide
lemma X15_trace_zero : ∀ i : Fin 6, Matrix.trace (X15 i) = 0 := by decide
lemma X15_gram : ∀ i j : Fin 6,
    Matrix.trace (X15 i * X15 j) =
      (if i = j then (⟨150, 0⟩ : IPhi) else ⟨-30, 0⟩) := by decide

lemma Y15_symm : ∀ i : Fin 6, (Y15 i).transpose = Y15 i := by decide
lemma Y15_sum_zero : (∑ i : Fin 6, Y15 i) = 0 := by decide
lemma Y15_trace_zero : ∀ i : Fin 6, Matrix.trace (Y15 i) = 0 := by decide
lemma Y15_gram : ∀ i j : Fin 6,
    Matrix.trace (Y15 i * Y15 j) =
      (if i = j then (⟨150, 0⟩ : IPhi) else ⟨-30, 0⟩) := by decide

lemma ic_intPair (z : Int) : ic (⟨z, 0⟩ : IPhi) = (z : ℂ) := by
  simp [ic, icReal, icRealFun]

lemma ic_I3m_div_five : ic I3m / 5 = (ic I2p)⁻¹ := by
  have hI2 : ic I2p ≠ 0 := by
    rw [ic_I2p]; exact_mod_cast two_add_phiR_pos.ne'
  field_simp [hI2]
  rw [mul_comm (ic I3m) (ic I2p), ic_I2p_mul_I3m]

lemma ic_I2p_div_five : ic I2p / 5 = (ic I3m)⁻¹ := by
  have hI3 : ic I3m ≠ 0 := by
    rw [ic_I3m]; exact_mod_cast three_sub_phiR_pos.ne'
  field_simp [hI3]
  rw [ic_I2p_mul_I3m]

/-- The centered single-qutrit matrices `A_i - I/3`. -/
def Xc (i : Fin 6) : CMatrix Qutrit :=
  (aState i).matrix - (1 / 3 : ℂ) • (1 : CMatrix Qutrit)

/-- The centered conjugate single-qutrit matrices `B_i - I/3`. -/
def Yc (i : Fin 6) : CMatrix Qutrit :=
  (bState i).matrix - (1 / 3 : ℂ) • (1 : CMatrix Qutrit)

lemma Xc_eq_ic (i : Fin 6) :
    Xc i = (1 / 15 : ℂ) • ic.mapMatrix (X15 i) := by
  have hdiv := ic_I3m_div_five
  apply Matrix.ext
  intro r c
  simp only [Xc, X15, A5, Matrix.sub_apply, Matrix.smul_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
  rw [aState_matrix_apply]
  by_cases hrc : r = c
  · subst hrc
    simp only [ite_true, mul_one]
    have hRHS : (1 / 15 : ℂ) * ic (⟨3, 0⟩ * (I3m * (aRaw i r * aRaw i r)) - ⟨5, 0⟩) =
        ic (aRaw i r * aRaw i r) * (ic I2p)⁻¹ - 1 / 3 := by
      rw [map_sub, map_mul, map_mul]
      simp only [ic_intPair]
      rw [← hdiv]
      ring
    exact hRHS.symm
  · simp only [hrc, ite_false, mul_zero, sub_zero]
    have hRHS : (1 / 15 : ℂ) * ic (⟨3, 0⟩ * (I3m * (aRaw i r * aRaw i c))) =
        ic (aRaw i r * aRaw i c) * (ic I2p)⁻¹ := by
      rw [map_mul, map_mul]
      simp only [ic_intPair]
      rw [← hdiv]
      ring
    exact hRHS.symm

lemma Yc_eq_ic (i : Fin 6) :
    Yc i = (1 / 15 : ℂ) • ic.mapMatrix (Y15 i) := by
  have hdiv := ic_I2p_div_five
  apply Matrix.ext
  intro r c
  simp only [Yc, Y15, B5, Matrix.sub_apply, Matrix.smul_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
  rw [bState_matrix_apply]
  by_cases hrc : r = c
  · subst hrc
    simp only [ite_true, mul_one]
    have hRHS : (1 / 15 : ℂ) * ic (⟨3, 0⟩ * (I2p * (bRaw i r * bRaw i r)) - ⟨5, 0⟩) =
        ic (bRaw i r * bRaw i r) * (ic I3m)⁻¹ - 1 / 3 := by
      rw [map_sub, map_mul, map_mul]
      simp only [ic_intPair]
      rw [← hdiv]
      ring
    exact hRHS.symm
  · simp only [hrc, ite_false, mul_zero, sub_zero]
    have hRHS : (1 / 15 : ℂ) * ic (⟨3, 0⟩ * (I2p * (bRaw i r * bRaw i c))) =
        ic (bRaw i r * bRaw i c) * (ic I3m)⁻¹ := by
      rw [map_mul, map_mul]
      simp only [ic_intPair]
      rw [← hdiv]
      ring
    exact hRHS.symm

lemma Xc_isHermitian (i : Fin 6) : (Xc i).IsHermitian := by
  rw [Xc, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one]
  have hA : (aState i).matrixᴴ = (aState i).matrix := by
    change (rankOneMatrix (aAmp i))ᴴ = rankOneMatrix (aAmp i)
    exact rankOneMatrix_conjTranspose (aAmp i)
  rw [hA]
  have hs : star (1 / 3 : ℂ) = (1 / 3 : ℂ) := by norm_num [Complex.star_def]
  rw [hs]

lemma Yc_isHermitian (i : Fin 6) : (Yc i).IsHermitian := by
  rw [Yc, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one]
  have hB : (bState i).matrixᴴ = (bState i).matrix := by
    change (rankOneMatrix (bAmp i))ᴴ = rankOneMatrix (bAmp i)
    exact rankOneMatrix_conjTranspose (bAmp i)
  rw [hB]
  have hs : star (1 / 3 : ℂ) = (1 / 3 : ℂ) := by norm_num [Complex.star_def]
  rw [hs]

lemma trace_Xc (i : Fin 6) : (Xc i).trace = 0 := by
  rw [Xc_eq_ic i, Matrix.trace_smul, RingHom.mapMatrix_apply, trace_map_ringHom_IPhi, X15_trace_zero i, map_zero,
    smul_zero]

lemma trace_Yc (i : Fin 6) : (Yc i).trace = 0 := by
  rw [Yc_eq_ic i, Matrix.trace_smul, RingHom.mapMatrix_apply, trace_map_ringHom_IPhi, Y15_trace_zero i, map_zero,
    smul_zero]

lemma sum_Xc : (∑ i : Fin 6, Xc i) = 0 := by
  calc ∑ i : Fin 6, Xc i
      = ∑ i : Fin 6, (1 / 15 : ℂ) • ic.mapMatrix (X15 i) := by
          apply Finset.sum_congr rfl; intro i _; exact Xc_eq_ic i
    _ = (1 / 15 : ℂ) • ∑ i : Fin 6, ic.mapMatrix (X15 i) := by rw [← Finset.smul_sum]
    _ = (1 / 15 : ℂ) • ic.mapMatrix (∑ i : Fin 6, X15 i) := by rw [map_sum]
    _ = 0 := by rw [X15_sum_zero, map_zero, smul_zero]

lemma sum_Yc : (∑ i : Fin 6, Yc i) = 0 := by
  calc ∑ i : Fin 6, Yc i
      = ∑ i : Fin 6, (1 / 15 : ℂ) • ic.mapMatrix (Y15 i) := by
          apply Finset.sum_congr rfl; intro i _; exact Yc_eq_ic i
    _ = (1 / 15 : ℂ) • ∑ i : Fin 6, ic.mapMatrix (Y15 i) := by rw [← Finset.smul_sum]
    _ = (1 / 15 : ℂ) • ic.mapMatrix (∑ i : Fin 6, Y15 i) := by rw [map_sum]
    _ = 0 := by rw [Y15_sum_zero, map_zero, smul_zero]

lemma Xc_gram (i j : Fin 6) :
    (Xc i * Xc j).trace = if i = j then (2 / 3 : ℂ) else (-2 / 15 : ℂ) := by
  rw [Xc_eq_ic i, Xc_eq_ic j, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← map_mul (ic.mapMatrix), Matrix.trace_smul, RingHom.mapMatrix_apply, trace_map_ringHom_IPhi, X15_gram i j]
  by_cases hij : i = j
  · simp [hij, ic_intPair]
    norm_num
  · simp [hij, ic_intPair]
    norm_num

lemma Yc_gram (i j : Fin 6) :
    (Yc i * Yc j).trace = if i = j then (2 / 3 : ℂ) else (-2 / 15 : ℂ) := by
  rw [Yc_eq_ic i, Yc_eq_ic j, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← map_mul (ic.mapMatrix), Matrix.trace_smul, RingHom.mapMatrix_apply, trace_map_ringHom_IPhi, Y15_gram i j]
  by_cases hij : i = j
  · simp [hij, ic_intPair]
    norm_num
  · simp [hij, ic_intPair]
    norm_num


/-! ## Real trace pairing and the single-qutrit inequality -/

lemma star_trace_eq_trace_conjTranspose {n : Type} [Fintype n] [DecidableEq n]
    (M : CMatrix n) :
    star M.trace = (Matrix.conjTranspose M).trace := by
  simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply]

lemma complex_im_eq_zero_of_star_eq {z : ℂ} (h : star z = z) : z.im = 0 := by
  have h' := congrArg Complex.im h
  simp at h'
  linarith

lemma trace_mul_im_eq_zero {n : Type} [Fintype n] [DecidableEq n] (A B : CMatrix n)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : ((A * B).trace).im = 0 := by
  have hstar : star ((A * B).trace) = (A * B).trace := by
    rw [star_trace_eq_trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  exact complex_im_eq_zero_of_star_eq hstar

lemma complex_eq_ofReal_re_of_im_zero {z : ℂ} (h : z.im = 0) :
    z = ((z.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [h]

/-- The centered single-qutrit matrix `ξ - I/3` of a state ξ. -/
def deltaMatrix (ξ : State Qutrit) : CMatrix Qutrit :=
  ξ.matrix - (1 / 3 : ℂ) • (1 : CMatrix Qutrit)

lemma deltaMatrix_isHermitian (ξ : State Qutrit) : (deltaMatrix ξ).IsHermitian := by
  rw [deltaMatrix, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, ξ.pos.isHermitian.eq]
  have hs : star (1 / 3 : ℂ) = (1 / 3 : ℂ) := by norm_num [Complex.star_def]
  rw [hs]

/-- Centered expectation values `x_i = Tr[ξ (A_i - I/3)]`. -/
def xOf (ξ : State Qutrit) (i : Fin 6) : ℝ := ((Xc i * deltaMatrix ξ).trace).re

/-- Centered expectation values `y_i = Tr[ζ (B_i - I/3)]`. -/
def yOf (ζ : State Qutrit) (i : Fin 6) : ℝ := ((Yc i * deltaMatrix ζ).trace).re

lemma trace_Xc_mul_state (ξ : State Qutrit) (i : Fin 6) :
    (Xc i * ξ.matrix).trace = ((xOf ξ i : ℝ) : ℂ) := by
  have him : ((Xc i * ξ.matrix).trace).im = 0 :=
    trace_mul_im_eq_zero _ _ (Xc_isHermitian i) ξ.pos.isHermitian
  rw [complex_eq_ofReal_re_of_im_zero him]
  congr 1
  change ((Xc i * ξ.matrix).trace).re = ((Xc i * deltaMatrix ξ).trace).re
  have hdelta : ξ.matrix = deltaMatrix ξ + (1 / 3 : ℂ) • (1 : CMatrix Qutrit) := by
    rw [deltaMatrix]; abel
  have hcalc : Xc i * ξ.matrix = Xc i * deltaMatrix ξ + (1 / 3 : ℂ) • Xc i := by
    rw [hdelta, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  rw [hcalc, Matrix.trace_add, Matrix.trace_smul, trace_Xc i]
  simp

lemma trace_Yc_mul_state (ζ : State Qutrit) (i : Fin 6) :
    (Yc i * ζ.matrix).trace = ((yOf ζ i : ℝ) : ℂ) := by
  have him : ((Yc i * ζ.matrix).trace).im = 0 :=
    trace_mul_im_eq_zero _ _ (Yc_isHermitian i) ζ.pos.isHermitian
  rw [complex_eq_ofReal_re_of_im_zero him]
  congr 1
  change ((Yc i * ζ.matrix).trace).re = ((Yc i * deltaMatrix ζ).trace).re
  have hdelta : ζ.matrix = deltaMatrix ζ + (1 / 3 : ℂ) • (1 : CMatrix Qutrit) := by
    rw [deltaMatrix]; abel
  have hcalc : Yc i * ζ.matrix = Yc i * deltaMatrix ζ + (1 / 3 : ℂ) • Yc i := by
    rw [hdelta, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  rw [hcalc, Matrix.trace_add, Matrix.trace_smul, trace_Yc i]
  simp

lemma sum_xOf_zero (ξ : State Qutrit) : (∑ i : Fin 6, xOf ξ i) = 0 := by
  have hsum : (∑ i : Fin 6, (Xc i * deltaMatrix ξ).trace) = 0 := by
    rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_Xc, zero_mul, Matrix.trace_zero]
  have hre := congrArg Complex.re hsum
  simpa [xOf, Complex.re_sum] using hre

lemma sum_yOf_zero (ζ : State Qutrit) : (∑ i : Fin 6, yOf ζ i) = 0 := by
  have hsum : (∑ i : Fin 6, (Yc i * deltaMatrix ζ).trace) = 0 := by
    rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_Yc, zero_mul, Matrix.trace_zero]
  have hre := congrArg Complex.re hsum
  simpa [yOf, Complex.re_sum] using hre

lemma sum_gram_quadratic (x : Fin 6 → ℝ) (hx : ∑ i : Fin 6, x i = 0) :
    (∑ i : Fin 6, ∑ j : Fin 6, x i * x j *
      (if i = j then (2 / 3 : ℝ) else (-2 / 15 : ℝ))) = (4 / 5) * ∑ i, x i ^ 2 := by
  have hg : ∀ i j : Fin 6, (if i = j then (2 / 3 : ℝ) else (-2 / 15 : ℝ)) =
      (4 / 5 : ℝ) * (if i = j then (1 : ℝ) else 0) - 2 / 15 := by
    intro i j
    by_cases h : i = j <;> simp [h] <;> norm_num
  have hdelta : (∑ i : Fin 6, ∑ j : Fin 6,
      x i * x j * (if i = j then (1 : ℝ) else 0)) = ∑ i : Fin 6, x i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hj
      have hji : i ≠ j := fun h => hj h.symm
      simp [hji]
    · intro hi; simp at hi
  have hprod : (∑ i : Fin 6, ∑ j : Fin 6, x i * x j) =
      (∑ i : Fin 6, x i) * (∑ j : Fin 6, x j) := by
    rw [Finset.sum_mul_sum]
  calc (∑ i : Fin 6, ∑ j : Fin 6, x i * x j *
        (if i = j then (2 / 3 : ℝ) else (-2 / 15 : ℝ)))
      = ∑ i : Fin 6, ∑ j : Fin 6,
          ((4 / 5 : ℝ) * (x i * x j * (if i = j then (1 : ℝ) else 0)) -
            (2 / 15 : ℝ) * (x i * x j)) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [hg i j]; ring
    _ = (∑ i : Fin 6, ∑ j : Fin 6,
            (4 / 5 : ℝ) * (x i * x j * (if i = j then (1 : ℝ) else 0))) -
          (∑ i : Fin 6, ∑ j : Fin 6, (2 / 15 : ℝ) * (x i * x j)) := by
          simp_rw [Finset.sum_sub_distrib]
    _ = (4 / 5 : ℝ) * (∑ i : Fin 6, ∑ j : Fin 6,
            x i * x j * (if i = j then (1 : ℝ) else 0)) -
          (2 / 15 : ℝ) * (∑ i : Fin 6, ∑ j : Fin 6, x i * x j) := by
          have hA : (∑ i : Fin 6, ∑ j : Fin 6,
              (4 / 5 : ℝ) * (x i * x j * (if i = j then (1 : ℝ) else 0))) =
              (4 / 5 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6,
                x i * x j * (if i = j then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]
          have hB : (∑ i : Fin 6, ∑ j : Fin 6, (2 / 15 : ℝ) * (x i * x j)) =
              (2 / 15 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, x i * x j := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]
          rw [hA, hB]
    _ = (4 / 5) * ∑ i, x i ^ 2 := by
          rw [hdelta, hprod]; simp [hx]

lemma sq_sum_le_of_hermitian_family
    (Z : Fin 6 → CMatrix Qutrit) (Δ : CMatrix Qutrit)
    (hZ : ∀ i, (Z i).IsHermitian) (hΔ : Δ.IsHermitian)
    (_hsum : ∑ i : Fin 6, Z i = 0)
    (hgram : ∀ i j : Fin 6, (Z i * Z j).trace =
      if i = j then (2 / 3 : ℂ) else (-2 / 15 : ℂ))
    (x : Fin 6 → ℝ) (hx : ∑ i : Fin 6, x i = 0)
    (hxdef : ∀ i, x i = ((Z i * Δ).trace).re) :
    (∑ i : Fin 6, x i ^ 2) ≤ (4 / 5 : ℝ) * ((Δ * Δ).trace).re := by
  let XH : HermitianMatrix Qutrit := ⟨Δ, hΔ⟩
  let Wmat : CMatrix Qutrit := ∑ i : Fin 6, ((x i : ℝ) : ℂ) • Z i
  have htermHerm : ∀ i : Fin 6, ((((x i : ℝ) : ℂ)) • Z i).IsHermitian := by
    intro i
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (hZ i).eq]
    have hs : star ((x i : ℝ) : ℂ) = ((x i : ℝ) : ℂ) := by simp
    rw [hs]
  have hW : Wmat.IsHermitian := by
    change (∑ i : Fin 6, ((x i : ℝ) : ℂ) • Z i)ᴴ =
      ∑ i : Fin 6, ((x i : ℝ) : ℂ) • Z i
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (htermHerm i).eq
  let YH : HermitianMatrix Qutrit := ⟨Wmat, hW⟩
  let S : ℝ := ∑ i : Fin 6, x i ^ 2
  have hinner : inner ℝ XH YH = S := by
    rw [HermitianMatrix.inner_eq_tracePairing]
    change ((Δ * Wmat).trace).re = S
    have hprod : Δ * Wmat = ∑ i : Fin 6, (((x i : ℝ)) : ℂ) • (Δ * Z i) := by
      change Δ * (∑ i : Fin 6, ((x i : ℝ) : ℂ) • Z i) = _
      rw [Matrix.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Matrix.mul_smul]
    rw [hprod, Matrix.trace_sum, Complex.re_sum]
    simp only [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    calc ∑ i : Fin 6, x i * ((Δ * Z i).trace).re
        = ∑ i : Fin 6, x i * ((Z i * Δ).trace).re := by
            apply Finset.sum_congr rfl; intro i _
            rw [Matrix.trace_mul_comm]
      _ = ∑ i : Fin 6, x i * x i := by
            apply Finset.sum_congr rfl; intro i _
            rw [← hxdef i]
      _ = S := by
            apply Finset.sum_congr rfl; intro i _; ring
  have hnormX : ‖XH‖ ^ 2 = ((Δ * Δ).trace).re := by
    rw [HermitianMatrix.norm_sq_eq_tracePairing_self]
    rfl
  have hnormY : ‖YH‖ ^ 2 = (4 / 5 : ℝ) * S := by
    rw [HermitianMatrix.norm_sq_eq_tracePairing_self]
    change ((Wmat * Wmat).trace).re = (4 / 5 : ℝ) * S
    have hmul : Wmat * Wmat =
        ∑ i : Fin 6, ∑ j : Fin 6,
          (((x i * x j : ℝ)) : ℂ) • (Z i * Z j) := by
      change (∑ i : Fin 6, ((x i : ℝ) : ℂ) • Z i) *
        (∑ j : Fin 6, ((x j : ℝ) : ℂ) • Z j) = _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      push_cast
      ring
    rw [hmul]
    simp_rw [Matrix.trace_sum, Complex.re_sum, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
    have hg : ∀ i j : Fin 6, ((Z i * Z j).trace).re =
        (if i = j then (2 / 3 : ℝ) else (-2 / 15 : ℝ)) := by
      intro i j
      rw [hgram i j]
      by_cases h : i = j <;> simp [h]
    simp_rw [hg]
    exact sum_gram_quadratic x hx
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA_nonneg : 0 ≤ ((Δ * Δ).trace).re := by
    rw [← hnormX]; exact sq_nonneg _
  have hCS := abs_real_inner_le_norm XH YH
  have hsq : S ^ 2 ≤ ((Δ * Δ).trace).re * ((4 / 5 : ℝ) * S) := by
    have habs : |inner ℝ XH YH| = S := by
      rw [hinner]; exact abs_of_nonneg hS_nonneg
    have hCS' : S ≤ ‖XH‖ * ‖YH‖ := by rwa [habs] at hCS
    calc S ^ 2 ≤ (‖XH‖ * ‖YH‖) ^ 2 := pow_le_pow_left₀ hS_nonneg hCS' 2
      _ = ‖XH‖ ^ 2 * ‖YH‖ ^ 2 := by ring
      _ = ((Δ * Δ).trace).re * ((4 / 5 : ℝ) * S) := by rw [hnormX, hnormY]
  change S ≤ (4 / 5 : ℝ) * ((Δ * Δ).trace).re
  by_cases hS0 : S = 0
  · rw [hS0]; exact mul_nonneg (by norm_num) hA_nonneg
  · have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    have h' : ((Δ * Δ).trace).re * ((4 / 5 : ℝ) * S) =
        S * ((4 / 5 : ℝ) * ((Δ * Δ).trace).re) := by ring
    rw [h'] at hsq
    by_contra hlt
    push Not at hlt
    have hmul : S * ((4 / 5 : ℝ) * ((Δ * Δ).trace).re) < S * S :=
      mul_lt_mul_of_pos_left hlt hSpos
    linarith

lemma xOf_sq_sum_le (ξ : State Qutrit) :
    (∑ i : Fin 6, (xOf ξ i) ^ 2) ≤
      (4 / 5 : ℝ) * ((deltaMatrix ξ * deltaMatrix ξ).trace).re :=
  sq_sum_le_of_hermitian_family Xc (deltaMatrix ξ) Xc_isHermitian
    (deltaMatrix_isHermitian ξ) sum_Xc Xc_gram (xOf ξ) (sum_xOf_zero ξ) (fun _ => rfl)

lemma yOf_sq_sum_le (ζ : State Qutrit) :
    (∑ i : Fin 6, (yOf ζ i) ^ 2) ≤
      (4 / 5 : ℝ) * ((deltaMatrix ζ * deltaMatrix ζ).trace).re :=
  sq_sum_le_of_hermitian_family Yc (deltaMatrix ζ) Yc_isHermitian
    (deltaMatrix_isHermitian ζ) sum_Yc Yc_gram (yOf ζ) (sum_yOf_zero ζ) (fun _ => rfl)

lemma state_trace_sq_le_one (ξ : State Qutrit) :
    ((ξ.matrix * ξ.matrix).trace).re ≤ 1 := by
  let hH := ξ.pos.isHermitian
  let U : CMatrix Qutrit := hH.eigenvectorUnitary
  let D : CMatrix Qutrit := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
  have hspec : ξ.matrix = U * D * star U := by
    simpa [U, D, Function.comp_def, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hUstarU : star U * U = 1 := by
    simp [U, Unitary.coe_star_mul_self hH.eigenvectorUnitary]
  have htr : (ξ.matrix * ξ.matrix).trace = (D * D).trace := by
    rw [hspec]
    have hre : U * D * star U * (U * D * star U) = U * (D * D) * star U := by
      calc U * D * star U * (U * D * star U)
          = U * D * ((star U * U) * (D * star U)) := by
              simp only [Matrix.mul_assoc]
        _ = U * D * (D * star U) := by rw [hUstarU, Matrix.one_mul]
        _ = U * (D * D) * star U := by simp only [Matrix.mul_assoc]
    rw [hre]
    calc (U * (D * D) * star U).trace = (star U * U * (D * D)).trace := by
          rw [Matrix.trace_mul_cycle]
      _ = (D * D).trace := by rw [hUstarU, Matrix.one_mul]
  have hD : (D * D).trace = ∑ i : Qutrit, (hH.eigenvalues i : ℂ) ^ 2 := by
    have hDD : D * D = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) ^ 2) := by
      dsimp only [D]
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; ring
    rw [hDD]
    simp [Matrix.trace_diagonal]
  have hlamSum : (∑ i : Qutrit, (hH.eigenvalues i : ℂ)) = 1 := by
    have htrace := hH.trace_eq_sum_eigenvalues
    rw [ξ.trace_eq_one] at htrace
    exact htrace.symm
  have hlamSumR : (∑ i : Qutrit, hH.eigenvalues i) = 1 := by
    have := congrArg Complex.re hlamSum
    simpa [Complex.re_sum] using this
  have hre : ((D * D).trace).re = ∑ i : Qutrit, (hH.eigenvalues i) ^ 2 := by
    rw [hD]
    have h1 : (∑ i : Qutrit, (hH.eigenvalues i : ℂ) ^ 2) =
        ((∑ i : Qutrit, (hH.eigenvalues i) ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h1, Complex.ofReal_re]
  have hle : (∑ i : Qutrit, hH.eigenvalues i ^ 2) ≤ 1 := by
    have h1 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i : Qutrit => hH.eigenvalues i)
      (fun i _ => ξ.pos.eigenvalues_nonneg i)
    rw [hlamSumR] at h1
    simpa using h1
  rw [htr, hre]
  exact hle

lemma deltaMatrix_trace_sq_re_le (ξ : State Qutrit) :
    ((deltaMatrix ξ * deltaMatrix ξ).trace).re ≤ 2 / 3 := by
  have hsq := state_trace_sq_le_one ξ
  set c : ℂ := 1 / 3 with hc
  have hexp : (ξ.matrix - c • 1) * (ξ.matrix - c • 1) =
      ξ.matrix * ξ.matrix - (2 * c) • ξ.matrix + (c * c) • (1 : CMatrix Qutrit) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    have h2 : (2 * c) • ξ.matrix = c • ξ.matrix + c • ξ.matrix := by
      rw [show 2 * c = c + c by ring, add_smul]
    rw [h2]
    abel
  have hcomplex : (deltaMatrix ξ * deltaMatrix ξ).trace =
      (ξ.matrix * ξ.matrix).trace - (1 / 3 : ℂ) := by
    change ((ξ.matrix - c • 1) * (ξ.matrix - c • 1)).trace = _
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_one, ξ.trace_eq_one]
    have hcard : (Fintype.card Qutrit : ℂ) = 3 := by simp [Qutrit]
    rw [hcard, hc]
    simp only [smul_eq_mul]
    have hA : (2 * (1 / 3 : ℂ)) * 1 = 2 / 3 := by norm_num
    have hB : ((1 / 3 : ℂ) * (1 / 3)) * 3 = 1 / 3 := by norm_num
    rw [hA, hB]
    ring
  rw [hcomplex, Complex.sub_re]
  have hc13 : ((1 / 3 : ℂ)).re = 1 / 3 := by norm_num
  rw [hc13]
  linarith

lemma xOf_sq_sum_le_815 (ξ : State Qutrit) :
    (∑ i : Fin 6, (xOf ξ i) ^ 2) ≤ 8 / 15 := by
  have h1 := xOf_sq_sum_le ξ
  have h2 := deltaMatrix_trace_sq_re_le ξ
  calc (∑ i : Fin 6, (xOf ξ i) ^ 2)
      ≤ (4 / 5 : ℝ) * ((deltaMatrix ξ * deltaMatrix ξ).trace).re := h1
    _ ≤ (4 / 5 : ℝ) * (2 / 3) := by gcongr
    _ = 8 / 15 := by norm_num

lemma yOf_sq_sum_le_815 (ζ : State Qutrit) :
    (∑ i : Fin 6, (yOf ζ i) ^ 2) ≤ 8 / 15 := by
  have h1 := yOf_sq_sum_le ζ
  have h2 := deltaMatrix_trace_sq_re_le ζ
  calc (∑ i : Fin 6, (yOf ζ i) ^ 2)
      ≤ (4 / 5 : ℝ) * ((deltaMatrix ζ * deltaMatrix ζ).trace).re := h1
    _ ≤ (4 / 5 : ℝ) * (2 / 3) := by gcongr
    _ = 8 / 15 := by norm_num


/-! ## Product-state lower bound and separability threshold -/

lemma trace_icoQ_prod_complex (ξ ζ : State Qutrit) :
    (icoQ * (ξ.prod ζ).matrix).trace =
      (5 / 6 : ℂ) * ∑ i : Fin 6,
        (((aState i).matrix * ξ.matrix).trace) *
          (((bState i).matrix * ζ.matrix).trace) := by
  rw [icoQ_eq_paper]
  rw [show (ξ.prod ζ).matrix = Matrix.kronecker ξ.matrix ζ.matrix from rfl]
  rw [Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [kronecker_mul_kronecker, trace_kronecker_CMat]

lemma trace_aState_mul_state (ξ : State Qutrit) (i : Fin 6) :
    ((aState i).matrix * ξ.matrix).trace =
      (((1 / 3 : ℝ) + xOf ξ i : ℝ) : ℂ) := by
  have hA : (aState i).matrix = Xc i + (1 / 3 : ℂ) • (1 : CMatrix Qutrit) := by
    rw [Xc]; abel
  rw [hA, Matrix.add_mul, Matrix.trace_add, trace_Xc_mul_state]
  rw [show ((1 / 3 : ℂ) • (1 : CMatrix Qutrit)) * ξ.matrix =
      (1 / 3 : ℂ) • ξ.matrix by rw [Matrix.smul_mul, Matrix.one_mul]]
  rw [Matrix.trace_smul, ξ.trace_eq_one, smul_eq_mul, mul_one]
  push_cast
  ring

lemma trace_bState_mul_state (ζ : State Qutrit) (i : Fin 6) :
    ((bState i).matrix * ζ.matrix).trace =
      (((1 / 3 : ℝ) + yOf ζ i : ℝ) : ℂ) := by
  have hB : (bState i).matrix = Yc i + (1 / 3 : ℂ) • (1 : CMatrix Qutrit) := by
    rw [Yc]; abel
  rw [hB, Matrix.add_mul, Matrix.trace_add, trace_Yc_mul_state]
  rw [show ((1 / 3 : ℂ) • (1 : CMatrix Qutrit)) * ζ.matrix =
      (1 / 3 : ℂ) • ζ.matrix by rw [Matrix.smul_mul, Matrix.one_mul]]
  rw [Matrix.trace_smul, ζ.trace_eq_one, smul_eq_mul, mul_one]
  push_cast
  ring

lemma sum_one_third_add (x y : Fin 6 → ℝ) (hx : ∑ i : Fin 6, x i = 0)
    (hy : ∑ i : Fin 6, y i = 0) :
    (∑ i : Fin 6, ((1 / 3 : ℝ) + x i) * ((1 / 3 : ℝ) + y i)) =
      2 / 3 + ∑ i : Fin 6, x i * y i := by
  have hexp : (∑ i : Fin 6, ((1 / 3 : ℝ) + x i) * ((1 / 3 : ℝ) + y i)) =
      ∑ i : Fin 6, ((1 / 9 : ℝ) + (1 / 3 : ℝ) * x i + (1 / 3 : ℝ) * y i + x i * y i) := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum, hx, hy]
  norm_num

lemma trace_icoQ_prod (ξ ζ : State Qutrit) :
    (icoQ * (ξ.prod ζ).matrix).trace =
      ((((5 / 6 : ℝ) * ((2 / 3 : ℝ) + ∑ i : Fin 6, xOf ξ i * yOf ζ i)) : ℝ) : ℂ) := by
  rw [trace_icoQ_prod_complex]
  have hterm : ∀ i : Fin 6,
      (((aState i).matrix * ξ.matrix).trace) * (((bState i).matrix * ζ.matrix).trace) =
        ((((1 / 3 : ℝ) + xOf ξ i) * ((1 / 3 : ℝ) + yOf ζ i) : ℝ) : ℂ) := by
    intro i
    rw [trace_aState_mul_state, trace_bState_mul_state]
    push_cast
    ring
  simp only [hterm]
  rw [← Complex.ofReal_sum (s := Finset.univ)]
  have hsum := sum_one_third_add (xOf ξ) (yOf ζ) (sum_xOf_zero ξ) (sum_yOf_zero ζ)
  rw [hsum]
  push_cast
  ring

lemma dot_ge_neg_eight_fifteenths {x y : Fin 6 → ℝ}
    (hx : ∑ i : Fin 6, x i ^ 2 ≤ 8 / 15) (hy : ∑ i : Fin 6, y i ^ 2 ≤ 8 / 15) :
    -8 / 15 ≤ ∑ i : Fin 6, x i * y i := by
  have hCS : (∑ i : Fin 6, x i * y i) ^ 2 ≤
      (∑ i : Fin 6, x i ^ 2) * (∑ i : Fin 6, y i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hprod : (∑ i : Fin 6, x i ^ 2) * (∑ i : Fin 6, y i ^ 2) ≤ (8 / 15 : ℝ) ^ 2 := by
    calc (∑ i : Fin 6, x i ^ 2) * (∑ i : Fin 6, y i ^ 2)
        ≤ (8 / 15 : ℝ) * (8 / 15 : ℝ) := by gcongr
      _ = (8 / 15 : ℝ) ^ 2 := by ring
  by_contra hle
  have hlt : ∑ i : Fin 6, x i * y i < -8 / 15 := not_le.mp hle
  have h1 : 0 < -(8 / 15 : ℝ) - ∑ i : Fin 6, x i * y i := by linarith
  have h2 : 0 < -(∑ i : Fin 6, x i * y i) + 8 / 15 := by linarith
  have hpos : 0 < (-(8 / 15 : ℝ) - ∑ i, x i * y i) *
      (-(∑ i, x i * y i) + 8 / 15) := mul_pos h1 h2
  have hexp : (-(8 / 15 : ℝ) - ∑ i, x i * y i) * (-(∑ i, x i * y i) + 8 / 15) =
      (∑ i : Fin 6, x i * y i) ^ 2 - (8 / 15 : ℝ) ^ 2 := by ring
  nlinarith [hCS, hprod, hpos, hexp]

lemma trace_icoQ_prod_ge (ξ ζ : State Qutrit) :
    (1 / 9 : ℝ) ≤ (icoQ * (ξ.prod ζ).matrix).trace.re := by
  rw [trace_icoQ_prod ξ ζ, Complex.ofReal_re]
  have hx := xOf_sq_sum_le_815 ξ
  have hy := yOf_sq_sum_le_815 ζ
  have hdot := dot_ge_neg_eight_fifteenths hx hy
  nlinarith

lemma P_weight_eq_one_sub_Q_weight (ρ : State Bipartite) :
    ((icoP * ρ.matrix).trace).re = 1 - ((icoQ * ρ.matrix).trace).re := by
  have h : icoP * ρ.matrix = ρ.matrix - icoQ * ρ.matrix := by
    rw [icoP, Matrix.sub_mul, Matrix.one_mul]
  rw [h, Matrix.trace_sub, Complex.sub_re, ρ.trace_eq_one]
  norm_num

lemma P_weight_averageState {ι : Type*} [Fintype ι] (E : Ensemble ι Bipartite) :
    ((icoP * E.averageState.matrix).trace).re =
      ∑ i, (E.probs i : ℝ) * ((icoP * (E.states i).matrix).trace).re := by
  rw [Ensemble.averageState_matrix, Matrix.mul_sum]
  have hterm : ∀ i, icoP * ((E.probs i) • (E.states i).matrix) =
      (E.probs i) • (icoP * (E.states i).matrix) := by
    intro i; rw [Matrix.mul_smul]
  simp only [hterm, Matrix.trace_sum, Complex.re_sum, Matrix.trace_smul]
  apply Finset.sum_congr rfl
  intro i _
  simp [NNReal.smul_def]

lemma separable_P_weight_le (ρ : State Bipartite) (hρ : QIT.IsSeparable.{0, 0, w} ρ) :
    ((icoP * ρ.matrix).trace).re ≤ 8 / 9 := by
  induction hρ with
  | product ξ ζ =>
      have hQ := trace_icoQ_prod_ge ξ ζ
      rw [P_weight_eq_one_sub_Q_weight]
      linarith
  | @averageState ι _ E hE ih =>
      rw [P_weight_averageState E]
      calc ∑ i, (E.probs i : ℝ) * ((icoP * (E.states i).matrix).trace).re
          ≤ ∑ i, (E.probs i : ℝ) * (8 / 9) := by
              apply Finset.sum_le_sum
              intro i _
              exact mul_le_mul_of_nonneg_left (ih i) (E.prob_nonneg i)
        _ = 8 / 9 := by
              rw [← Finset.sum_mul]
              have hsum : (∑ i, (E.probs i : ℝ)) = 1 := by
                exact_mod_cast E.weights_sum
              rw [hsum, one_mul]

lemma P_weight_sigma (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    ((icoP * (sigmaState p hp).matrix).trace).re = p := by
  change ((icoP * sigmaMatrix p).trace).re = p
  rw [sigmaMatrix, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, trace_icoP_sq, trace_icoP_mul_icoQ]
  simp only [smul_eq_mul, mul_zero, add_zero]
  have h4 : ((((p / 4 : ℝ)) : ℂ)) * 4 = (p : ℂ) := by push_cast; ring
  rw [h4, Complex.ofReal_re]

/-! ### Explicit separable decompositions of `σ_0` and `σ_{8/9}` -/

/-- The vector `(1, 1, 1)/√3`. -/
def sNorm : ℝ := Real.sqrt 3
def sAmp (_i : Qutrit) : ℂ := ((sNorm : ℂ))⁻¹

lemma sNorm_sq : (sNorm : ℂ) ^ 2 = 3 := by
  have h : sNorm ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [show (sNorm : ℂ) ^ 2 = ((sNorm ^ 2 : ℝ) : ℂ) by push_cast; ring, h]
  norm_num

lemma star_sNorm : star (sNorm : ℂ) = (sNorm : ℂ) := by
  simp [sNorm]

lemma sNorm_inv_sq : ((sNorm : ℂ))⁻¹ * ((sNorm : ℂ))⁻¹ = (1 / 3 : ℂ) := by
  rw [← mul_inv]
  have hs : (sNorm : ℂ) * (sNorm : ℂ) = 3 := by
    rw [← sq, sNorm_sq]
  rw [hs]
  norm_num

lemma star_sAmp (i : Qutrit) : star (sAmp i) = sAmp i := by
  unfold sAmp
  rw [star_inv₀, star_sNorm]

lemma sAmp_mul_star (i : Qutrit) : sAmp i * star (sAmp i) = (1 / 3 : ℂ) := by
  rw [star_sAmp]
  exact sNorm_inv_sq

def sPure : PureVector Qutrit where
  amp := sAmp
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace, dotProduct, Fin.sum_univ_three]
    change sAmp 0 * star (sAmp 0) + sAmp 1 * star (sAmp 1) +
      sAmp 2 * star (sAmp 2) = 1
    rw [sAmp_mul_star, sAmp_mul_star, sAmp_mul_star]
    norm_num

def sState : State Qutrit := sPure.state

def ones3 : Mat3 := fun _ _ => ⟨1, 0⟩
def ones9 : Mat9 := fun _ _ => ⟨1, 0⟩

lemma sState_matrix_eq :
    sState.matrix = (1 / 3 : ℂ) • ic.mapMatrix ones3 := by
  apply Matrix.ext
  intro i j
  simp only [sState, sPure, PureVector.state_matrix_apply, sAmp, Matrix.smul_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, ones3, smul_eq_mul, ic_intPair]
  rw [star_inv₀, star_sNorm, sNorm_inv_sq]
  norm_num

lemma sState_prod_matrix_eq :
    (sState.prod sState).matrix = (1 / 9 : ℂ) • ic.mapMatrix ones9 := by
  rw [show (sState.prod sState).matrix = Matrix.kronecker sState.matrix sState.matrix from rfl]
  rw [sState_matrix_eq]
  apply Matrix.ext
  intro x y
  rcases x with ⟨a, b⟩
  rcases y with ⟨a', b'⟩
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    RingHom.mapMatrix_apply, Matrix.map_apply, ones3, ones9, ic_intPair]
  ring

lemma Qsc_ones_trace : Matrix.trace (Qsc * ones9) = (⟨6, 0⟩ : IPhi) := by decide

lemma trace_icoQ_rhoS :
    (icoQ * (sState.prod sState).matrix).trace = (1 / 9 : ℂ) := by
  rw [sState_prod_matrix_eq, icoQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← map_mul (ic.mapMatrix), Matrix.trace_smul, trace_icMap, Qsc_ones_trace]
  have h6 : ic (⟨6, 0⟩ : IPhi) = 6 := by norm_num [ic, icReal, icRealFun]
  rw [h6]
  norm_num

lemma icoTwirlLin_rhoS :
    icoTwirlLin (sState.prod sState).matrix = sigmaMatrix (8 / 9) := by
  rw [icoTwirlLin_eq_twirl]
  have hP : (icoP * (sState.prod sState).matrix).trace = (8 / 9 : ℂ) := by
    have h : icoP * (sState.prod sState).matrix =
        (sState.prod sState).matrix - icoQ * (sState.prod sState).matrix := by
      rw [icoP, Matrix.sub_mul, Matrix.one_mul]
    rw [h, Matrix.trace_sub, (sState.prod sState).trace_eq_one, trace_icoQ_rhoS]
    norm_num
  rw [hP, trace_icoQ_rhoS]
  unfold sigmaMatrix
  norm_num

lemma nnreal_smul_matrix_eq {n : Type*} [Fintype n] [DecidableEq n]
    (r : ℝ≥0) (M : CMatrix n) :
    r • M = (((r : ℝ) : ℂ)) • M := by
  ext i j
  simp only [Matrix.smul_apply, NNReal.smul_def, Complex.real_smul, smul_eq_mul]

def sigmaZeroEnsemble : Ensemble (Fin 6) Bipartite where
  probs := fun _ => (1 / 6 : ℝ≥0)
  weights_sum := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  states := fun i => (aState i).prod (bState i)

lemma sigmaZeroEnsemble_averageState :
    sigmaZeroEnsemble.averageState.matrix = sigmaMatrix 0 := by
  rw [Ensemble.averageState_matrix, sigmaMatrix]
  have h0 : (((0 / 4 : ℝ)) : ℂ) = 0 := by norm_num
  have h5 : ((((1 - 0) / 5 : ℝ)) : ℂ) = (((1 / 5 : ℝ)) : ℂ) := by norm_num
  rw [h0, h5, zero_smul, zero_add]
  calc ∑ i : Fin 6, (sigmaZeroEnsemble.probs i) • (sigmaZeroEnsemble.states i).matrix
      = ∑ i : Fin 6, (((1 / 6 : ℝ)) : ℂ) •
          Matrix.kronecker (aState i).matrix (bState i).matrix := by
          apply Finset.sum_congr rfl; intro i _
          rw [nnreal_smul_matrix_eq]
          rfl
    _ = (((1 / 6 : ℝ)) : ℂ) • ∑ i : Fin 6,
          Matrix.kronecker (aState i).matrix (bState i).matrix := by
          rw [← Finset.smul_sum]
    _ = (((1 / 5 : ℝ)) : ℂ) • icoQ := by
          rw [icoQ_eq_paper]
          have hcast5 : (((1 / 5 : ℝ)) : ℂ) = (1 / 5 : ℂ) := by norm_num
          have hcast6 : (((1 / 6 : ℝ)) : ℂ) = (1 / 6 : ℂ) := by norm_num
          rw [hcast5, hcast6, smul_smul]
          congr 1
          norm_num

lemma sigmaZero_separable :
    QIT.IsSeparable.{0, 0, 0} (sigmaState 0 ⟨by norm_num, by norm_num⟩) := by
  have hstate : sigmaZeroEnsemble.averageState =
      sigmaState 0 ⟨by norm_num, by norm_num⟩ :=
    State.ext (by rw [sigmaZeroEnsemble_averageState]; rfl)
  rw [← hstate]
  exact QIT.IsSeparable.averageState sigmaZeroEnsemble (fun i => QIT.IsSeparable.product _ _)

lemma sigma89Ensemble_state_matrix (g : Fin 60) :
    (((icoUnitaryChannel (icoUc g) (icoUc_conjTranspose_mul g)).applyState sState).prod
      ((icoUnitaryChannel (icoVc g) (icoVc_conjTranspose_mul g)).applyState sState)).matrix =
      icoW g * (sState.prod sState).matrix * (icoW g)ᴴ := by
  rw [show (sState.prod sState).matrix =
    Matrix.kronecker sState.matrix sState.matrix from rfl]
  change Matrix.kronecker
      ((icoUnitaryChannel (icoUc g) (icoUc_conjTranspose_mul g)).applyState sState).matrix
      ((icoUnitaryChannel (icoVc g) (icoVc_conjTranspose_mul g)).applyState sState).matrix =
    icoW g * Matrix.kronecker sState.matrix sState.matrix * (icoW g)ᴴ
  simp only [Channel.applyState, icoUnitaryChannel_map_apply]
  rw [icoW, kronecker_conj, kronecker_mul_kronecker, kronecker_mul_kronecker]

def sigma89Ensemble : Ensemble (Fin 60) Bipartite where
  probs := fun _ => (1 / 60 : ℝ≥0)
  weights_sum := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  states := fun g =>
    ((icoUnitaryChannel (icoUc g) (icoUc_conjTranspose_mul g)).applyState sState).prod
      ((icoUnitaryChannel (icoVc g) (icoVc_conjTranspose_mul g)).applyState sState)

lemma sigma89Ensemble_averageState :
    sigma89Ensemble.averageState.matrix = sigmaMatrix (8 / 9) := by
  rw [Ensemble.averageState_matrix]
  calc ∑ g : Fin 60, (sigma89Ensemble.probs g) • (sigma89Ensemble.states g).matrix
      = ∑ g : Fin 60, (((1 / 60 : ℝ)) : ℂ) •
          (icoW g * (sState.prod sState).matrix * (icoW g)ᴴ) := by
          apply Finset.sum_congr rfl; intro g _
          rw [nnreal_smul_matrix_eq]
          exact congrArg (fun M => (((1 / 60 : ℝ)) : ℂ) • M)
            (sigma89Ensemble_state_matrix g)
    _ = (((1 / 60 : ℝ)) : ℂ) •
          ∑ g : Fin 60, icoW g * (sState.prod sState).matrix * (icoW g)ᴴ := by
          rw [← Finset.smul_sum]
    _ = icoTwirlLin (sState.prod sState).matrix := by
          rw [icoTwirl_apply_sum]
          have hcast : (((1 / 60 : ℝ)) : ℂ) = (1 / 60 : ℂ) := by norm_num
          rw [hcast]
          rfl
    _ = sigmaMatrix (8 / 9) := icoTwirlLin_rhoS

lemma sigma89_separable :
    QIT.IsSeparable.{0, 0, 0} (sigmaState (8 / 9) ⟨by norm_num, by norm_num⟩) := by
  have hstate : sigma89Ensemble.averageState =
      sigmaState (8 / 9) ⟨by norm_num, by norm_num⟩ :=
    State.ext (by rw [sigma89Ensemble_averageState]; rfl)
  rw [← hstate]
  exact QIT.IsSeparable.averageState sigma89Ensemble (fun g => QIT.IsSeparable.product _ _)

/-! ### Convex combinations and the exact threshold -/

def convexState (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ρ σ : State Bipartite) : State Bipartite where
  matrix := (((α : ℝ)) : ℂ) • ρ.matrix + ((((1 - α) : ℝ)) : ℂ) • σ.matrix
  pos := by
    have h1α : 0 ≤ 1 - α := by linarith
    have h1 : (0 : ℂ) ≤ (((α : ℝ)) : ℂ) := by
      rw [Complex.nonneg_iff]
      exact ⟨by rw [Complex.ofReal_re]; exact hα0, by simp⟩
    have h2 : (0 : ℂ) ≤ ((((1 - α) : ℝ)) : ℂ) := by
      rw [Complex.nonneg_iff]
      exact ⟨by rw [Complex.ofReal_re]; exact h1α, by simp⟩
    exact (ρ.pos.smul h1).add (σ.pos.smul h2)
  trace_eq_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρ.trace_eq_one,
      σ.trace_eq_one]
    simp only [smul_eq_mul, mul_one]
    have hsum : ((α : ℝ) : ℂ) + (((1 - α : ℝ)) : ℂ) = 1 := by push_cast; ring
    rw [hsum]

def pairEnsemble (w0 w1 : ℝ≥0) (hw : w0 + w1 = 1) (ρ σ : State Bipartite) :
    Ensemble (Fin 2) Bipartite where
  probs := fun k => if k = 0 then w0 else w1
  weights_sum := by
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [h10, hw]
  states := fun k => if k = 0 then ρ else σ

lemma pairEnsemble_averageState_matrix (w0 w1 : ℝ≥0) (hw : w0 + w1 = 1)
    (ρ σ : State Bipartite) :
    (pairEnsemble w0 w1 hw ρ σ).averageState.matrix =
      (((w0 : ℝ) : ℂ)) • ρ.matrix + (((w1 : ℝ) : ℂ)) • σ.matrix := by
  rw [Ensemble.averageState_matrix, Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [pairEnsemble, ite_true, ite_false, h10]
  rw [nnreal_smul_matrix_eq, nnreal_smul_matrix_eq]

lemma isSeparable_convex_comb (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ρ σ : State Bipartite) (hρ : QIT.IsSeparable.{0, 0, 0} ρ)
    (hσ : QIT.IsSeparable.{0, 0, 0} σ) :
    QIT.IsSeparable.{0, 0, 0} (convexState α hα0 hα1 ρ σ) := by
  let w0 : ℝ≥0 := ⟨α, hα0⟩
  let w1 : ℝ≥0 := ⟨1 - α, by linarith⟩
  have hw : w0 + w1 = 1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, NNReal.coe_one]
    change α + (1 - α) = 1
    ring
  have havg : (pairEnsemble w0 w1 hw ρ σ).averageState =
      convexState α hα0 hα1 ρ σ := by
    apply State.ext
    rw [pairEnsemble_averageState_matrix]
    change (((w0 : ℝ) : ℂ)) • ρ.matrix + (((w1 : ℝ) : ℂ)) • σ.matrix =
      (((α : ℝ)) : ℂ) • ρ.matrix + ((((1 - α : ℝ)) : ℂ)) • σ.matrix
    have hw0 : ((w0 : ℝ) : ℂ) = ((α : ℝ) : ℂ) := rfl
    have hw1 : ((w1 : ℝ) : ℂ) = (((1 - α : ℝ)) : ℂ) := rfl
    rw [hw0, hw1]
  rw [← havg]
  exact QIT.IsSeparable.averageState (pairEnsemble w0 w1 hw ρ σ) (fun k => by
    fin_cases k
    · simpa [pairEnsemble] using hρ
    · simpa [pairEnsemble] using hσ)

lemma sigmaMatrix_eq_convex (p : ℝ) :
    sigmaMatrix p =
      ((((9 * p / 8 : ℝ)) : ℂ)) • sigmaMatrix (8 / 9) +
        ((((1 - 9 * p / 8 : ℝ)) : ℂ)) • sigmaMatrix 0 := by
  apply Matrix.ext
  intro i j
  simp only [sigmaMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma isSeparable_sigma_of_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp89 : p ≤ 8 / 9) :
    QIT.IsSeparable.{0, 0, 0} (sigmaState p ⟨hp0, hp1⟩) := by
  let α : ℝ := 9 * p / 8
  have hα0 : 0 ≤ α := by unfold α; positivity
  have hα1 : α ≤ 1 := by unfold α; nlinarith [hp89]
  have hconvex := isSeparable_convex_comb α hα0 hα1
    (sigmaState (8 / 9) ⟨by norm_num, by norm_num⟩)
    (sigmaState 0 ⟨by norm_num, by norm_num⟩)
    sigma89_separable sigmaZero_separable
  have hstate : sigmaState p ⟨hp0, hp1⟩ =
      convexState α hα0 hα1
        (sigmaState (8 / 9) ⟨by norm_num, by norm_num⟩)
        (sigmaState 0 ⟨by norm_num, by norm_num⟩) := by
    apply State.ext
    change sigmaMatrix p =
      (((α : ℝ)) : ℂ) • sigmaMatrix (8 / 9) + ((((1 - α : ℝ)) : ℂ)) • sigmaMatrix 0
    exact sigmaMatrix_eq_convex p
  rw [hstate]
  exact hconvex

/-- The exact separability threshold of the icosahedral family `σ_p`:
`σ_p` is separable if and only if `p ≤ 8/9`, for every `p ∈ [0,1]`. -/
theorem isSeparable_sigma_iff (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QIT.IsSeparable.{0, 0, 0} (sigmaState p ⟨hp0, hp1⟩) ↔ p ≤ 8 / 9 := by
  constructor
  · intro hsep
    by_contra hgt
    have hp89 : 8 / 9 < p := not_le.mp hgt
    have hle := separable_P_weight_le (sigmaState p ⟨hp0, hp1⟩) hsep
    have hP := P_weight_sigma p ⟨hp0, hp1⟩
    rw [hP] at hle
    linarith
  · intro hp89
    exact isSeparable_sigma_of_le p hp0 hp1 hp89


/-! ## Gram matrix of the six product vectors and remaining group data -/

/-- The six product amplitudes `a_i ⊗ b_i`. -/
def prodAmp (i : Fin 6) : Bipartite → ℂ := fun x => aAmp i x.1 * bAmp i x.2

/-- Inner product `⟨a_i ⊗ b_i, a_j ⊗ b_j⟩`. -/
def prodInner (i j : Fin 6) : ℂ := innerA i j * innerB i j

lemma prodInner_eq (i j : Fin 6) :
    prodInner i j = if i = j then 1 else -1 / 5 := by
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl]
    unfold prodInner
    rw [innerA_diag, innerB_diag, one_mul]
  · rw [ite_eq_right h]
    exact innerA_mul_innerB i j h

lemma inner_prodAmp (i j : Fin 6) :
    ∑ x : Bipartite, star (prodAmp i x) * prodAmp j x = prodInner i j := by
  have hA : (∑ a : Qutrit, aAmp i a * aAmp j a) = innerA i j := by
    simpa [star_aAmp] using innerA_compute i j
  have hB : (∑ b : Qutrit, bAmp i b * bAmp j b) = innerB i j := by
    simpa [star_bAmp] using innerB_compute i j
  have hsum : (∑ x : Bipartite, star (prodAmp i x) * prodAmp j x) =
      (∑ a : Qutrit, aAmp i a * aAmp j a) *
        (∑ b : Qutrit, bAmp i b * bAmp j b) := by
    simp only [prodAmp, star_mul, star_aAmp, star_bAmp]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  rw [hsum, hA, hB]
  rfl

/-- The Gram matrix of the six product vectors `a_i ⊗ b_i` is `(6I - J)/5`. -/
def prodGram : Matrix (Fin 6) (Fin 6) ℂ := fun i j => prodInner i j

def allOnes6 : Matrix (Fin 6) (Fin 6) ℂ := fun _ _ => 1

lemma prodGram_eq_formula :
    prodGram = (6 / 5 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) - (1 / 5 : ℂ) • allOnes6 := by
  ext i j
  simp only [prodGram, prodInner_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    allOnes6, smul_eq_mul]
  by_cases h : i = j <;> simp [h] <;> norm_num

lemma prodGram_isHermitian : prodGram.IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [prodGram, prodInner_eq, Matrix.conjTranspose_apply]
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := fun hh => h hh.symm
    simp only [h, hji, ite_false]
    norm_num [Complex.star_def]

lemma prodGram_mul_self : prodGram * prodGram = (6 / 5 : ℂ) • prodGram := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [prodGram, prodInner_eq, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_six] <;>
    norm_num

lemma prodGram_trace : Matrix.trace prodGram = 6 := by
  simp [Matrix.trace, Matrix.diag, prodGram, prodInner_eq]

/-- The scaled Gram projector `(5/6) G` has rank five. -/
lemma prodGram_rank : Matrix.rank prodGram = 5 := by
  have hidem : ((5 / 6 : ℂ) • prodGram) * ((5 / 6 : ℂ) • prodGram) =
      (5 / 6 : ℂ) • prodGram := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, prodGram_mul_self, smul_smul]
    norm_num
  have hherm : ((5 / 6 : ℂ) • prodGram).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, prodGram_isHermitian.eq]
    have hs : star (5 / 6 : ℂ) = (5 / 6 : ℂ) := by norm_num [Complex.star_def]
    rw [hs]
  have htr : ((5 / 6 : ℂ) • prodGram).trace = 5 := by
    rw [Matrix.trace_smul, prodGram_trace]
    simp only [smul_eq_mul]
    norm_num
  have hrank := rank_eq_trace_of_proj ((5 / 6 : ℂ) • prodGram) hherm hidem
  rw [htr] at hrank
  have hre := congrArg Complex.re hrank
  simp only [Complex.natCast_re] at hre
  have h5 : Matrix.rank ((5 / 6 : ℂ) • prodGram) = 5 := by exact_mod_cast hre.symm
  rw [← h5]
  exact (Matrix.rank_smul_of_mem_nonZeroDivisors prodGram
    (mem_nonZeroDivisors_of_ne_zero (by norm_num : (5 / 6 : ℂ) ≠ 0))).symm

/-! ### Icosahedral group laws, traces, orders and overlap -/

lemma icoRotations_mul_closed (g h : Fin 60) :
    ∃ k : Fin 60, icoUc k = icoUc g * icoUc h ∧
      icoVc k = icoVc g * icoVc h ∧ icoW k = icoW g * icoW h :=
  ⟨icoMulIdx g h, (icoUc_mul g h).symm, (icoVc_mul g h).symm, (icoW_mul g h).symm⟩

lemma icoRotations_inv_closed (g : Fin 60) :
    ∃ k : Fin 60, icoUc k = (icoUc g)ᴴ ∧
      icoVc k = (icoVc g)ᴴ ∧ icoW k = (icoW g)ᴴ :=
  ⟨icoInvIdx g, (icoUc_conjTranspose g).symm, (icoVc_conjTranspose g).symm,
    (icoW_conjTranspose g).symm⟩

lemma icoAxis_action_summary (g : Fin 60) (k : Fin 6) :
    (icoUc g *ᵥ aAmp k = icoSignC (icoAxisSign g k) • aAmp (icoAxisPerm g k)) ∧
    (icoVc g *ᵥ bAmp k = icoSignC (icoAxisSign g k) • bAmp (icoAxisPerm g k)) :=
  ⟨icoUc_mulVec_aAmp g k, icoVc_mulVec_bAmp g k⟩

lemma icoUc_entries_Qsqrt5 (g : Fin 60) (i j : Qutrit) :
    ∃ a b : ℚ, icoUc g i j =
      ((((a : ℝ) + (b : ℝ) * phiR) : ℝ) : ℂ) := by
  refine ⟨((icoMats g i j).a : ℚ) / 2, ((icoMats g i j).b : ℚ) / 2, ?_⟩
  simp [icoUc, icoHalfMat, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ic, icReal,
    icRealFun]
  ring

lemma icoVc_eq_automorphism (g : Fin 60) (i j : Qutrit) :
    icoVc g i j = (1 / 2 : ℂ) * ic (IPhi.isig (icoMats g i j)) := by
  simp [icoVc, icoHalfMat, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

lemma icoOrder_cases : ∀ g : Fin 60,
    icoOrder g = 1 ∨ icoOrder g = 2 ∨ icoOrder g = 3 ∨ icoOrder g = 5 := by decide

lemma icoOrder_counts :
    ((List.finRange 60).map icoOrder).count 1 = 1 ∧
    ((List.finRange 60).map icoOrder).count 2 = 15 ∧
    ((List.finRange 60).map icoOrder).count 3 = 20 ∧
    ((List.finRange 60).map icoOrder).count 5 = 24 := by decide

lemma icoMats_pow_order : ∀ g : Fin 60,
    (icoMats g) ^ (icoOrder g) =
      ((2 : IPhi) ^ (icoOrder g - 1)) • icoMats 0 := by decide

lemma icoMats_pow_lt_order : ∀ (g : Fin 60) (m : Fin 5),
    1 ≤ m.val → m.val < icoOrder g →
      (icoMats g) ^ m.val ≠ ((2 : IPhi) ^ (m.val - 1)) • icoMats 0 := by decide

/-- The integer trace of `W_g` (`-1, 0, 1`, or `9`). -/
def icoTraceWInt (g : Fin 60) : Int :=
  if icoTrProd g = (⟨36, 0⟩ : IPhi) then 9
  else if icoTrProd g = (⟨4, 0⟩ : IPhi) then 1
  else if icoTrProd g = 0 then 0
  else -1

lemma icoTrProd_eq_four_mul (g : Fin 60) :
    icoTrProd g = (⟨4 * icoTraceWInt g, 0⟩ : IPhi) := by
  fin_cases g <;> decide

lemma icoTraceW_counts :
    ((List.finRange 60).map icoTraceWInt).count 9 = 1 ∧
    ((List.finRange 60).map icoTraceWInt).count 1 = 15 ∧
    ((List.finRange 60).map icoTraceWInt).count 0 = 20 ∧
    ((List.finRange 60).map icoTraceWInt).count (-1) = 24 := by decide

lemma trace_icoW_eq_int (g : Fin 60) :
    (icoW g).trace = (icoTraceWInt g : ℂ) := by
  rw [trace_icoW, icoTrProd_eq_four_mul g, ic_intPair]
  push_cast
  ring

/-- The squared overlap of `|s⟩ ⊗ |s⟩` with each product vector `|a_i⟩ ⊗ |b_i⟩`
is exactly `1/45`. -/
lemma aState_matrix_eq_scaled (i : Fin 6) :
    (aState i).matrix = (1 / 5 : ℂ) • ic.mapMatrix (A5 i) := by
  apply Matrix.ext
  intro r c
  simp only [A5, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul]
  rw [aState_matrix_apply, map_mul, map_mul, map_mul, ← ic_I3m_div_five]
  ring

lemma bState_matrix_eq_scaled (i : Fin 6) :
    (bState i).matrix = (1 / 5 : ℂ) • ic.mapMatrix (B5 i) := by
  apply Matrix.ext
  intro r c
  simp only [B5, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul]
  rw [bState_matrix_apply, map_mul, map_mul, map_mul, ← ic_I2p_div_five]
  ring

lemma trace_aState_sState (i : Fin 6) :
    ((aState i).matrix * sState.matrix).trace =
      (1 / 15 : ℂ) * ic (Matrix.trace (A5 i * ones3)) := by
  rw [sState_matrix_eq, aState_matrix_eq_scaled, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← map_mul (ic.mapMatrix), Matrix.trace_smul, RingHom.mapMatrix_apply, trace_map_ringHom_IPhi]
  congr 1
  norm_num

lemma trace_bState_sState (i : Fin 6) :
    ((bState i).matrix * sState.matrix).trace =
      (1 / 15 : ℂ) * ic (Matrix.trace (B5 i * ones3)) := by
  rw [sState_matrix_eq, bState_matrix_eq_scaled, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← map_mul (ic.mapMatrix), Matrix.trace_smul, RingHom.mapMatrix_apply, trace_map_ringHom_IPhi]
  congr 1
  norm_num

lemma overlap_AB_s_traces (i : Fin 6) :
    Matrix.trace (A5 i * ones3) * Matrix.trace (B5 i * ones3) = (⟨5, 0⟩ : IPhi) := by
  fin_cases i <;> decide

lemma squared_overlap_1_45 (i : Fin 6) :
    (((aState i).matrix * sState.matrix).trace) *
      (((bState i).matrix * sState.matrix).trace) = (1 / 45 : ℂ) := by
  rw [trace_aState_sState, trace_bState_sState]
  have hm : ic (Matrix.trace (A5 i * ones3)) * ic (Matrix.trace (B5 i * ones3)) = (5 : ℂ) := by
    rw [← map_mul, overlap_AB_s_traces i, ic_intPair]
    norm_num
  calc (1 / 15 : ℂ) * ic (Matrix.trace (A5 i * ones3)) *
        ((1 / 15 : ℂ) * ic (Matrix.trace (B5 i * ones3)))
      = (1 / 15 * 1 / 15 : ℂ) * (ic (Matrix.trace (A5 i * ones3)) *
          ic (Matrix.trace (B5 i * ones3))) := by ring
    _ = (1 / 15 * 1 / 15 : ℂ) * 5 := by rw [hm]
    _ = (1 / 45 : ℂ) := by norm_num

end

end Decoupling.Entanglement.Icosahedral
