import Decoupling.LOCC.GateSimulation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The identity protocol and the arc bound (hSim design, task T7)

Issues #39–#41, task T7 of the design for discharging `hSim`: the two
small-angle cases, which do not use the adaptive sign-correction protocol.

This file proves the two "small-angle" cases of `hSim`, in which the adaptive
sign-correction protocol is replaced by `Operational.identityProtocol`:

* `gateProduct_re_ge_cos` — the arc bound: for a gate list with involution
  factors and total angle `T ≤ π`, `2·cos T · 𝕀 ≤ G + Gᴴ`, where `G` is the
  product of the gates.
* `traceNorm_conj_sub_le_four_sin_half` — the integrated form
  `‖τ − (𝕀 ⊗ G) τ (𝕀 ⊗ G)ᴴ‖₁ ≤ 4·sin(T/2)`.
* `identity_corner` — the numerical corner `4·sin(T/2) ≤ δ` for `0 < δ < 2`,
  `0 ≤ T` and `T + log₂(1/δ) < m0`.
* `exists_hSim_of_two_le` — the case `δ ≥ 2`.
* `exists_hSim_of_small_M` — the case `0 < δ < 2` and `M < m0`.

The constants `C3` and `m0` are declared locally (the controller's ruling):
`SignCorrectionSlot.lean` is not a dependency of this task.

## Notes on the proof

* The induction of the arc bound multiplies the new gate on the **right**
  (`gateProduct (g :: gs) = gateProduct gs * rotationGate g.1 g.2.1 g.2.2`).
  The design's intermediate identity `Re(P·g) = cos x·A_P − sin x·{K, B_P}/2`
  omits the Hermitian term `(i·sin x/2)·[A_P, K]`, so the vector estimate is
  the lemma `im_sq_add_re_sq_le_of_isHermitian_involution` below, applied to
  `u = Pᴴv`.
* The corner inequality does not import `Mathlib.Analysis.Real.Pi.Bounds`:
  `4·sin((1 + m0)/2) ≤ 2` is proved from the half-angle formula, `sin y ≤ y`
  and `cos y ≤ 1/√(y² + 1)`, and `gateAngleSum gates ≤ π` from `Real.two_le_pi`.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator

open QIT

namespace Decoupling.LOCC.SignCorrectionIdentity

noncomputable section

/-- Truncation threshold constant `C₃ = C₂ + 800` of the design (local copy). -/
def C3 : ℝ := 2500

/-- The threshold below which the adaptive construction is replaced by the
identity protocol (local copy). -/
def m0 : ℝ := 1 / 32

/-! ## Elementary facts about gate lists -/

private lemma gateAngleSum_nonneg {a b : Type} :
    ∀ gates : List (Gate a b), 0 ≤ gateAngleSum gates
  | [] => le_rfl
  | g :: gs => add_nonneg (abs_nonneg g.1) (gateAngleSum_nonneg gs)

private lemma gateProduct_eq_one_of_gateAngleSum_eq_zero {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] :
    ∀ gates : List (Gate a b), gateAngleSum gates = 0 → gateProduct gates = 1
  | [], _ => rfl
  | g :: gs, h => by
      simp only [gateAngleSum] at h
      have hgs0 : gateAngleSum gs = 0 := by
        linarith [abs_nonneg g.1, gateAngleSum_nonneg gs]
      have hg0 : g.1 = 0 := abs_eq_zero.mp (by linarith [gateAngleSum_nonneg gs])
      simp only [gateProduct, gateProduct_eq_one_of_gateAngleSum_eq_zero gs hgs0, Matrix.one_mul,
        rotationGate, hg0, Real.cos_zero, Real.sin_zero, Complex.ofReal_zero, Complex.ofReal_one,
        mul_zero, zero_smul, add_zero, one_smul]

/-! ## A Cauchy–Schwarz inequality for `dotProduct` -/

private lemma re_dotProduct_self {s : Type} [Fintype s] (w : s → ℂ) :
    (star w ⬝ᵥ w).re = ‖WithLp.toLp 2 w‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]

private lemma re_dotProduct_nonneg {s : Type} [Fintype s] (w : s → ℂ) :
    0 ≤ (star w ⬝ᵥ w).re := by
  rw [re_dotProduct_self]
  positivity

/-- Cauchy–Schwarz for the real part of a complex dot product. -/
private lemma re_dotProduct_sq_le {s : Type} [Fintype s] (u v : s → ℂ) :
    (star u ⬝ᵥ v).re ^ 2 ≤ (star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re := by
  have hcs : ‖inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 v)‖ ≤
      ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := norm_inner_le_norm _ _
  have hinner : inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = star u ⬝ᵥ v := by
    rw [EuclideanSpace.inner_toLp_toLp]
    simp [dotProduct, mul_comm]
  have h1 : (star u ⬝ᵥ v).re ^ 2 ≤ ‖star u ⬝ᵥ v‖ ^ 2 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (star u ⬝ᵥ v)) 2
    rwa [sq_abs] at h2
  have h2 : ‖inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 v)‖ ^ 2 ≤
      (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcs 2
  rw [hinner, mul_pow] at h2
  rw [re_dotProduct_self, re_dotProduct_self]
  linarith

private lemma star_dotProduct_mulVec {s : Type} [Fintype s] (M : CMatrix s) (v w : s → ℂ) :
    star v ⬝ᵥ (M *ᵥ w) = star (Mᴴ *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec]
  congr 1
  rw [Matrix.star_mulVec Mᴴ v, Matrix.conjTranspose_conjTranspose]

/-! ## The vector estimate behind the arc bound -/

/-- For a Hermitian involution `K`, the imaginary part of `⟨u, K v⟩` is bounded
by the "area" of `u` and `v`: `(Im ⟨u, K v⟩)² + (Re ⟨u, v⟩)² ≤ ‖u‖² · ‖v‖²`.
This is the estimate that the design (§3.7) attributes to `Re ⟨B_P v, K v⟩ ≤
‖B_P v‖`; see the report for the correction. -/
private lemma im_sq_add_re_sq_le_of_isHermitian_involution {s : Type} [Fintype s] [DecidableEq s]
    (K : CMatrix s) (hK : K.IsHermitian) (hK2 : K * K = 1) (u v : s → ℂ) :
    (star u ⬝ᵥ (K *ᵥ v)).im ^ 2 + (star u ⬝ᵥ v).re ^ 2 ≤
      (star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re := by
  set a : ℝ := (star u ⬝ᵥ v).re
  set b : ℝ := (star u ⬝ᵥ (K *ᵥ v)).im
  let w : s → ℂ := (a : ℂ) • u + (Complex.I * (b : ℂ)) • (K *ᵥ u)
  have hKu : star (K *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (K *ᵥ v) := by
    rw [Matrix.star_dotProduct, star_dotProduct_mulVec K v u, hK.eq,
      ← Matrix.star_dotProduct u (K *ᵥ v)]
  have hKK : star (K *ᵥ u) ⬝ᵥ (K *ᵥ u) = star u ⬝ᵥ u := by
    rw [star_dotProduct_mulVec K (K *ᵥ u) u, hK.eq, Matrix.mulVec_mulVec, hK2,
      Matrix.one_mulVec]
  have hγ : star (K *ᵥ u) ⬝ᵥ u = star u ⬝ᵥ (K *ᵥ u) := by
    rw [star_dotProduct_mulVec K u u, hK.eq]
  have hstarI : star (Complex.I * (b : ℂ)) = -(Complex.I * (b : ℂ)) := by
    simp
  have hstarw : star w = (a : ℂ) • star u - (Complex.I * (b : ℂ)) • star (K *ᵥ u) := by
    simp only [w, star_add, star_smul, hstarI, Complex.star_def, Complex.conj_ofReal, neg_smul,
      sub_eq_add_neg]
  have hwv' : star w ⬝ᵥ v =
      (a : ℂ) * (star u ⬝ᵥ v) - Complex.I * (b : ℂ) * (star u ⬝ᵥ (K *ᵥ v)) := by
    rw [hstarw, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hKu]
  have hww' : star w ⬝ᵥ w = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) * (star u ⬝ᵥ u) := by
    rw [hstarw]
    simp only [w, sub_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hKK, hγ]
    push_cast
    linear_combination -(star u ⬝ᵥ u) * (b : ℂ) ^ 2 * Complex.I_sq
  have hwv : (star w ⬝ᵥ v).re = a ^ 2 + b ^ 2 := by
    rw [hwv']
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, a, b]
    ring
  have hww : (star w ⬝ᵥ w).re = (a ^ 2 + b ^ 2) * (star u ⬝ᵥ u).re := by
    rw [hww']
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcs := re_dotProduct_sq_le w v
  rw [hwv, hww] at hcs
  have hpos : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  rcases eq_or_lt_of_le hpos with h0 | hpos'
  · have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    rw [ha, hb]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact mul_nonneg (re_dotProduct_nonneg u) (re_dotProduct_nonneg v)
  · nlinarith

/-! ## The real-variable core of the arc bound -/

private lemma arc_real {N a b θ x : ℝ} (hN : 0 ≤ N) (ha : Real.cos θ * N ≤ a)
    (hab : a ^ 2 + b ^ 2 ≤ N ^ 2) (hθ : 0 ≤ θ) (hx : 0 ≤ x) (hθx : θ + x ≤ Real.pi) :
    Real.cos (θ + x) * N ≤ Real.cos x * a - Real.sin x * b := by
  rcases eq_or_lt_of_le hN with rfl | hNpos
  · have ha0 : a = 0 := by nlinarith
    have hb0 : b = 0 := by nlinarith
    simp [ha0, hb0]
  · obtain ⟨φ, hφ0, hφpi, hφ⟩ : ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ Real.pi ∧ a = N * Real.cos φ := by
      refine ⟨Real.arccos (a / N), Real.arccos_nonneg _, Real.arccos_le_pi _, ?_⟩
      have h1 : -1 ≤ a / N := by
        rw [le_div_iff₀ hNpos]
        nlinarith [sq_nonneg b]
      have h2 : a / N ≤ 1 := by
        rw [div_le_iff₀ hNpos]
        nlinarith [sq_nonneg b]
      rw [Real.cos_arccos h1 h2, mul_div_cancel₀ _ hNpos.ne']
    have hφθ : φ ≤ θ := by
      by_contra hlt
      have hlt' : θ < φ := not_le.mp hlt
      have hcos : Real.cos φ < Real.cos θ :=
        Real.cos_lt_cos_of_nonneg_of_le_pi hθ hφpi hlt'
      have hNcos : Real.cos φ * N < Real.cos θ * N := mul_lt_mul_of_pos_right hcos hNpos
      linarith
    have hb : b ≤ N * Real.sin φ := by
      have hsq : b ^ 2 ≤ (N * Real.sin φ) ^ 2 := by
        have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
        have hN2 : N ^ 2 - a ^ 2 = (N * Real.sin φ) ^ 2 := by
          rw [hφ]
          nlinarith
        linarith
      exact le_of_sq_le_sq hsq (mul_nonneg hN (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφpi))
    have hsinx : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])
    have hcosφθ : Real.cos (θ + x) ≤ Real.cos (φ + x) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    calc Real.cos (θ + x) * N
        ≤ Real.cos (φ + x) * N := mul_le_mul_of_nonneg_right hcosφθ hN
      _ = Real.cos x * a - Real.sin x * (N * Real.sin φ) := by
            rw [hφ, Real.cos_add]
            ring
      _ ≤ Real.cos x * a - Real.sin x * b := by
            have hmul : Real.sin x * b ≤ Real.sin x * (N * Real.sin φ) :=
              mul_le_mul_of_nonneg_left hb hsinx
            linarith

/-! ## The arc bound -/

/-- One step of the arc bound, for a nonnegative angle `x`: if `P + Pᴴ ≥ 2 cos θ · 𝕀`
then `P g + (P g)ᴴ ≥ 2 cos (θ + x) · 𝕀`, where `g = cos x · 𝕀 + i sin x · K` for a
Hermitian involution `K`. -/
private lemma re_ge_cos_mul_gate_pos {s : Type} [Fintype s] [DecidableEq s]
    (P K : CMatrix s) (hP : P ∈ Matrix.unitaryGroup s ℂ) (hK : K.IsHermitian) (hK2 : K * K = 1)
    {θ x : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) (hθx : θ + x ≤ Real.pi)
    (hre : (2 * Real.cos θ) • (1 : CMatrix s) ≤ P + Pᴴ) :
    (2 * Real.cos (θ + x)) • (1 : CMatrix s) ≤
      P * ((Real.cos x : ℂ) • 1 + (Complex.I * (Real.sin x : ℂ)) • K) +
        (P * ((Real.cos x : ℂ) • 1 + (Complex.I * (Real.sin x : ℂ)) • K))ᴴ := by
  set g : CMatrix s := (Real.cos x : ℂ) • 1 + (Complex.I * (Real.sin x : ℂ)) • K
  have hPP : P * Pᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hP
    rwa [Matrix.star_eq_conjTranspose] at h
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · show (P * g + (P * g)ᴴ - (2 * Real.cos (θ + x)) • (1 : CMatrix s))ᴴ =
      P * g + (P * g)ᴴ - (2 * Real.cos (θ + x)) • (1 : CMatrix s)
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
    abel
  · intro v
    set N : ℝ := (star v ⬝ᵥ v).re
    set α : ℂ := star v ⬝ᵥ (P *ᵥ v)
    set β : ℂ := star (Pᴴ *ᵥ v) ⬝ᵥ (K *ᵥ v)
    have h1 : star v ⬝ᵥ ((P * g) *ᵥ v) =
        (Real.cos x : ℂ) * α + Complex.I * (Real.sin x : ℂ) * β := by
      rw [← Matrix.mulVec_mulVec, star_dotProduct_mulVec]
      simp only [g, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      rw [← star_dotProduct_mulVec P v v]
    have hsm : star v ᵥ* (P * g)ᴴ = star ((P * g) *ᵥ v) := (Matrix.star_mulVec (P * g) v).symm
    have h2 : star v ⬝ᵥ ((P * g)ᴴ *ᵥ v) =
        star ((Real.cos x : ℂ) * α + Complex.I * (Real.sin x : ℂ) * β) := by
      rw [Matrix.dotProduct_mulVec, hsm, Matrix.star_dotProduct, h1]
    have hNim : (star v ⬝ᵥ v).im = 0 := by
      have hNstar : star v ⬝ᵥ v = star (star v ⬝ᵥ v) := Matrix.star_dotProduct v v
      have him := congrArg Complex.im hNstar
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have h3 : star v ⬝ᵥ ((P * g + (P * g)ᴴ - (2 * Real.cos (θ + x)) • (1 : CMatrix s)) *ᵥ v) =
        ((2 * Real.cos x * α.re - 2 * Real.sin x * β.im - 2 * Real.cos (θ + x) * N : ℝ) : ℂ) := by
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_add, dotProduct_smul, Complex.real_smul, h1, h2]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.star_def,
          Complex.conj_re, N, α, β]
        ring
      · simp only [Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.star_def,
          Complex.conj_im, hNim, N, α, β]
        ring
    rw [h3]
    refine RCLike.nonneg_iff.mpr ⟨?_, by simp only [RCLike.im_to_complex, Complex.ofReal_im]⟩
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    have hre' : Real.cos θ * N ≤ α.re := by
      have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hre)).2 v
      have hre1 : 0 ≤ (star v ⬝ᵥ ((P + Pᴴ - (2 * Real.cos θ) • (1 : CMatrix s)) *ᵥ v)).re :=
        (RCLike.nonneg_iff.mp hv).1
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_add, dotProduct_smul, Complex.real_smul, Complex.sub_re,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hre1
      have hP' : star v ⬝ᵥ (Pᴴ *ᵥ v) = star α := by
        rw [star_dotProduct_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.star_dotProduct]
      rw [hP'] at hre1
      simp only [Complex.star_def, Complex.conj_re, α] at hre1
      linarith
    have hcs := im_sq_add_re_sq_le_of_isHermitian_involution K hK hK2 (Pᴴ *ᵥ v) v
    have hu1 : star (Pᴴ *ᵥ v) ⬝ᵥ v = α := (star_dotProduct_mulVec P v v).symm
    have hu2 : (star (Pᴴ *ᵥ v) ⬝ᵥ (Pᴴ *ᵥ v)).re = N := by
      rw [star_dotProduct_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, hPP,
        Matrix.one_mulVec]
    rw [hu1, hu2] at hcs
    have hab : α.re ^ 2 + β.im ^ 2 ≤ N ^ 2 := by
      have hcs' : β.im ^ 2 + α.re ^ 2 ≤ N * N := hcs
      have hN2 : N * N = N ^ 2 := (sq N).symm
      rw [add_comm, ← hN2]
      exact hcs'
    have hN : 0 ≤ N := re_dotProduct_nonneg v
    have harc := arc_real hN hre' hab hθ hx hθx
    have hgoal : 2 * Real.cos x * α.re - 2 * Real.sin x * β.im - 2 * Real.cos (θ + x) * N =
        2 * (Real.cos x * α.re - Real.sin x * β.im - Real.cos (θ + x) * N) := by ring
    rw [hgoal]
    linarith

/-- One step of the arc bound for an arbitrary angle `x`. -/
private lemma re_ge_cos_mul_gate {s : Type} [Fintype s] [DecidableEq s]
    (P K : CMatrix s) (hP : P ∈ Matrix.unitaryGroup s ℂ) (hK : K.IsHermitian) (hK2 : K * K = 1)
    {θ x : ℝ} (hθ : 0 ≤ θ) (hθx : θ + |x| ≤ Real.pi)
    (hre : (2 * Real.cos θ) • (1 : CMatrix s) ≤ P + Pᴴ) :
    (2 * Real.cos (θ + |x|)) • (1 : CMatrix s) ≤
      P * ((Real.cos x : ℂ) • 1 + (Complex.I * (Real.sin x : ℂ)) • K) +
        (P * ((Real.cos x : ℂ) • 1 + (Complex.I * (Real.sin x : ℂ)) • K))ᴴ := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    rw [abs_of_nonneg hx] at hθx
    exact re_ge_cos_mul_gate_pos P K hP hK hK2 hθ hx hθx hre
  · have hK' : (-K).IsHermitian := by
      show (-K)ᴴ = -K
      rw [Matrix.conjTranspose_neg, hK.eq]
    have hK2' : (-K) * (-K) = 1 := by
      rw [neg_mul_neg, hK2]
    rw [abs_of_neg hx] at hθx ⊢
    have hstep := re_ge_cos_mul_gate_pos P (-K) hP hK' hK2' hθ (neg_pos.mpr hx).le (x := -x)
      (by simpa using hθx) hre
    have hgate : (Real.cos (-x) : ℂ) • (1 : CMatrix s) + (Complex.I * (Real.sin (-x) : ℂ)) • (-K) =
        (Real.cos x : ℂ) • 1 + (Complex.I * (Real.sin x : ℂ)) • K := by
      simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul, smul_neg, neg_neg]
    rwa [hgate] at hstep

/-- **Arc bound.** The Hermitian part of a product of rotation gates with
involution factors is at least `cos` of the total angle. -/
theorem gateProduct_re_ge_cos {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (gates : List (Gate a b))
    (hinv : ∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1)
    (hT : gateAngleSum gates ≤ Real.pi) :
    (2 * Real.cos (gateAngleSum gates)) • (1 : CMatrix (Prod a b)) ≤
      gateProduct gates + (gateProduct gates)ᴴ := by
  induction gates with
  | nil =>
      simp only [gateProduct, gateAngleSum, Real.cos_zero, mul_one, Matrix.conjTranspose_one]
      rw [Matrix.le_iff]
      have h0 : (1 : CMatrix (Prod a b)) + 1 - (2 : ℝ) • 1 = 0 := by
        rw [two_smul]
        abel
      rw [h0]
      exact Matrix.PosSemidef.zero
  | cons g gs ih =>
      have hg := hinv g List.mem_cons_self
      have hgs : ∀ g' ∈ gs, (g'.2.1).IsHermitian ∧ g'.2.1 * g'.2.1 = 1 ∧
          (g'.2.2).IsHermitian ∧ g'.2.2 * g'.2.2 = 1 :=
        fun g' hg' => hinv g' (List.mem_cons_of_mem g hg')
      have hTgs : gateAngleSum gs ≤ Real.pi := by
        simp only [gateAngleSum] at hT
        linarith [abs_nonneg g.1]
      have ih' := ih hgs hTgs
      have hP : gateProduct gs ∈ Matrix.unitaryGroup (Prod a b) ℂ :=
        gateProduct_mem_unitaryGroup gs hgs
      have hK : (Matrix.kronecker g.2.1 g.2.2).IsHermitian := by
        show (Matrix.kronecker g.2.1 g.2.2)ᴴ = Matrix.kronecker g.2.1 g.2.2
        simp only [Matrix.kronecker]
        rw [Matrix.conjTranspose_kronecker, hg.1.eq, hg.2.2.1.eq]
      have hK2 : Matrix.kronecker g.2.1 g.2.2 * Matrix.kronecker g.2.1 g.2.2 = 1 := by
        simp only [Matrix.kronecker]
        rw [← Matrix.mul_kronecker_mul, hg.2.1, hg.2.2.2, Matrix.one_kronecker_one]
      simp only [gateProduct, gateAngleSum]
      rw [add_comm |g.1| (gateAngleSum gs)]
      exact re_ge_cos_mul_gate (gateProduct gs) (Matrix.kronecker g.2.1 g.2.2) hP hK hK2
        (gateAngleSum_nonneg gs) (by rw [add_comm]; exact hT) ih'

/-- **Integrated arc bound.** For a gate list with involution factors and total
angle `T ≤ π`, conjugating a joint state with a reference by `𝕀 ⊗ G` changes it
by at most `4·sin(T/2)` in trace norm. -/
theorem traceNorm_conj_sub_le_four_sin_half {a b r : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r] (gates : List (Gate a b))
    (hinv : ∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1)
    (hT : gateAngleSum gates ≤ Real.pi) (τ : State (Prod r (Prod a b))) :
    traceNorm (τ.matrix - (Matrix.kronecker (1 : CMatrix r) (gateProduct gates)) * τ.matrix *
      (Matrix.kronecker (1 : CMatrix r) (gateProduct gates))ᴴ) ≤
      4 * Real.sin (gateAngleSum gates / 2) := by
  set G : CMatrix (Prod a b) := gateProduct gates
  set T : ℝ := gateAngleSum gates
  have hG : G ∈ Matrix.unitaryGroup (Prod a b) ℂ := gateProduct_mem_unitaryGroup gates hinv
  have hT0 : 0 ≤ T := gateAngleSum_nonneg gates
  rcases eq_or_lt_of_le hT0 with hT0' | hTpos
  · have hG1 : G = 1 := gateProduct_eq_one_of_gateAngleSum_eq_zero gates hT0'.symm
    have hk1 : Matrix.kronecker (1 : CMatrix r) (1 : CMatrix (Prod a b)) = 1 :=
      Matrix.one_kronecker_one
    rw [hT0'.symm, hG1, hk1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, sub_self,
      traceNorm_zero]
    simp
  · have hδ : 0 < 2 * Real.sin (T / 2) :=
      mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have harc : (2 * Real.cos T) • (1 : CMatrix (Prod a b)) ≤ G + Gᴴ :=
      gateProduct_re_ge_cos gates hinv hT
    have hGG : Gᴴ * G = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp hG
      rwa [Matrix.star_eq_conjTranspose] at h
    have hM : (1 - G)ᴴ * (1 - G) ≤ ((2 * Real.sin (T / 2)) ^ 2 : ℝ) • (1 : CMatrix (Prod a b)) := by
      have h1 : (1 - G)ᴴ * (1 - G) = (2 : ℝ) • (1 : CMatrix (Prod a b)) - (G + Gᴴ) := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
          Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, hGG, two_smul]
        abel
      have h2 : ((2 * Real.sin (T / 2)) ^ 2 : ℝ) • (1 : CMatrix (Prod a b)) =
          (2 : ℝ) • (1 : CMatrix (Prod a b)) - (2 * Real.cos T) • (1 : CMatrix (Prod a b)) := by
        rw [← sub_smul]
        congr 1
        have hcos : Real.cos T = Real.cos (T / 2) ^ 2 - Real.sin (T / 2) ^ 2 := by
          have h := Real.cos_two_mul' (T / 2)
          have hT2 : 2 * (T / 2) = T := by ring
          rwa [hT2] at h
        have htrig : Real.cos (T / 2) ^ 2 + Real.sin (T / 2) ^ 2 = 1 :=
          Real.cos_sq_add_sin_sq (T / 2)
        linarith
      rw [h1, h2]
      rw [Matrix.le_iff] at harc ⊢
      have hsub : (2 : ℝ) • (1 : CMatrix (Prod a b)) - (2 * Real.cos T) • (1 : CMatrix (Prod a b)) -
          ((2 : ℝ) • (1 : CMatrix (Prod a b)) - (G + Gᴴ)) =
          G + Gᴴ - (2 * Real.cos T) • (1 : CMatrix (Prod a b)) := by abel
      rw [hsub]
      exact harc
    have h1mem : (1 : CMatrix (Prod a b)) ∈ Matrix.unitaryGroup (Prod a b) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      simp
    have h := traceNorm_kronecker_conj_sub_le (1 : CMatrix (Prod a b)) G h1mem hG hδ hM τ
    have hk1 : Matrix.kronecker (1 : CMatrix r) (1 : CMatrix (Prod a b)) = 1 :=
      Matrix.one_kronecker_one
    rw [hk1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
    linarith

/-! ## The corner inequality -/

/-- The endpoint estimate `4·sin((1 + m0)/2) ≤ 2` of the corner inequality. It
replaces the design's use of `33/64 ≤ π/6` (which needs `Real.pi_gt_d2`) by the
half-angle formula together with `sin y ≤ y` and `cos y ≤ 1/√(y² + 1)`. -/
private lemma four_sin_half_one_add_m0_le_two :
    4 * Real.sin ((1 + m0) / 2) ≤ 2 := by
  have hsin : Real.sin ((1 + m0) / 2) = 2 * Real.sin (33 / 128) * Real.cos (33 / 128) := by
    have h := Real.sin_two_mul (33 / 128 : ℝ)
    have h2 : (2 : ℝ) * (33 / 128) = (1 + m0) / 2 := by norm_num [m0]
    rwa [h2] at h
  have h1 : Real.sin (33 / 128) ≤ 33 / 128 := Real.sin_le (by norm_num)
  have h2 : Real.cos (33 / 128) ≤ 1 / √((33 / 128 : ℝ) ^ 2 + 1) :=
    Real.cos_le_one_div_sqrt_sq_add_one (by linarith [Real.two_le_pi])
      (by linarith [Real.two_le_pi])
  have h3 : 0 ≤ Real.cos (33 / 128) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  have h4 : 4 * Real.sin ((1 + m0) / 2) ≤
      8 * (33 / 128 : ℝ) * (1 / √((33 / 128 : ℝ) ^ 2 + 1)) := by
    rw [hsin]
    have h5 : 2 * Real.sin (33 / 128) * Real.cos (33 / 128) ≤
        2 * (33 / 128 : ℝ) * (1 / √((33 / 128 : ℝ) ^ 2 + 1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 h3 (by norm_num)
    linarith
  have hS : (33 / 32 : ℝ) ≤ √((33 / 128 : ℝ) ^ 2 + 1) := Real.le_sqrt_of_sq_le (by norm_num)
  have hSpos : 0 < √((33 / 128 : ℝ) ^ 2 + 1) := Real.sqrt_pos.mpr (by norm_num)
  have h5 : 8 * (33 / 128 : ℝ) * (1 / √((33 / 128 : ℝ) ^ 2 + 1)) ≤ 2 := by
    rw [mul_one_div, div_le_iff₀ hSpos]
    linarith
  linarith

/-- `4·sin t ≤ 2^{2t − m0}` for `0 ≤ t ≤ (1 + m0)/2`: the function
`h(t) = 2^{2t − m0} − 4·sin t` is antitone on that interval and nonnegative at
its right endpoint. -/
private lemma corner_aux {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ (1 + m0) / 2) :
    4 * Real.sin t ≤ (2 : ℝ) ^ (2 * t - m0) := by
  let h : ℝ → ℝ := fun u => (2 : ℝ) ^ (2 * u - m0) - 4 * Real.sin u
  have hd : ∀ x : ℝ,
      HasDerivAt h (2 * Real.log 2 * (2 : ℝ) ^ (2 * x - m0) - 4 * Real.cos x) x := by
    intro x
    have hsub : HasDerivAt (fun u : ℝ => 2 * u - m0) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const m0
    have hexp' := (Real.hasDerivAt_exp (Real.log 2 * (2 * x - m0))).comp x
      (hsub.const_mul (Real.log 2))
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (Real.log 2 * (2 * u - m0)))
        (Real.exp (Real.log 2 * (2 * x - m0)) * (Real.log 2 * 2)) x := hexp'
    have h1 : HasDerivAt (fun u : ℝ => (2 : ℝ) ^ (2 * u - m0))
        ((2 : ℝ) ^ (2 * x - m0) * (Real.log 2 * 2)) x := by
      have hfun : (fun u : ℝ => (2 : ℝ) ^ (2 * u - m0)) =
          (fun u : ℝ => Real.exp (Real.log 2 * (2 * u - m0))) := by
        ext u
        exact Real.rpow_def_of_pos (x := 2) (by norm_num) (2 * u - m0)
      have hval : (2 : ℝ) ^ (2 * x - m0) = Real.exp (Real.log 2 * (2 * x - m0)) :=
        Real.rpow_def_of_pos (x := 2) (by norm_num) (2 * x - m0)
      rw [hfun, hval]
      exact hexp
    have h2 : HasDerivAt (fun u : ℝ => 4 * Real.sin u) (4 * Real.cos x) x :=
      (Real.hasDerivAt_sin x).const_mul 4
    have h3 := h1.sub h2
    convert h3 using 1
    ring
  have hcont : ContinuousOn h (Set.Icc 0 ((1 + m0) / 2)) :=
    fun x _ => (hd x).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Icc (0 : ℝ) ((1 + m0) / 2)), deriv h x ≤ 0 := by
    intro x hx
    rw [(hd x).deriv]
    rw [interior_Icc] at hx
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : x ≤ (1 + m0) / 2 := hx.2.le
    have hrpow : (2 : ℝ) ^ (2 * x - m0) ≤ 2 := by
      have hle : 2 * x - m0 ≤ 1 := by linarith
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
      rwa [Real.rpow_one] at h
    have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog7 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have hcos : 1 - ((1 + m0) / 2) ^ 2 / 2 ≤ Real.cos x := by
      have hsq : x ^ 2 ≤ ((1 + m0) / 2) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
      linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
    have h1 : 2 * Real.log 2 * (2 : ℝ) ^ (2 * x - m0) ≤ 4 * 0.7 := by
      have h := mul_le_mul_of_nonneg_left hrpow hlog0
      linarith
    have h2 : 4 * (1 - ((1 + m0) / 2) ^ 2 / 2) ≤ 4 * Real.cos x := by linarith
    have h3 : 4 * 0.7 - 4 * (1 - ((1 + m0) / 2) ^ 2 / 2) ≤ 0 := by norm_num [m0]
    linarith
  have hant : AntitoneOn h (Set.Icc 0 ((1 + m0) / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) hderiv
  have hle : h ((1 + m0) / 2) ≤ h t := hant ⟨ht0, ht⟩ ⟨by norm_num [m0], le_rfl⟩ ht
  have hend : 0 ≤ h ((1 + m0) / 2) := by
    have hr : (2 : ℝ) ^ (2 * ((1 + m0) / 2) - m0) = 2 := by
      have h1 : 2 * ((1 + m0) / 2) - m0 = 1 := by ring
      rw [h1, Real.rpow_one]
    dsimp only [h]
    rw [hr]
    linarith [four_sin_half_one_add_m0_le_two]
  dsimp only [h] at hle hend
  linarith

/-- **Corner inequality.** If `0 < δ < 2`, `0 ≤ T` and `T + log₂(1/δ) < m0`,
then `4·sin(T/2) ≤ δ`. -/
theorem identity_corner {δ T : ℝ} (hδ0 : 0 < δ) (hδ : δ < 2) (hT0 : 0 ≤ T)
    (hM : T + Real.logb 2 (1 / δ) < m0) : 4 * Real.sin (T / 2) ≤ δ := by
  rcases lt_or_ge δ 1 with hδ1 | hδ1
  · have hlog : 0 < Real.logb 2 (1 / δ) := Real.logb_pos (by norm_num) ((one_lt_div hδ0).mpr hδ1)
    have hT : T < m0 := by linarith
    have hsin : Real.sin (T / 2) ≤ T / 2 := Real.sin_le (by linarith)
    have hlog' : Real.logb 2 (1 / δ) < m0 := by linarith
    have h1 : 1 / δ < 16 := by
      have h2 : (1 / δ : ℝ) = (2 : ℝ) ^ Real.logb 2 (1 / δ) :=
        (Real.rpow_logb (b := 2) (by norm_num) (by norm_num) (by positivity)).symm
      rw [h2]
      have h3 : (2 : ℝ) ^ Real.logb 2 (1 / δ) < (2 : ℝ) ^ m0 :=
        Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hlog'
      have h4 : (2 : ℝ) ^ m0 < (2 : ℝ) ^ (4 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) (by norm_num [m0])
      have h5 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      linarith
    have h6 : 1 < 16 * δ := (div_lt_iff₀ hδ0).mp h1
    have hm : 2 * m0 = 1 / 16 := by norm_num [m0]
    linarith
  · have hlogδ : Real.logb 2 δ < 1 := by
      calc Real.logb 2 δ < Real.logb 2 2 := Real.logb_lt_logb (by norm_num) hδ0 hδ
        _ = 1 := Real.logb_self_eq_one (by norm_num)
    have hloginv : Real.logb 2 (1 / δ) = -Real.logb 2 δ := by
      rw [one_div, Real.logb_inv]
    have hT : T < m0 + Real.logb 2 δ := by linarith
    have ht : T / 2 ≤ (1 + m0) / 2 := by linarith
    have haux := corner_aux (by linarith) ht
    have hrpow : (2 : ℝ) ^ (2 * (T / 2) - m0) ≤ δ := by
      have hlt : 2 * (T / 2) - m0 < Real.logb 2 δ := by linarith
      have h1 : (2 : ℝ) ^ (2 * (T / 2) - m0) < (2 : ℝ) ^ Real.logb 2 δ :=
        Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hlt
      rw [Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hδ0] at h1
      exact h1.le
    linarith

/-! ## The identity protocol at the matrix level -/

private lemma channel_reindex_apply {s t : Type} [Fintype s] [DecidableEq s] [Fintype t]
    [DecidableEq t] (e : s ≃ t) (X : CMatrix s) (p q : t) :
    (Channel.reindex e).map X p q = X (e.symm p) (e.symm q) := by
  simp only [Channel.reindex, MatrixMap.ofReferenceIsometry_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ReferenceIsometry.ofEquiv_matrix_apply,
    Finset.sum_mul]
  rw [Finset.sum_eq_single (e.symm q)]
  · rw [Finset.sum_eq_single (e.symm p)]
    · simp
    · intro i _ hi
      have hpi : p ≠ e i := fun h => hi (by rw [h, e.symm_apply_apply])
      simp [hpi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    have hqj : q ≠ e j := fun h => hj (by rw [h, e.symm_apply_apply])
    simp [hqj]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma fqswAppendStateRight_map {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (τ : State β) (X : CMatrix α) :
    (fqswAppendStateRight (α := α) τ).map X = Matrix.kronecker X τ.matrix := by
  have hre : (Channel.reindex (fqswAppendRightUnitEquiv α)).map X =
      X.submatrix (fqswAppendRightUnitEquiv α).symm (fqswAppendRightUnitEquiv α).symm := by
    ext p q
    exact channel_reindex_apply _ X p q
  unfold fqswAppendStateRight
  change ((Channel.idChannel α).prod (Channel.prepare (fun _ : PUnit.{1} => τ))).map
      ((Channel.reindex (fqswAppendRightUnitEquiv α)).map X) = Matrix.kronecker X τ.matrix
  rw [hre]
  ext ⟨p, u⟩ ⟨q, v⟩
  change MatrixMap.kron (Channel.idChannel α).map
      (Channel.prepare (fun _ : PUnit.{1} => τ)).map
      (X.submatrix (fqswAppendRightUnitEquiv α).symm (fqswAppendRightUnitEquiv α).symm) (p, u)
      (q, v) = Matrix.kronecker X τ.matrix (p, u) (q, v)
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  change (∑ x : PUnit.{1}, X p q • τ.matrix) u v = Matrix.kronecker X τ.matrix (p, u) (q, v)
  simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker, Matrix.kroneckerMap_apply]

private lemma kron_partialTraceB_apply {a b ea eb : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    (Y : CMatrix (Prod (Prod a ea) (Prod b eb))) (x y : Prod a b) :
    MatrixMap.kron (MatrixMap.partialTraceB a ea) (MatrixMap.partialTraceB b eb) Y x y =
      ∑ u : ea, ∑ v : eb, Y ((x.1, u), (x.2, v)) ((y.1, u), (y.2, v)) := by
  have hid1 : (MatrixMap.partialTraceB a ea).comp (Channel.idChannel (Prod a ea)).map =
      MatrixMap.partialTraceB a ea := by
    ext X i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  have hid2 : (Channel.idChannel b).map.comp (MatrixMap.partialTraceB b eb) =
      MatrixMap.partialTraceB b eb := by
    ext X i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  calc MatrixMap.kron (MatrixMap.partialTraceB a ea) (MatrixMap.partialTraceB b eb) Y x y
      = MatrixMap.kron ((MatrixMap.partialTraceB a ea).comp (Channel.idChannel (Prod a ea)).map)
          ((Channel.idChannel b).map.comp (MatrixMap.partialTraceB b eb)) Y x y := by
        rw [hid1, hid2]
    _ = MatrixMap.kron (MatrixMap.partialTraceB a ea) (Channel.idChannel b).map
          (MatrixMap.kron (Channel.idChannel (Prod a ea)).map (MatrixMap.partialTraceB b eb) Y)
          x y :=
        congrFun (congrFun (MatrixMap.kron_comp_apply_general _ _ _ _ Y).symm x) y
    _ = (MatrixMap.partialTraceB a ea)
          (fun i i' => MatrixMap.kron (Channel.idChannel (Prod a ea)).map
            (MatrixMap.partialTraceB b eb) Y (i, x.2) (i', y.2)) x.1 y.1 :=
        MatrixMap.kron_idChannel_apply_slice _ _ _ _
    _ = ∑ u : ea, MatrixMap.kron (Channel.idChannel (Prod a ea)).map
          (MatrixMap.partialTraceB b eb) Y ((x.1, u), x.2) ((y.1, u), y.2) := rfl
    _ = ∑ u : ea, ∑ v : eb, Y ((x.1, u), (x.2, v)) ((y.1, u), (y.2, v)) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [MatrixMap.kron_idChannel_left_apply_slice]
        rfl

/-- The effective channel of `Operational.identityProtocol` is the identity
matrix map (the matrix-level form of `identityProtocol_effectiveChannel_applyState`). -/
private lemma identityProtocol_effectiveChannel_map {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (X : CMatrix (Prod a b)) :
    (effectiveChannel budget (identityProtocol (a := a) (b := b) budget)).map X = X := by
  ext x y
  change MatrixMap.kron (MatrixMap.partialTraceB a (BellHalf budget))
      (MatrixMap.partialTraceB b (BellHalf budget))
      ((appendBellResource (a := a) (b := b) budget).map X) x y = X x y
  rw [kron_partialTraceB_apply]
  have happ : (appendBellResource (a := a) (b := b) budget).map X =
      (Matrix.kronecker X (bellResource budget).matrix).submatrix
        (resourceInputEquiv a b (BellHalf budget)).symm
        (resourceInputEquiv a b (BellHalf budget)).symm := by
    unfold appendBellResource
    change (Channel.reindex (resourceInputEquiv a b (BellHalf budget))).map
        ((fqswAppendStateRight (bellResource budget)).map X) = _
    rw [fqswAppendStateRight_map]
    ext p q
    rw [channel_reindex_apply]
    rfl
  rw [happ]
  change (∑ u : BellHalf budget, ∑ v : BellHalf budget,
      (Matrix.kronecker X (bellResource budget).matrix)
        ((resourceInputEquiv a b (BellHalf budget)).symm ((x.1, u), (x.2, v)))
        ((resourceInputEquiv a b (BellHalf budget)).symm ((y.1, u), (y.2, v)))) = X x y
  change (∑ u : BellHalf budget, ∑ v : BellHalf budget,
      X x y * (bellResource budget).matrix (u, v) (u, v)) = X x y
  simp only [← Finset.mul_sum]
  change X x y * (∑ u : BellHalf budget, ∑ v : BellHalf budget,
      (bellResource budget).matrix (u, v) (u, v)) = X x y
  have htr : (∑ u : BellHalf budget, ∑ v : BellHalf budget,
      (bellResource budget).matrix (u, v) (u, v)) = (bellResource budget).matrix.trace :=
    (Fintype.sum_prod_type (fun uv : Prod (BellHalf budget) (BellHalf budget) =>
      (bellResource budget).matrix uv uv)).symm
  rw [htr, (bellResource budget).trace_eq_one, mul_one]

private lemma id_prod_identityProtocol_applyState_matrix {a b r : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r] (budget : ℕ)
    (τ : State (Prod r (Prod a b))) :
    (((Channel.idChannel r).prod
      (effectiveChannel budget (identityProtocol (a := a) (b := b) budget))).applyState τ).matrix =
      τ.matrix := by
  ext ⟨i, x⟩ ⟨j, y⟩
  change MatrixMap.kron (Channel.idChannel r).map
      (effectiveChannel budget (identityProtocol (a := a) (b := b) budget)).map τ.matrix
      (i, x) (j, y) = τ.matrix (i, x) (j, y)
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  exact congrFun (congrFun (identityProtocol_effectiveChannel_map budget
    (fun j' j'' => τ.matrix (i, j') (j, j''))) x) y

/-! ## The two small-angle cases of `hSim` -/

/-- The `δ ≥ 2` case, for every gate list and every budget. -/
theorem exists_hSim_of_two_le {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (gates : List (Gate a b))
    (hinv : ∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1)
    {δ : ℝ} (hδ : 2 ≤ δ) :
    ∃ (budget : ℕ) (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b),
      budget ≤ ⌈C3 * (gateAngleSum gates + Real.logb 2 (1 / δ))⌉₊ ∧ P.maxBellCost ≤ budget ∧
      ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (Prod r (Prod a b))),
        traceNorm ((((Channel.idChannel r).prod (effectiveChannel budget P)).applyState τ).matrix -
          Matrix.kronecker (1 : CMatrix r) (gateProduct gates) * τ.matrix *
            (Matrix.kronecker (1 : CMatrix r) (gateProduct gates))ᴴ) ≤ δ := by
  refine ⟨⌈C3 * (gateAngleSum gates + Real.logb 2 (1 / δ))⌉₊, identityProtocol (a := a) (b := b) _,
    le_rfl, ?_, ?_⟩
  · simp [identityProtocol, MultiRoundLOCC.maxBellCost]
  · intro r _ _ τ
    rw [id_prod_identityProtocol_applyState_matrix]
    have hG : gateProduct gates ∈ Matrix.unitaryGroup (Prod a b) ℂ :=
      gateProduct_mem_unitaryGroup gates hinv
    have h1mem : (1 : CMatrix r) ∈ Matrix.unitaryGroup r ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      simp
    have hUG : Matrix.kronecker (1 : CMatrix r) (gateProduct gates) ∈
        Matrix.unitaryGroup (Prod r (Prod a b)) ℂ := by
      simpa [Matrix.kronecker] using Matrix.kronecker_mem_unitary h1mem hG
    have hdist := State.traceNormDistance_le_two τ
      ((unitaryChannel (Matrix.kronecker (1 : CMatrix r) (gateProduct gates)) hUG).applyState τ)
    have hmat : ((unitaryChannel (Matrix.kronecker (1 : CMatrix r) (gateProduct gates)) hUG).applyState
        τ).matrix = Matrix.kronecker (1 : CMatrix r) (gateProduct gates) * τ.matrix *
          (Matrix.kronecker (1 : CMatrix r) (gateProduct gates))ᴴ := by
      change (unitaryChannel _ hUG).map τ.matrix = _
      rw [unitaryChannel_map]
    change traceNorm (τ.matrix -
        ((unitaryChannel (Matrix.kronecker (1 : CMatrix r) (gateProduct gates)) hUG).applyState
          τ).matrix) ≤ 2 at hdist
    rw [hmat] at hdist
    linarith

/-- The `0 < δ < 2`, `M < m0` case. -/
theorem exists_hSim_of_small_M {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (gates : List (Gate a b))
    (hinv : ∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 2)
    (hM : gateAngleSum gates + Real.logb 2 (1 / δ) < m0) :
    ∃ (budget : ℕ) (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b),
      budget ≤ ⌈C3 * (gateAngleSum gates + Real.logb 2 (1 / δ))⌉₊ ∧ P.maxBellCost ≤ budget ∧
      ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (Prod r (Prod a b))),
        traceNorm ((((Channel.idChannel r).prod (effectiveChannel budget P)).applyState τ).matrix -
          Matrix.kronecker (1 : CMatrix r) (gateProduct gates) * τ.matrix *
            (Matrix.kronecker (1 : CMatrix r) (gateProduct gates))ᴴ) ≤ δ := by
  refine ⟨⌈C3 * (gateAngleSum gates + Real.logb 2 (1 / δ))⌉₊, identityProtocol (a := a) (b := b) _,
    le_rfl, ?_, ?_⟩
  · simp [identityProtocol, MultiRoundLOCC.maxBellCost]
  · intro r _ _ τ
    rw [id_prod_identityProtocol_applyState_matrix]
    have hT0 : 0 ≤ gateAngleSum gates := gateAngleSum_nonneg gates
    have hloginv : Real.logb 2 (1 / δ) = -Real.logb 2 δ := by
      rw [one_div, Real.logb_inv]
    have hlogδ : Real.logb 2 δ < 1 := by
      calc Real.logb 2 δ < Real.logb 2 2 := Real.logb_lt_logb (by norm_num) hδ0 hδ
        _ = 1 := Real.logb_self_eq_one (by norm_num)
    have hm : m0 = 1 / 32 := rfl
    have hTpi : gateAngleSum gates ≤ Real.pi := by linarith [Real.two_le_pi]
    have h := traceNorm_conj_sub_le_four_sin_half gates hinv hTpi τ
    have hcorner := identity_corner hδ0 hδ hT0 hM
    linarith

end

end Decoupling.LOCC.SignCorrectionIdentity
