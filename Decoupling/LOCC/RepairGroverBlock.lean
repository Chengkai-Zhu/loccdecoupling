import Decoupling.LOCC.RepairGroverGeometry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Padding a block for exact search

The initial vector depends on the block size B and the guess t, never on
the unknown marked set. One extra unmarked basis letter absorbs the
probability left over after fixing the exact rotation angle.
-/

open QIT Matrix

namespace Decoupling.LOCC.RepairGrover
noncomputable section

/-- Number of phase queries in one forward search. -/
def iterations (B t : ℕ) : ℕ := ⌈Real.sqrt ((B : ℝ) / t)⌉₊

/-- One forward search, a verification query, and the inverse search. -/
def phaseCost (B t : ℕ) : ℕ := 2 * iterations B t + 1

def angle (B t : ℕ) : ℝ := Real.pi / (4 * iterations B t + 2)

def amplitude (B t : ℕ) : ℝ := Real.sin (angle B t) / Real.sqrt t

variable {B t : ℕ}

private theorem sqrt_ge (ht : 0 < t) (hB : t ≤ B) :
    1 ≤ Real.sqrt ((B : ℝ) / t) := by
  rw [Real.one_le_sqrt, one_le_div (by positivity : (0 : ℝ) < t)]
  exact_mod_cast hB

theorem phaseCost_le (ht : 0 < t) (hB : t ≤ B) :
    (phaseCost B t : ℝ) ≤ 5 * Real.sqrt ((B : ℝ) / t) := by
  unfold phaseCost iterations
  push_cast
  linarith [sqrt_ge ht hB, Nat.ceil_lt_add_one
    (by positivity : 0 ≤ Real.sqrt ((B : ℝ) / t))]

theorem angle_exact (B t : ℕ) : (2 * (iterations B t : ℝ) + 1) * angle B t = Real.pi / 2 := by
  unfold angle
  field_simp
  ring

private theorem angle_lt (ht : 0 < t) (hB : t ≤ B) : angle B t < Real.pi / 2 := by
  have hk : 1 ≤ (iterations B t : ℝ) := (sqrt_ge ht hB).trans (Nat.le_ceil _)
  exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)

theorem angle_cos_ne (ht : 0 < t) (hB : t ≤ B) : Real.cos (angle B t) ≠ 0 := by
  apply (Real.cos_pos_of_mem_Ioo ⟨?_, angle_lt ht hB⟩).ne'
  exact lt_trans (by have := Real.pi_pos; linarith) (show 0 < angle B t by unfold angle; positivity)

theorem amplitude_mass_le (ht : 0 < t) (hB : t ≤ B) :
    (B : ℝ) * amplitude B t ^ 2 ≤ 1 := by
  let x := Real.sqrt ((B : ℝ) / t)
  have hx : 1 ≤ x := sqrt_ge ht hB
  have hy : x ≤ (iterations B t : ℝ) := Nat.le_ceil _
  have ha : 0 ≤ angle B t := by unfold angle; positivity
  have hz : 0 ≤ Real.sin (angle B t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha ((angle_lt ht hB).le.trans
      (by have := Real.pi_pos; linarith))
  have hstep : x * Real.sin (angle B t) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (Real.sin_le ha) (by linarith : 0 ≤ x)).trans
    rw [angle, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four]
  have he : (B : ℝ) * amplitude B t ^ 2 = (x * Real.sin (angle B t))^2 := by
    rw [amplitude, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    unfold x
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [he]
  exact pow_le_one₀ (mul_nonneg (by linarith) hz) hstep

variable (α : Type) [Fintype α] [DecidableEq α]

/-- The null letter is always unmarked. -/
def initialAmp (t : ℕ) : Option α → ℂ
  | none => Real.sqrt (1 - (Fintype.card α : ℝ) * amplitude (Fintype.card α) t ^ 2)
  | some _ => amplitude (Fintype.card α) t

omit [DecidableEq α] in
private theorem initial_norm (ht : 0 < t) (hB : t ≤ Fintype.card α) :
    (rankOneMatrix (initialAmp α t)).trace = 1 := by
  rw [rankOneMatrix_trace, dotProduct, Fintype.sum_option]
  simp only [initialAmp, Complex.star_def, Complex.conj_ofReal, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  let a := amplitude (Fintype.card α) t
  have h : Real.sqrt (1 - (Fintype.card α : ℝ) * a^2) *
      Real.sqrt (1 - (Fintype.card α : ℝ) * a^2) + (Fintype.card α : ℝ) * (a * a) = 1 := by
    rw [Real.mul_self_sqrt (sub_nonneg.mpr (amplitude_mass_le ht hB))]
    ring
  exact_mod_cast h

/-- Initial query state for the fixed positive guess t. -/
def initial (t : ℕ) (ht : 0 < t) (hB : t ≤ Fintype.card α) : PureVector (Option α) :=
  ⟨initialAmp α t, initial_norm α ht hB⟩

variable {α}

/-- The target vector when the guess t is correct. -/
def markedAmp (S : Finset α) (t : ℕ) : Option α → ℂ
  | none => 0
  | some i => if i ∈ S then (Real.sqrt t : ℂ)⁻¹ else 0

/-- Phase oracle for a subset of the real block positions. -/
def sign (S : Finset α) : Option α → ℂ
  | none => 1
  | some i => if i ∈ S then -1 else 1

def oracle (S : Finset α) : CMatrix (Option α) := Matrix.diagonal (sign S)

omit [Fintype α] in
theorem oracle_adjoint (S : Finset α) : (oracle S)ᴴ = oracle S := by
  rw [oracle, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  cases i with
  | none => simp [sign]
  | some i => by_cases h : i ∈ S <;> simp [sign,h]

theorem oracle_unitary (S : Finset α) : oracle S ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, oracle_adjoint, oracle,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  cases i with
  | none => simp [sign]
  | some i => by_cases h : i ∈ S <;> simp [sign,h]

omit [Fintype α] in
theorem oracle_empty : oracle (∅ : Finset α) = 1 := by
  rw [oracle, ← Matrix.diagonal_one]
  congr 1
  funext i
  cases i <;> simp [sign]

theorem oracle_marked (S : Finset α) (t : ℕ) :
    oracle S *ᵥ markedAmp S t = -markedAmp S t := by
  funext i
  rw [oracle, Matrix.mulVec_diagonal]
  cases i with
  | none => simp [sign,markedAmp]
  | some i => by_cases h : i ∈ S <;> simp [sign,markedAmp,h]

theorem oracle_initial (S : Finset α) (ht : 0 < t) (hB : t ≤ Fintype.card α) :
    oracle S *ᵥ (initial α t ht hB).amp =
      (initial α t ht hB).amp -
      (2 * (Real.sin (angle (Fintype.card α) t) : ℂ)) • markedAmp S t := by
  funext i
  rw [oracle, Matrix.mulVec_diagonal]
  cases i with
  | none => simp [initial,initialAmp,markedAmp,sign]
  | some i =>
    by_cases h : i ∈ S <;>
      simp [initial,initialAmp,markedAmp,sign,h,amplitude,div_eq_mul_inv]
    ring

theorem initial_overlap (S : Finset α) (ht : 0 < t) (hB : t ≤ Fintype.card α)
    (hs : S.card = t) :
    star (initial α t ht hB).amp ⬝ᵥ markedAmp S t = Real.sin (angle (Fintype.card α) t) := by
  rw [dotProduct, Fintype.sum_option]
  simp only [initial, initialAmp, markedAmp, Pi.star_apply, mul_zero, zero_add,
    Complex.star_def, Complex.conj_ofReal, mul_ite, ← Finset.sum_filter]
  rw [show Finset.univ.filter (fun i ↦ i ∈ S) = S by ext; simp, Finset.sum_const, hs,
    nsmul_eq_mul]
  have he : (Real.sqrt t : ℂ)^2 = (t : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (t:ℝ))
  rw [amplitude, Complex.ofReal_div, ← he]
  have hn : (Real.sqrt t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

end
end Decoupling.LOCC.RepairGrover
