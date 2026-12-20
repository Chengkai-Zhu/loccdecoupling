import Decoupling.Converse.LocalizationOperator
import Decoupling.Converse.ProjectionGap

/-!
# Iterated domination of the Chebyshev filter

A single comparison channel controls the cost of applying the shifted average
to a purification. The recurrence then requires only one application of that
channel per degree. All comparisons are in the Loewner order.
-/

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.Converse.LocalizationPolynomial
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Operator approximation to the joint range of commuting projectors. -/
theorem op_close_intersection {n k : ℕ} (hn : 1 ≤ n) (p : Fin n → CMatrix X)
    (hh : ∀ i, (p i).IsHermitian) (hi : ∀ i, p i * p i = p i)
    (hc : ∀ i j, Commute (p i) (p j)) {ε : ℝ}
    (hf : 1 ≤ f k (1 + 1 / (n : ℝ))) (hε : 1 ≤ ε * f k (1 + 1 / (n : ℝ))) :
    ‖(f k (1 + 1 / (n : ℝ)))⁻¹ • op (projectionAverage p + (n : ℝ)⁻¹ • (1 : CMatrix X)) k -
      projectionIntersection p hc‖ ≤ ε := by
  obtain ⟨hp, hu, hid, _⟩ := projection_average_gap hn p hh hi hc
  obtain ⟨B, hb, hbu, hbp, hpb, he⟩ := projection_average_split hn p hh hi hc
  exact normalized_op_close hp hu hid hb hbu hbp hpb (by rwa [one_div]) hf hε

/-- Domination is required for a single application and for the idle branch. -/
def StepBound (Φ : Channel X Y) (Ψ : Channel Y Y) (A : CMatrix X) (R : ℝ) : Prop :=
  ∀ Z : CMatrix X, 0 ≤ Z →
    Φ.map (A * Z * Aᴴ) ≤ R • Ψ.map (Φ.map Z) ∧ Φ.map Z ≤ R • Ψ.map (Φ.map Z)

/-- Composition of the comparison channel. -/
def repeated (Ψ : Channel Y Y) : ℕ → Channel Y Y
  | 0 => Channel.idChannel Y
  | k + 1 => Ψ.comp (repeated Ψ k)

private theorem monoMap (Φ : Channel X Y) {M N : CMatrix X} (h : M ≤ N) :
    Φ.map M ≤ Φ.map N := by
  rw [Matrix.le_iff, ← map_sub]
  exact MatrixMap.isCompletelyPositive_mapsPositive Φ.map Φ.completelyPositive _
    (Matrix.le_iff.mp h)

omit [DecidableEq X] in
private theorem gram_step (A B D Z : CMatrix X) (hz : 0 ≤ Z) :
    ((2 : ℝ) • (A * B) - D) * Z * ((2 : ℝ) • (A * B) - D)ᴴ ≤
      (8 : ℝ) • (A * (B * Z * Bᴴ) * Aᴴ) + (2 : ℝ) • (D * Z * Dᴴ) := by
  have h := ((Matrix.nonneg_iff_posSemidef.mp hz).mul_mul_conjTranspose_same
    ((2 : ℝ) • (A * B) + D)).nonneg
  rw [← sub_nonneg]
  convert h using 1
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    star_trivial, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  module

private theorem advance {Φ : Channel X Y} {Ψ : Channel Y Y} {Z A : CMatrix X} {R L : ℝ}
    (hs : StepBound Φ Ψ A R) (hr : 0 ≤ R) (hz : 0 ≤ Z) {σ : State Y}
    (h : Φ.map Z ≤ L • σ.matrix) :
    Φ.map (A * Z * Aᴴ) ≤ (R * L) • (Ψ.applyState σ).matrix ∧
      Φ.map Z ≤ (R * L) • (Ψ.applyState σ).matrix := by
  have hle := smul_le_smul_of_nonneg_left (monoMap Ψ h) hr
  rw [LinearMap.map_smul_of_tower, smul_smul] at hle
  exact ⟨(hs Z hz).1.trans hle, (hs Z hz).2.trans hle⟩

/-- Each additional degree costs a factor of at most `10 R`. -/
theorem op_domination {Φ : Channel X Y} {Ψ : Channel Y Y} {A : CMatrix X} {R : ℝ}
    (hs : StepBound Φ Ψ A R) (hr : 1 ≤ R) (σ : State X) (k : ℕ) :
    Φ.map (op A k * σ.matrix * (op A k)ᴴ) ≤
      ((10 * R)^k) • ((repeated Ψ k).applyState (Φ.applyState σ)).matrix := by
  have hr0 := zero_le_one.trans hr
  let S (j : ℕ) := (repeated Ψ j).applyState (Φ.applyState σ)
  let Z (j : ℕ) := op A j * σ.matrix * (op A j)ᴴ
  have hz (j : ℕ) : 0 ≤ Z j := (σ.pos.mul_mul_conjTranspose_same _).nonneg
  have he (j : ℕ) : S (j+1) = Ψ.applyState (S j) := Channel.applyState_comp _ _ _
  change Φ.map (Z k) ≤ ((10*R)^k) • (S k).matrix
  induction k using Nat.twoStepInduction with
  | zero =>
    simp only [Z, op, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, S, repeated,
      State.idChannel_applyState, pow_zero, one_smul]
    exact le_rfl
  | one =>
    have h := (hs σ.matrix σ.pos.nonneg).1
    have hS : S 1 = Ψ.applyState (Φ.applyState σ) := by
      rw [he]
      simp only [S, repeated, State.idChannel_applyState]
    rw [hS, pow_one]
    exact h.trans (smul_le_smul_of_nonneg_right (by linarith : R ≤ 10 * R)
      (Ψ.applyState (Φ.applyState σ)).pos.nonneg)
  | more j ih ih' =>
    have h₁ := (advance hs hr0 (hz (j+1)) ih').1
    have h₂ := (advance hs hr0 (hz j) ih).2
    rw [← he] at h₁ h₂
    have h₃ := (advance hs hr0 (hz j) h₂).2
    rw [← he] at h₃
    apply (monoMap Φ (gram_step A (op A (j+1)) (op A j) σ.matrix σ.pos.nonneg)).trans
    rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
    apply (add_le_add (smul_le_smul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 8))
      (smul_le_smul_of_nonneg_left h₃ (by norm_num : (0 : ℝ) ≤ 2))).trans
    rw [smul_smul, smul_smul, ← add_smul]
    apply smul_le_smul_of_nonneg_right _ (S (j+2)).pos.nonneg
    rw [pow_succ, pow_succ, pow_succ]
    nlinarith [show 0 ≤ R^2 * (10 * R)^j by positivity]

end
end Decoupling.Converse.LocalizationPolynomial
