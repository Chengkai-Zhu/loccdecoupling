import Decoupling.Achievability.DirectionCounts
import Decoupling.Representation.FiniteDecoder
import Decoupling.Achievability.Assembly

/-!
# Error of the finite decoder at the directional tail rate

The decoder is fixed before the reference. The retained-state extension
enters only through its prescribed marginal and its failure probability.
-/

open QIT QIT.TensorPower Matrix Decoupling.LOCC Decoupling.Representation
open scoped ComplexOrder MatrixOrder

namespace Decoupling.Achievability
noncomputable section

variable {s h r n : ℕ} {D : Mat r} {C : PolarControl r} {p : ℝ}
  {R Z : Type} [Fintype R] [DecidableEq R] [Fintype Z] [DecidableEq Z]

/-- Slower of the two exponents after taking the square root of the cut mass. -/
def decoderRate (p : ℝ) : ℝ := min (p^3 / 4096) (p / 32)

theorem decoderRate_pos (hp : 0 < p) : 0 < decoderRate p :=
  lt_min (by positivity) (by positivity)

/-- Bound the sum of the decoder and cutoff errors using the same exponent. -/
theorem finite_error_rate (F : FiniteControl r n s D C p) (hn : 1 ≤ n) (hp : 0 < p)
    {q A : ℝ} (hA : 0 ≤ A) (hq : q ≤ A * directionRate p h n) :
    2*q + 4*Real.sqrt (F.cutMass h) ≤
      (2*A + 4*Real.sqrt ((2 : ℝ)^(r*r-1))) *
        Real.exp (-decoderRate p * (h : ℝ)^2 / n) := by
  let u := Real.exp (-decoderRate p * (h : ℝ)^2 / n)
  have h1 : directionRate p h n ≤ u := by
    unfold directionRate
    apply Real.exp_le_exp.mpr
    rw [show -(p^3 * (h : ℝ)^2 / (4096 * n)) = -(p^3/4096) * (h : ℝ)^2 / n by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _)) (by positivity)
  have h2 : Real.sqrt (F.cutMass h) ≤ Real.sqrt ((2 : ℝ)^(r*r-1)) * u := by
    apply (Real.sqrt_le_sqrt (F.cutMass_le hn hp h)).trans
    rw [Real.sqrt_mul (by positivity), ← Real.exp_half]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.mpr
    rw [show -(p * (h : ℝ)^2 / (16 * n)) / 2 = -(p/32) * (h : ℝ)^2 / n by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sq_nonneg _)) (by positivity)
  rw [add_mul, mul_assoc, mul_assoc]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left h1 hA)) (by norm_num))
    (mul_le_mul_of_nonneg_left h2 (by norm_num))

/-- The reference is moved to the left to match the physical protocol
convention. Only the estimate on the actual occupied projection is needed. -/
theorem finiteDecoder_reference_rate (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (hD : D.PosSemidef) (ht : (D * D).trace = 1) (hp : 0 < p)
    (F : FiniteControl r (s+h) s D C p)
    (E : Matrix Z (Word r (s+h)) ℂ) (hE : Eᴴ * E = 1) (τ : State Z)
    (ω : State (Word r s × R)) (hω : ω.marginalA.matrix = tensorPowMatrixPi (D * D) s)
    {A : ℝ} (hA : 0 ≤ A)
    (hq : occupiedFailure h D C ω ≤ A * directionRate p h (s+h)) :
    let L := Channel.reindex (Equiv.prodComm Z R)
    traceNorm (L.map (((finiteDecoder F E hE τ).prod (Channel.idChannel R)).map
        (finiteOutput (cutControl (s+h) h F.x) F.g ω)) -
      Matrix.kronecker ω.marginalB.matrix (E * tensorPowMatrixPi (D * D) (s+h) * Eᴴ)) ≤
      (2*A + 4*Real.sqrt ((2 : ℝ)^(r*r-1))) *
        Real.exp (-decoderRate p * (h : ℝ)^2 / ((s+h : ℕ) : ℝ)) := by
  let L := Channel.reindex (Equiv.prodComm Z R)
  have he (X : CMatrix Z) : Matrix.kronecker ω.marginalB.matrix X =
      L.map (Matrix.kronecker X ω.marginalB.matrix) := by
    ext i j
    unfold L
    rw [reindex_map_apply]
    exact mul_comm _ _
  dsimp only
  rw [he, ← map_sub]
  exact (traceNorm_channel_map_le' _ _).trans
    ((finiteDecoder_cut_error_le hr hh hs hD ht F E hE τ ω hω).trans
      (finite_error_rate F (by omega) hp hA hq))

end
end Decoupling.Achievability
