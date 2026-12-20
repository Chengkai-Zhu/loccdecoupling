import Decoupling.Converse.FixedTolerances
import QIT.States.PosSqrtOrder

/-!
# Positive contractions realizing exact operator domination

For `0 ≤ B ≤ A`, the positive filter `G` can be chosen with `G A G = B`.
We first use the square-root formula for a positive definite upper bound,
then take a compact limit to allow singular inputs.
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open QIT Matrix Filter

namespace Decoupling.Converse

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem sandwich_mono {A B : CMatrix X} (hle : A ≤ B) {S : CMatrix X}
    (hS : S.IsHermitian) : S * A * S ≤ S * B * S := by
  have h := (Matrix.le_iff.mp hle).mul_mul_conjTranspose_same S
  rw [hS.eq, Matrix.mul_sub, Matrix.sub_mul] at h
  exact Matrix.le_iff.mpr h

private theorem positive_filter_of_posDef {A B : CMatrix X} (hA : A.PosDef)
    (hB : 0 ≤ B) (hle : B ≤ A) : ∃ G : CMatrix X, 0 ≤ G ∧ G ≤ 1 ∧ G * A * G = B := by
  let S := psdSqrt A
  have hS : S.PosSemidef := psdSqrt_pos _
  have hSS : S * S = A := psdSqrt_mul_self_of_posSemidef hA.posSemidef
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_of_mul_isUnit_left (x := S) (y := S) (by rw [hSS]; exact hA.isUnit))
  have hi := Matrix.nonsing_inv_mul S hdet
  have hi' := Matrix.mul_nonsing_inv S hdet
  let D := psdSqrt (S * B * S)
  have hSB : (S * B * S).PosSemidef := by
    simpa only [hS.isHermitian.eq] using
      (Matrix.nonneg_iff_posSemidef.mp hB).mul_mul_conjTranspose_same S
  have hDD : D * D = S * B * S := psdSqrt_mul_self_of_posSemidef hSB
  have hD : D ≤ A := by
    have ht : S * B * S ≤ A ^ 2 := by
      refine (sandwich_mono hle hS.isHermitian).trans_eq ?_
      rw [sq, ← hSS]
      simp only [Matrix.mul_assoc]
    refine (psdSqrt_le_psdSqrt_of_le ht).trans_eq ?_
    exact CFC.sqrt_sq A hA.posSemidef.nonneg
  have hinv : S⁻¹ * A * S⁻¹ = 1 := by
    rw [← hSS, ← Matrix.mul_assoc, hi, Matrix.one_mul, hi']
  refine ⟨S⁻¹ * D * S⁻¹, ?_, (sandwich_mono hD hS.inv.isHermitian).trans_eq hinv, ?_⟩
  · have h := (psdSqrt_pos (S * B * S)).mul_mul_conjTranspose_same S⁻¹
    rw [hS.inv.isHermitian.eq] at h
    exact h.nonneg
  · calc
      _ = S⁻¹ * D * (S⁻¹ * A * S⁻¹) * D * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B := by
        rw [hinv, Matrix.mul_one, Matrix.mul_assoc _ D D, hDD, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, hi, Matrix.one_mul, Matrix.mul_assoc, hi', Matrix.mul_one]

/-- An exact positive contraction from `A` to `B`, including singular operators. -/
theorem exists_positive_filter {A B : CMatrix X} (hB : 0 ≤ B) (hle : B ≤ A) :
    ∃ G : CMatrix X, 0 ≤ G ∧ G ≤ 1 ∧ G * A * G = B := by
  have hA := Matrix.nonneg_iff_posSemidef.mp (hB.trans hle)
  have hK : IsCompact (Set.Icc (0 : CMatrix X) 1) := by
    refine Metric.isCompact_of_isClosed_isBounded isClosed_Icc ?_
    rw [isBounded_iff_forall_norm_le]
    exact ⟨‖(1 : CMatrix X)‖, fun T hT ↦ CStarAlgebra.norm_le_norm_of_le_of_nonneg hT.2 hT.1⟩
  let D := (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : CMatrix X) 1) ∩
    {p : ℝ × CMatrix X | p.2 * (p.1 • (1 : CMatrix X) + A) * p.2 = B}
  have hclosed : IsClosed (Prod.fst '' D) := by
    refine ((isCompact_Icc.prod hK).inter_right ?_).image continuous_fst |>.isClosed
    exact isClosed_eq ((continuous_snd.matrix_mul
      ((continuous_fst.smul continuous_const).add continuous_const)).matrix_mul continuous_snd)
      continuous_const
  have hz : (0 : ℝ) ∈ Prod.fst '' D := by
    refine hclosed.mem_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0 : ℝ)) tendsto_id) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht'
    have ht0 : 0 < t := ht
    have ht1 : t < 1 := ht'
    have hpos : (t • (1 : CMatrix X) + A).PosDef :=
      (Matrix.PosDef.one.smul ht0).add_posSemidef hA
    have hle' : B ≤ t • (1 : CMatrix X) + A :=
      hle.trans (le_add_of_nonneg_left (smul_nonneg ht0.le zero_le_one))
    obtain ⟨G, hG, hG1, heq⟩ := positive_filter_of_posDef hpos hB hle'
    exact ⟨(t, G), ⟨⟨⟨ht0.le, ht1.le⟩, hG, hG1⟩, heq⟩, rfl⟩
  obtain ⟨⟨t, G⟩, ⟨⟨_, hG⟩, heq⟩, ht⟩ := hz
  change t = 0 at ht
  refine ⟨G, hG.1, hG.2, ?_⟩
  simpa only [Set.mem_ofPred_eq, ht, zero_smul, zero_add] using heq

/-- A filter that cuts the original state down to a prescribed positive upper
bound loses at most the trace of the positive defect. -/
theorem exists_filter_of_positive_defect (α : State X) (B : CMatrix X) (hB : 0 ≤ B) :
    ∃ G : CMatrix X, 0 ≤ G ∧ G ≤ 1 ∧ G * α.matrix * G ≤ B ∧
      1 - ((α.matrix - B)⁺).trace.re ≤ payoff α (G * G) := by
  let H := α.matrix - B
  let A := B + H⁺
  have hH : H.IsHermitian :=
    α.pos.isHermitian.sub (Matrix.nonneg_iff_posSemidef.mp hB).isHermitian
  have hBA : B ≤ A := le_add_of_nonneg_right (posPart_posSemidef H).nonneg
  have hα : α.matrix ≤ A := by
    refine sub_le_iff_le_add'.mp ?_
    change H ≤ H⁺
    exact (CFC.posPart_sub_negPart H hH.isSelfAdjoint).symm.trans_le
      (sub_le_self _ (negPart_posSemidef H).nonneg)
  obtain ⟨G, hG, hG1, heq⟩ := exists_positive_filter hB hBA
  have hGH := (Matrix.nonneg_iff_posSemidef.mp hG).isHermitian
  refine ⟨G, hG, hG1, (sandwich_mono hα hGH).trans_eq heq, ?_⟩
  have hGG : G * G ≤ 1 := by
    have h := sandwich_mono hG1 (psdSqrt_isHermitian G)
    have hs := psdSqrt_mul_self_of_posSemidef (Matrix.nonneg_iff_posSemidef.mp hG)
    have he : psdSqrt G * G * psdSqrt G = G * G := by
      calc
        _ = psdSqrt G * (psdSqrt G * psdSqrt G) * psdSqrt G := by rw [hs]
        _ = _ := by rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, hs]
    rw [he, Matrix.mul_one, hs] at h
    exact h.trans hG1
  have h := trace_mul_posSemidef_re_nonneg (Matrix.le_iff.mp hα) (Matrix.le_iff.mp hGG)
  have ht : (A * (G * G)).trace = B.trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, heq]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, ht] at h
  change 1 - (H⁺).trace.re ≤ (α.matrix * (G * G)).trace.re
  unfold A at h
  rw [Matrix.trace_add, Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.add_re,
    α.trace_re_eq_one] at h
  linarith

end

end Decoupling.Converse
