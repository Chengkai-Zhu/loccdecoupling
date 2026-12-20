import Decoupling.LOCC.RepairIID
import Decoupling.LOCC.RepairRankBlock
import QIT.OneShot.GentleMeasurement
import QIT.Util.SDP.HermitianPSDTraceDuality

/-!
# Gentle restriction to good pattern labels

On the prescribed IID input a physical continuation need only agree with
ideal readout after projection onto the good subspace. The gentle measurement
bound handles coherence between good and bad labels. The ideal contribution
of the omitted labels has trace norm bounded by their total probability.
-/

open QIT Matrix
open scoped ComplexOrder MatrixOrder

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {n : ℕ}

def repairGoodProjection (P : CMatrix (a × b)) (s : Finset (Fin n → Fin 2)) :
    CMatrix (TensorPower a n × TensorPower b n) :=
  ∑ x ∈ s, repairPattern P x

theorem repairPattern_mul_of_ne (P : CMatrix (a × b)) (hi : P * P = P)
    {x y : Fin n → Fin 2} (hne : x ≠ y) :
    repairPattern P x * repairPattern P y = 0 := by
  obtain ⟨i,hxy⟩ := Function.ne_iff.mp hne
  unfold repairPattern
  rw [pattern_tensor_mul]
  have hz : (if x i = 1 then 1-P else P) * (if y i = 1 then 1-P else P) = 0 := by
    split <;> split
    · omega
    · rw [sub_mul, one_mul, hi, sub_self]
    · rw [mul_sub, mul_one, hi, sub_self]
    · omega
  ext u v
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  exact congrFun (congrFun hz (tensorPowerEquiv n u.1 i, tensorPowerEquiv n u.2 i))
    (tensorPowerEquiv n v.1 i, tensorPowerEquiv n v.2 i)

omit [Fintype a] [Fintype b] in
theorem repairGoodProjection_star (P : CMatrix (a × b)) (hp : P.IsHermitian)
    (s : Finset (Fin n → Fin 2)) :
    star (repairGoodProjection P s) = repairGoodProjection P s := by
  simp only [repairGoodProjection, star_sum, repairPattern_star P hp]

theorem repairPattern_mul_good (P : CMatrix (a × b)) (hi : P * P = P)
    (s : Finset (Fin n → Fin 2)) {x : Fin n → Fin 2} (hx : x ∈ s) :
    repairPattern P x * repairGoodProjection P s = repairPattern P x := by
  rw [repairGoodProjection, Finset.mul_sum, Finset.sum_eq_single_of_mem x hx,
    repairPattern_idempotent P hi]
  exact fun _ _ hne ↦ repairPattern_mul_of_ne P hi hne.symm

theorem repairGoodProjection_idempotent (P : CMatrix (a × b)) (hi : P * P = P)
    (s : Finset (Fin n → Fin 2)) :
    repairGoodProjection P s * repairGoodProjection P s = repairGoodProjection P s := by
  unfold repairGoodProjection
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ hx ↦ repairPattern_mul_good P hi s hx

theorem repairGoodProjection_pos (P : CMatrix (a × b)) (hp : P.IsHermitian)
    (hi : P * P = P) (s : Finset (Fin n → Fin 2)) :
    (repairGoodProjection P s).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (repairGoodProjection P s)
  rwa [← Matrix.star_eq_conjTranspose, repairGoodProjection_star P hp,
    repairGoodProjection_idempotent P hi] at h

theorem repairGoodProjection_trace (P : CMatrix (a × b)) (s : Finset (Fin n → Fin 2))
    (Z : CMatrix (TensorPower a n × TensorPower b n)) :
    (repairGoodProjection P s * Z).trace.re = ∑ x ∈ s, (repairPattern P x * Z).trace.re := by
  rw [repairGoodProjection, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

omit [DecidableEq a] [DecidableEq b] in
private theorem tensor_trace (A : Fin n → CMatrix (a × b)) :
    (RepairRankCut.tensor A).trace = ∏ i, (A i).trace := by
  change (∑ j, RepairRankCut.tensor A j j) = ∏ i, ∑ z, A i z z
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (RepairRankCut.siteEquiv a b n) _ _ fun _ ↦ rfl

/-- The diagonal pattern probabilities factor even if the input has
coherence between the two single-site subspaces. -/
theorem repairPattern_trace_iid (P : CMatrix (a × b)) (hp : P.IsHermitian)
    (ω : State (a × b)) (x : Fin n → Fin 2) :
    (repairPattern P x * (ω.tensorPowerBipartite n).matrix).trace.re =
      ∏ i, if x i = 1 then ((1-P)*ω.matrix).trace.re else (P*ω.matrix).trace.re := by
  have hR (M : CMatrix (a × b)) (hM : M.IsHermitian) :
      (M * ω.matrix).trace = (((M * ω.matrix).trace.re : ℝ) : ℂ) :=
    Complex.ext rfl (trace_mul_isHermitian_im_eq_zero hM ω.pos.isHermitian)
  rw [repairPattern, ← RepairRankCut.tensor_state, pattern_tensor_mul, tensor_trace]
  conv_rhs => rw [← Complex.ofReal_re (∏ i, if x i = 1 then
    ((1-P)*ω.matrix).trace.re else (P*ω.matrix).trace.re), Complex.ofReal_prod]
  apply congrArg Complex.re
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split
  · exact hR _ (Matrix.isHermitian_one.sub hp)
  · exact hR _ hp

theorem repairGoodProjection_univ (P : CMatrix (a × b)) (hp : P.IsHermitian)
    (hi : P * P = P) (n : ℕ) : repairGoodProjection P (Finset.univ : Finset (Fin n → Fin 2)) = 1 := by
  simpa only [repairGoodProjection, repairPattern_star P hp, repairPattern_idempotent P hi]
    using repairPattern_complete P hp hi n

theorem iidContinuation_omitted (P : CMatrix (a × b)) (hp : P.IsHermitian)
    (hi : P * P = P) (ω : State (a × b)) (s : Finset (Fin n → Fin 2))
    (F : (Fin n → Fin 2) → Channel
      (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n)) :
    traceNorm (iidContinuation P ω n F - ∑ x ∈ s, (F x).map
      (repairPattern P x * (ω.tensorPowerBipartite n).matrix * repairPattern P x)) ≤
      1 - (repairGoodProjection P s * (ω.tensorPowerBipartite n).matrix).trace.re := by
  let ρ := ω.tensorPowerBipartite n
  let T (x : Fin n → Fin 2) := (F x).map (repairPattern P x * ρ.matrix * repairPattern P x)
  have htrace (x : Fin n → Fin 2) : traceNorm (T x) ≤ (repairPattern P x * ρ.matrix).trace.re := by
    have h := ρ.pos.mul_mul_conjTranspose_same (repairPattern P x)
    rw [← Matrix.star_eq_conjTranspose, repairPattern_star P hp] at h
    refine (traceNorm_channel_map_le (F x) _).trans ?_
    rw [traceNorm_posSemidef_eq_trace_re _ h, Matrix.trace_mul_comm (_ * _) _,
      ← Matrix.mul_assoc, repairPattern_idempotent P hi]
  have ht : (∑ x : Fin n → Fin 2, (repairPattern P x * ρ.matrix).trace.re) = 1 := by
    rw [← repairGoodProjection_trace, repairGoodProjection_univ P hp hi,
      one_mul, ρ.trace_eq_one, Complex.one_re]
  change traceNorm ((∑ x, T x) - ∑ x ∈ s, T x) ≤ 1 - (repairGoodProjection P s * ρ.matrix).trace.re
  rw [← Finset.sum_sdiff_eq_sub (Finset.subset_univ s), repairGoodProjection_trace]
  refine (traceNorm_sum_le_sum_traceNorm _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ ↦ htrace x).trans ?_
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ s), ht]

/-- Pointwise error estimate for an arbitrary channel agreeing after projection.
The input may contain coherent cross terms between distinct pattern labels. -/
theorem iidContinuation_gentle (P : CMatrix (a × b)) (hp : P.IsHermitian)
    (hi : P * P = P) (ω : State (a × b)) (s : Finset (Fin n → Fin 2)) {δ : ℝ}
    (hmass : 1 - δ ≤ (repairGoodProjection P s * (ω.tensorPowerBipartite n).matrix).trace.re)
    (F : (Fin n → Fin 2) → Channel
      (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n))
    (G : Channel (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n))
    (he : G.map (repairGoodProjection P s * (ω.tensorPowerBipartite n).matrix *
      repairGoodProjection P s) = ∑ x ∈ s, (F x).map
        (repairPattern P x * (ω.tensorPowerBipartite n).matrix * repairPattern P x)) :
    traceNorm (G.map (ω.tensorPowerBipartite n).matrix - iidContinuation P ω n F) ≤
      2 * Real.sqrt δ + δ := by
  let ρ := ω.tensorPowerBipartite n
  let Q := repairGoodProjection P s
  have hd : 1 - (Q * ρ.matrix).trace.re ≤ δ := sub_le_comm.mp hmass
  have hg : traceNorm (G.map (Q * ρ.matrix * Q) - G.map ρ.matrix) ≤ 2 * Real.sqrt δ := by
    rw [← map_sub]
    refine (traceNorm_channel_map_le G _).trans ?_
    exact (gentle_projector Q (repairGoodProjection_pos P hp hi s)
      (repairGoodProjection_idempotent P hi s) ρ).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (by norm_num))
  have ht : traceNorm (iidContinuation P ω n F - G.map (Q * ρ.matrix * Q)) ≤ δ := by
    rw [he]
    exact (iidContinuation_omitted P hp hi ω s F).trans hd
  have hsum := (traceNorm_add_le _ _).trans (add_le_add hg ht)
  rw [add_comm (G.map _ - _), sub_add_sub_cancel, ← traceNorm_neg, neg_sub] at hsum
  exact hsum

/-- An implementation on a high-probability label subspace suffices for
prescribed-input readout at the same Bell budget. -/
theorem iidReadoutAt_of_good (P : CMatrix (a × b)) (hp : P.IsHermitian)
    (hi : P * P = P) (ω : State (a × b)) (n B : ℕ) (s : Finset (Fin n → Fin 2))
    {δ : ℝ}
    (hmass : 1 - δ ≤ (repairGoodProjection P s * (ω.tensorPowerBipartite n).matrix).trace.re)
    (h : ∀ (k : ℕ) (F : (Fin n → Fin 2) → Channel
          (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n)),
      (∀ x, BellRealizable k (F x)) →
        ∃ G : Channel (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n),
          BellRealizable (B+k) G ∧
          G.map (repairGoodProjection P s * (ω.tensorPowerBipartite n).matrix *
            repairGoodProjection P s) =
          ∑ x ∈ s, (F x).map
            (repairPattern P x * (ω.tensorPowerBipartite n).matrix * repairPattern P x)) :
    IIDReadoutAt P ω n B (2 * Real.sqrt δ + δ) := by
  intro k F hF
  obtain ⟨G,hG,he⟩ := h k F hF
  exact ⟨G,hG,iidContinuation_gentle P hp hi ω s hmass F G he⟩

end
end Decoupling.LOCC
