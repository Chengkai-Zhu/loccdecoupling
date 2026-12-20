import Decoupling.LOCC.RepairRankTensor
import Decoupling.LOCC.RepairPattern
import Decoupling.LOCC.ReliabilityConvexEstimate

/-!
# Exponential approximation of each pattern projector

Each cheap local approximation can be used both for the positive and
negative outcome. The expensive differences occur at at most j sites
in the truncation. The approximating operator is independent of the
state to which the pattern is applied.
-/

open QIT Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ENNReal Topology

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private theorem word_rank_exponent (L j e d : ℕ) :
    2^(L*j) * (2^(e+1))^(L*j) * (2^(2*d))^j =
      (2 : ℕ)^((e+2)*(L*j)+2*d*j) := by
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

private theorem word_norm_error (L j : ℕ) (hL : 1 ≤ L) :
    2^(L*j) * ((1/8 : ℝ)^L)^(j+1) ≤ (1/4 : ℝ)^(L*j) := by
  rw [← pow_mul]
  have h : L*j < L*(j+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hL
  calc
    _ ≤ 2^(L*j) * (1/8 : ℝ)^(L*j) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le)
        (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

/-- A simultaneous choice of an accuracy and a rank budget for an arbitrary
binary pattern, with no restriction on its Hamming weight. -/
theorem repairPattern_approx {L j e d : ℕ} (hL : 1 ≤ L) (P R : CMatrix (a × b))
    (hr : 0 ≤ R) (hr1 : R ≤ 1) (he : ‖P-R‖ ≤ (1/8:ℝ)^L)
    (hop : OpRankLE R (2^e)) (hd : Fintype.card a ≤ 2^d) (x : Fin (L*j) → Fin 2) :
    ∃ T : CMatrix (TensorPower a (L*j) × TensorPower b (L*j)),
      OpRankLE T (2^((e+2)*(L*j)+2*d*j)) ∧
      ‖repairPattern P x - T‖ ≤ (1/4:ℝ)^(L*j) := by
  let A := fun i ↦ if x i = 1 then 1-P else P
  let B := fun i ↦ if x i = 1 then 1-R else R
  have hb (i : Fin (L*j)) : ‖B i‖ ≤ 1 := by
    unfold B
    split
    · exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.mpr hr1)).mpr
        (sub_le_self _ hr)
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ hr).mpr hr1
  have herr (i : Fin (L*j)) : ‖A i - B i‖ ≤ (1/8:ℝ)^L := by
    unfold A B
    split
    · rw [sub_sub_sub_cancel_left, norm_sub_rev]
      exact he
    exact he
  have hbr (i : Fin (L*j)) : OpRankLE (B i) (2^(e+1)) := by
    unfold B
    split
    · apply ((OpRankLE.one a b).sub hop).mono
      rw [pow_succ]
      have h : 1 ≤ 2^e := Nat.one_le_two_pow
      omega
    exact hop.mono (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hdr (i : Fin (L*j)) : OpRankLE (A i - B i) (2^(2*d)) := by
    apply (OpRankLE.card_sq _).mono
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hd _
  refine ⟨RepairRankCut.cut A B j, ?_, ?_⟩
  · rw [← word_rank_exponent]
    exact OpRankLE.cut A B j hbr hdr Nat.one_le_two_pow Nat.one_le_two_pow
  exact (RepairRankCut.cut_error A B j (by positivity : (0 : ℝ) ≤ (1/8)^L)
    (pow_le_one₀ (by norm_num) (by norm_num)) hb herr).trans (word_norm_error L j hL)

/-- Every rate strictly above the operational cost yields a nearby state
of low Schmidt number at every sufficiently large block length. -/
theorem repairRank_eventually (ρ : State (a × b)) {u ε : ℝ}
    (hu : (entanglementCost ρ).toReal < u) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ s : ℕ, (s:ℝ) ≤ u*m ∧
      ∃ τ : State (TensorPower a m × TensorPower b m), schmidtNumber τ ≤ 2^s ∧
        traceNorm (τ.matrix - (ρ.tensorPowerBipartite m).matrix) ≤ ε := by
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg.trans hu.le
  obtain ⟨s, P, he, hb⟩ := achievablePrepRate_of_lt_entanglementCost ρ
    ((ENNReal.lt_ofReal_iff_toReal_lt (reliabilityECFinite ρ)).mpr hu)
  filter_upwards [he.eventually (Iio_mem_nhds hε), hb] with m hm hb'
  obtain ⟨τ, hτ, herr⟩ := preparationError_rank_witness (ρ.tensorPowerBipartite m) (s m) (P m)
  refine ⟨s m, ?_, τ, hτ, (herr.trans_lt hm).le⟩
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hu0] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)) hb'

end
end Decoupling.LOCC
