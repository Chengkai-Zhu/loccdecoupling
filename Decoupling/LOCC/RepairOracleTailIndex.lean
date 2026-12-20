import Decoupling.LOCC.RepairOracleTail
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Interpolating the repair schedule to arbitrary lengths

For a positive input length M, take the largest layer whose block length
squared is at most M. A leftover partial block has negligible relative size,
and the accumulated failure bound goes to zero even after multiplication by M.
-/
open Filter
open scoped Topology

namespace Decoupling.LOCC
noncomputable section

def repairTailIndex (L M : ℕ) : ℕ :=
  Nat.findGreatest (fun j ↦ repairTailQ L j ^ 2 ≤ M) M

theorem repairTailQ_ge {L : ℕ} (hL : 0 < L) (j : ℕ) : j+1 ≤ repairTailQ L j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [repairTailQ_succ]
    exact (show j+1+1 ≤ (j+1)*2 by omega).trans
      (Nat.mul_le_mul ih (repairTailB_ge_two hL j))

theorem repairTailIndex_le (L : ℕ) {M : ℕ} (hM : 0 < M) :
    repairTailQ L (repairTailIndex L M) ^ 2 ≤ M :=
  Nat.findGreatest_spec (P := fun j ↦ repairTailQ L j ^ 2 ≤ M)
    (Nat.zero_le M) (by simpa using (show 1 ≤ M from hM))

theorem repairTailIndex_spec {L M : ℕ} (hL : 0 < L) (hM : 0 < M) :
    repairTailQ L (repairTailIndex L M) ^ 2 ≤ M ∧
      M < repairTailQ L (repairTailIndex L M + 1) ^ 2 := by
  refine ⟨repairTailIndex_le L hM, lt_of_not_ge (fun h ↦ ?_)⟩
  let j := repairTailIndex L M + 1
  have hj : j ≤ M := (Nat.le_succ j).trans ((repairTailQ_ge hL j).trans
    ((Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) _).trans h))
  have : j ≤ repairTailIndex L M := Nat.le_findGreatest
    (P := fun k ↦ repairTailQ L k ^ 2 ≤ M) hj h
  exact Nat.not_succ_le_self _ this

theorem repairTailIndex_tendsto (L : ℕ) : Tendsto (repairTailIndex L) atTop atTop := by
  refine tendsto_atTop.2 fun j ↦ ?_
  filter_upwards [eventually_ge_atTop j, eventually_ge_atTop (repairTailQ L j ^ 2)] with M hj hq
  exact Nat.le_findGreatest (P := fun k ↦ repairTailQ L k ^ 2 ≤ M) hj hq

theorem repairTailIndex_mul_tendsto {L : ℕ} (hL : 0 < L) {p : ℝ} (hp : 0 ≤ p)
    (ht : Tendsto (fun j ↦ (repairTailQ L (j+1) : ℝ)^2 * repairTailP L p j) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦ (M : ℝ) * repairTailP L p (repairTailIndex L M)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun M ↦
    mul_nonneg (Nat.cast_nonneg _) (repairTailP_nonneg L hp _))
    ?_ (ht.comp (repairTailIndex_tendsto L))
  filter_upwards [eventually_gt_atTop 0] with M hM
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (repairTailIndex_spec hL hM).2.le)
    (repairTailP_nonneg L hp _)

theorem repairTailIndex_div_tendsto (L : ℕ) :
    Tendsto (fun M : ℕ ↦ (repairTailQ L (repairTailIndex L M) : ℝ) / M) atTop (𝓝 0) := by
  have ht : Tendsto (fun M : ℕ ↦ (Real.sqrt M)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hq : (repairTailQ L (repairTailIndex L M) : ℝ) ≤ Real.sqrt M :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast repairTailIndex_le L hM)
  refine (div_le_div_of_nonneg_right hq hm.le).trans_eq ?_
  rw [← one_div, div_eq_div_iff hm.ne' (Real.sqrt_pos.mpr hm).ne', Real.mul_self_sqrt hm.le,
    one_mul]

/-- The discarded remainder, measured in original copies, is sublinear. -/
theorem repairTailIndex_mod_tendsto (L : ℕ) :
    Tendsto (fun M : ℕ ↦ ((M % repairTailQ L (repairTailIndex L M) : ℕ) : ℝ) / M)
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ by positivity) (fun M ↦ div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.mod_lt M (repairTailQ_pos L _)).le) (Nat.cast_nonneg _))
    (repairTailIndex_div_tendsto L)

end
end Decoupling.LOCC
