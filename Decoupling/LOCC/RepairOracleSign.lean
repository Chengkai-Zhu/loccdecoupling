import Decoupling.LOCC.RepairOracleSiteTensor
import Decoupling.LOCC.RepairPattern

/-! # The exact sign of one phase query on a pattern sector

The test uses the complementary projection. It changes the sign precisely
when the selected letter belongs to that complementary sector.
-/

open QIT Matrix
namespace Decoupling.LOCC
noncomputable section
open RepairRankCut
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem repairSiteOperator_sign (P : CMatrix (a × b)) (hi : P * P = P) {n : ℕ}
    (x : Fin n → Fin 2) (i : Fin n) :
    repairSiteOperator (1 - P) i * repairPattern P x =
      (if x i = 1 then (-1 : ℂ) else 1) • repairPattern P x := by
  let s : ℂ := if x i = 1 then -1 else 1
  let F := fun j ↦ if x j = 1 then 1 - P else P
  have h (j : Fin n) : (if j = i then 1 - (2 : ℂ) • (1 - P) else 1) * F j =
      (if j = i then s else 1) • F j := by
    by_cases hj : j = i
    · subst j
      simp only [ite_true, F, s, sub_mul, one_mul, Matrix.smul_mul]
      split
      · rw [mul_sub, mul_one, hi, sub_self, sub_zero]
        module
      · rw [hi, sub_self, smul_zero, sub_zero, one_smul]
    · simp [hj]
  unfold repairSiteOperator
  change _ * tensor F = s • tensor F
  rw [pattern_tensor_mul]
  simp_rw [h]
  ext u v
  simp only [tensor, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  simp

end
end Decoupling.LOCC
