import Decoupling.LOCC.RepairOracle
import Decoupling.LOCC.RepairRankCut

/-! # The selected address block as a tensor product over sites -/

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [DecidableEq a] [DecidableEq b] {n : ℕ}

/-- Apply the reflection at site i and the identity elsewhere. -/
def repairSiteOperator (P : CMatrix (a × b)) {n : ℕ} (i : Fin n) :
    CMatrix (TensorPower a n × TensorPower b n) :=
  RepairRankCut.tensor (fun j : Fin n ↦ if j = i then 1 - (2 : ℂ) • P else 1)

private theorem rest_delta (i : Fin n) (x y : TensorPower a n) :
    (1 : CMatrix (TensorPower a (n-1))) (repairOraclePick a i x).1 (repairOraclePick a i y).1 =
      ∏ j : Fin (n-1), (1 : CMatrix a) (tensorPowerEquiv n x (repairOracleRest i j))
        (tensorPowerEquiv n y (repairOracleRest i j)) := by
  rw [Matrix.one_apply]
  split
  · rename_i h
    refine (Finset.prod_eq_one fun j _ ↦ ?_).symm
    rw [(repairOraclePick_fst_eq_iff i x y).mp h _ (repairOracleRest_ne i j),
      Matrix.one_apply_eq]
  · rename_i h
    rw [repairOraclePick_fst_eq_iff] at h
    push Not at h
    obtain ⟨j,hj,hne⟩ := h
    obtain ⟨k,rfl⟩ := repairOracleRest_exists hj
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    exact Matrix.one_apply_ne hne

theorem repairOracleMatrix_site (hn : 0 < n) (P : CMatrix (a × b))
    (i : Fin n) (u u' : TensorPower a n) (v v' : TensorPower b n) :
    repairOracleMatrix hn P ((some i,u),v) ((some i,u'),v') =
      repairSiteOperator P i (u,v) (u',v') := by
  rw [repairOracleMatrix_some, repairSiteOperator, RepairRankCut.tensor,
    repairOracleRest_prod _ i, ite_eq_left rfl, mul_assoc, rest_delta, rest_delta,
    ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [ite_eq_right (repairOracleRest_ne i j)]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

end
end Decoupling.LOCC
