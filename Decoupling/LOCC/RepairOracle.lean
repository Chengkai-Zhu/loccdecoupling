import Decoupling.LOCC.RepairOracleRoute
import Decoupling.LOCC.RepairOracleBudget
import Decoupling.LOCC.RepairOraclePhase

/-! A coherent phase query with a physical Bell cap. The address qudit is
held by Alice at the input and output. Its idle branch is the identity. -/
open QIT Matrix
open scoped Kronecker
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n : ℕ} {P : CMatrix (a × b)}

def repairOracleMatrix (hn : 0 < n) (P : CMatrix (a × b)) :
    CMatrix ((Option (Fin n) × TensorPower a n) × TensorPower b n) :=
  (repairOraclePhaseLift n (TensorPower a (n-1)) P ⊗ₖ
    (1 : CMatrix (TensorPower b (n-1)))).submatrix
    (repairOracleRoute a b hn) (repairOracleRoute a b hn)

theorem repairOracleMatrix_unitary (hn : 0 < n) (hP : P.IsHermitian) (hi : P * P = P) :
    repairOracleMatrix hn P ∈ Matrix.unitaryGroup _ ℂ :=
  oraclePortUnitary (repairOracleRoute a b hn)
    (repairOraclePhaseLift_mem_unitaryGroup n (TensorPower a (n-1)) hP hi)

theorem repairOracle_realizable (hn : 0 < n) (hP : P.IsHermitian) (hi : P * P = P) :
    BellRealizable (repairOracleBudget b n)
      (unitaryChannel (repairOracleMatrix hn P) (repairOracleMatrix_unitary hn hP hi)) :=
  (repairOracleRoute_link a b hn).run
    (repairOraclePhaseLift_mem_unitaryGroup n (TensorPower a (n-1)) hP hi)

omit [Fintype a] [Fintype b]

theorem repairOracleMatrix_apply (hn : 0 < n) (P : CMatrix (a × b))
    (i j : Option (Fin n)) (u u' : TensorPower a n) (v v' : TensorPower b n) :
    repairOracleMatrix hn P ((i,u),v) ((j,u'),v') =
      repairOraclePhase n P
        (i,(repairOraclePick a (repairOracleSite hn i) u).2,
          (repairOraclePick b (repairOracleSite hn i) v).2)
        (j,(repairOraclePick a (repairOracleSite hn j) u').2,
          (repairOraclePick b (repairOracleSite hn j) v').2) *
      (1 : CMatrix (TensorPower a (n-1)))
        (repairOraclePick a (repairOracleSite hn i) u).1
        (repairOraclePick a (repairOracleSite hn j) u').1 *
      (1 : CMatrix (TensorPower b (n-1)))
        (repairOraclePick b (repairOracleSite hn i) v).1
        (repairOraclePick b (repairOracleSite hn j) v').1 := rfl

theorem repairOracleMatrix_off (hn : 0 < n) (P : CMatrix (a × b))
    {i j : Option (Fin n)} (hne : i ≠ j)
    (u u' : TensorPower a n) (v v' : TensorPower b n) :
    repairOracleMatrix hn P ((i,u),v) ((j,u'),v') = 0 := by
  simp only [repairOracleMatrix_apply, repairOraclePhase_apply, hne, ite_false, zero_mul]

private theorem oracleIndicators (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C]
    [Decidable D] :
    (if B ∧ D then (1 : ℂ) else 0) * (if A then 1 else 0) * (if C then 1 else 0) =
      (if (A ∧ B) ∧ C ∧ D then 1 else 0) := by
  by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;> by_cases hd : D <;> simp [*]

theorem repairOracleMatrix_none (hn : 0 < n) (P : CMatrix (a × b))
    (u u' : TensorPower a n) (v v' : TensorPower b n) :
    repairOracleMatrix hn P ((none,u),v) ((none,u'),v') =
      (1 : CMatrix (TensorPower a n × TensorPower b n)) (u,v) (u',v') := by
  simp only [repairOracleMatrix_apply, repairOraclePhase_apply, ite_true]
  have he {z : Type} (x y : TensorPower z n) :
      x = y ↔ (repairOraclePick z (repairOracleSite hn none) x).1 =
          (repairOraclePick z (repairOracleSite hn none) y).1 ∧
        (repairOraclePick z (repairOracleSite hn none) x).2 =
          (repairOraclePick z (repairOracleSite hn none) y).2 := by
    rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
  simp only [Matrix.one_apply, Prod.mk.injEq, he u u', he v v']
  exact oracleIndicators _ _ _ _

theorem repairOracleMatrix_some (hn : 0 < n) (P : CMatrix (a × b))
    (i : Fin n) (u u' : TensorPower a n) (v v' : TensorPower b n) :
    repairOracleMatrix hn P ((some i,u),v) ((some i,u'),v') =
      (1 - (2 : ℂ) • P) (tensorPowerEquiv n u i, tensorPowerEquiv n v i)
        (tensorPowerEquiv n u' i, tensorPowerEquiv n v' i) *
      (1 : CMatrix (TensorPower a (n-1))) (repairOraclePick a i u).1 (repairOraclePick a i u').1 *
      (1 : CMatrix (TensorPower b (n-1))) (repairOraclePick b i v).1 (repairOraclePick b i v').1 := by
  simp only [repairOracleMatrix_apply, repairOraclePhase_apply, repairOraclePick_snd,
    ite_true, reduceCtorEq, ite_false]
  rfl

end
end Decoupling.LOCC
