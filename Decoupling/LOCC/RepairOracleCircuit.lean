import Decoupling.LOCC.RepairOracleAction
import Decoupling.LOCC.RepairOracleSign
import Decoupling.LOCC.RepairGrover

/-! Compilation of an address circuit. One physical unitary works on all
patterns simultaneously, with coherences between patterns preserved. -/
open QIT Matrix
open scoped Kronecker
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n : ℕ} {P : CMatrix (a × b)}

def repairMarked (x : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ x i = 1)

theorem repairOracle_action (hn : 0 < n) (hi : P * P = P) (x : Fin n → Fin 2) :
    OracleAction (repairOracleMatrix hn (1-P)) (repairPattern P x)
      (RepairGrover.oracle (repairMarked x)) := by
  intro i j
  by_cases h : i = j
  · subst j
    rw [RepairGrover.oracle, Matrix.diagonal_apply_eq]
    cases i with
    | none =>
      have h : oracleBlock (repairOracleMatrix hn (1-P)) none none = 1 := by
        ext ⟨u,v⟩ ⟨w,z⟩
        exact repairOracleMatrix_none hn _ _ _ _ _
      rw [h, Matrix.one_mul, RepairGrover.sign, one_smul]
    | some i =>
      have h : oracleBlock (repairOracleMatrix hn (1-P)) (some i) (some i) =
          repairSiteOperator (1-P) i := by
        ext ⟨u,v⟩ ⟨w,z⟩
        exact repairOracleMatrix_site hn _ _ _ _ _ _
      rw [h, repairSiteOperator_sign P hi, RepairGrover.sign]
      simp [repairMarked]
  · have hz : oracleBlock (repairOracleMatrix hn (1-P)) i j = 0 := by
      ext ⟨u,v⟩ ⟨w,z⟩
      exact repairOracleMatrix_off hn _ h _ _ _ _
    rw [hz, Matrix.zero_mul, RepairGrover.oracle, Matrix.diagonal_apply_ne _ h, zero_smul]

/-- The set of marked positions is never supplied as classical input. -/
theorem RepairGrover.Uses.physical {q : ℕ} {F : Finset (Fin n) → CMatrix (Option (Fin n))}
    (h : RepairGrover.Uses q F) (hn : 0 < n) (hp : P.IsHermitian) (hi : P * P = P) :
    ∃ (M : CMatrix ((Option (Fin n) × TensorPower a n) × TensorPower b n))
      (hu : M ∈ Matrix.unitaryGroup _ ℂ),
      BellRealizable (q * repairOracleBudget b n) (unitaryChannel M hu) ∧
      ∀ x, OracleAction M (repairPattern P x) (F (repairMarked x)) := by
  induction h with
  | localGate U hu =>
    obtain ⟨hU,hr⟩ := oracleLocal_realizable (TensorPower a n) (TensorPower b n) hu
    exact ⟨_,hU,by simpa only [zero_mul] using hr, fun _ ↦ oracleLocal_action _ _⟩
  | query =>
    have hp' : (1-P).IsHermitian := isHermitian_one.sub hp
    have hi' : (1-P)*(1-P) = 1-P := by
      rw [mul_sub, Matrix.mul_one, sub_mul, Matrix.one_mul, hi, sub_self, sub_zero]
    exact ⟨_,repairOracleMatrix_unitary hn hp' hi',
      by simpa only [one_mul] using repairOracle_realizable hn hp' hi',
      fun x ↦ repairOracle_action hn hi x⟩
  | product _ _ ih₁ ih₂ =>
    obtain ⟨M,hM,hm,h₁⟩ := ih₁
    obtain ⟨N,hN,hn',h₂⟩ := ih₂
    refine ⟨M*N,mul_mem hM hN,?_,fun x ↦ (h₁ x).mul (h₂ x)⟩
    rw [Nat.add_mul]
    exact oracleUnitary_mul hm hn'

end
end Decoupling.LOCC
