import Decoupling.LOCC.GateSimulation

/-!
# A phase query with an idle address

After the selected pair has been routed to one laboratory the address is
unchanged. The idle address acts trivially and every active address reflects
the selected pair in the kernel of the tested projection.
-/

open QIT Matrix
namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {P : CMatrix (a × b)}

def repairOraclePhase (n : ℕ) (P : CMatrix (a × b)) :
    CMatrix (Option (Fin n) × a × b) :=
  Matrix.of fun i j ↦ if i.1 = j.1 then
    (if i.1 = none then (1 : CMatrix (a × b)) else 1 - (2 : ℂ) • P) i.2 j.2 else 0

omit [Fintype a] [Fintype b] in
theorem repairOraclePhase_apply (n : ℕ) (P : CMatrix (a × b)) (i j : Option (Fin n))
    (u v : a × b) :
    repairOraclePhase n P (i,u) (j,v) =
      if i = j then (if i = none then (1 : CMatrix (a × b)) else 1 - (2 : ℂ) • P) u v
      else 0 := rfl

omit [Fintype a] [Fintype b] in
theorem repairOraclePhase_hermitian (n : ℕ) (hP : P.IsHermitian) :
    (repairOraclePhase n P).IsHermitian := by
  ext ⟨i,u⟩ ⟨j,v⟩
  rw [Matrix.conjTranspose_apply, repairOraclePhase_apply, repairOraclePhase_apply]
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    split
    · exact congrFun (congrFun (Matrix.conjTranspose_one (n := a × b) (α := ℂ)) u) v
    · have hh : (1 - (2 : ℂ) • P)ᴴ = 1 - (2 : ℂ) • P := by
        simp [Matrix.conjTranspose_smul, hP.eq]
      exact congrFun (congrFun hh u) v
  · simp [h, Ne.symm h]

theorem repairOraclePhase_sq (n : ℕ) (hi : P * P = P) :
    repairOraclePhase n P * repairOraclePhase n P = 1 := by
  have hs : (1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • P) = 1 := by
    rw [sub_mul, one_mul, mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul, hi]
    module
  ext ⟨i,u⟩ ⟨j,v⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : i = j
  · subst j
    by_cases ht : i = none
    · simp [repairOraclePhase_apply, Matrix.one_apply, ht]
    · simpa [repairOraclePhase_apply, ht, Matrix.one_apply] using
        (show (∑ w, (1 - (2 : ℂ) • P) u w * (1 - (2 : ℂ) • P) w v) = (1 : CMatrix (a × b)) u v
         from congrFun (congrFun hs u) v)
  · simp [repairOraclePhase_apply, h]

theorem repairOraclePhase_unitary (n : ℕ) (hP : P.IsHermitian) (hi : P * P = P) :
    (repairOraclePhase n P)ᴴ * repairOraclePhase n P = 1 := by
  rw [(repairOraclePhase_hermitian n hP).eq, repairOraclePhase_sq n hi]

theorem repairOraclePhase_mem_unitaryGroup (n : ℕ) (hP : P.IsHermitian) (hi : P * P = P) :
    repairOraclePhase n P ∈ Matrix.unitaryGroup _ ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (repairOraclePhase_unitary n hP hi)

def repairOraclePhaseLift (n : ℕ) (X : Type) [DecidableEq X] (P : CMatrix (a × b)) :
    CMatrix ((Option (Fin n) × a × b) × X) :=
  Matrix.kronecker (repairOraclePhase n P) (1 : CMatrix X)

omit [Fintype a] [Fintype b] in
theorem repairOraclePhaseLift_apply (n : ℕ) (X : Type) [DecidableEq X] (P : CMatrix (a × b))
    (i j : Option (Fin n)) (u v : a × b) (x y : X) :
    repairOraclePhaseLift n X P ((i,u),x) ((j,v),y) =
      repairOraclePhase n P (i,u) (j,v) * (1 : CMatrix X) x y := rfl

theorem repairOraclePhaseLift_unitary (n : ℕ) (X : Type) [Fintype X] [DecidableEq X]
    (hP : P.IsHermitian) (hi : P * P = P) :
    (repairOraclePhaseLift n X P)ᴴ * repairOraclePhaseLift n X P = 1 := by
  unfold repairOraclePhaseLift Matrix.kronecker
  rw [Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, repairOraclePhase_unitary n hP hi,
    Matrix.conjTranspose_one, one_mul, Matrix.one_kronecker_one]

theorem repairOraclePhaseLift_mem_unitaryGroup (n : ℕ) (X : Type) [Fintype X] [DecidableEq X]
    (hP : P.IsHermitian) (hi : P * P = P) :
    repairOraclePhaseLift n X P ∈ Matrix.unitaryGroup _ ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (repairOraclePhaseLift_unitary n X hP hi)

end
end Decoupling.LOCC
