import Decoupling.LOCC.RepairOracleSearch

/-! Addressing a chosen tuple of sites. The address size depends only on
the tuple length, even when other sites remain in the laboratory. -/
open scoped Kronecker
open QIT Matrix
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n B : ℕ} {P : CMatrix (a × b)}

private def tupleIndex (a : Type) (hn : 0 < n) (f : Fin B → Fin n) :
    (Option (Fin B) × TensorPower a n) ≃ (Option (Fin B) × (TensorPower a (n-1) × a)) where
  toFun z := (z.1, repairOraclePick a (repairOracleSite hn (z.1.map f)) z.2)
  invFun z := (z.1, (repairOraclePick a (repairOracleSite hn (z.1.map f))).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

private def tupleRoute (a b : Type) (hn : 0 < n) (f : Fin B → Fin n) :=
  oracleRoute ((tupleIndex a hn f).trans (Equiv.prodComm _ _))
    (((Equiv.prodComm _ _).trans (tupleIndex b hn f)).trans (oracleBobOrder _ _ _))

private def tupleMatrix (hn : 0 < n) (P : CMatrix (a × b)) (f : Fin B → Fin n) :=
  (repairOraclePhaseLift B (TensorPower a (n-1)) P ⊗ₖ
    (1 : CMatrix (TensorPower b (n-1)))).submatrix
    (tupleRoute a b hn f) (tupleRoute a b hn f)

private theorem tupleAction (hn : 0 < n) (hi : P * P = P) (f : Fin B → Fin n)
    (x : Fin n → Fin 2) :
    OracleAction (tupleMatrix hn (1-P) f) (repairPattern P x)
      (RepairGrover.oracle (repairMarked (x ∘ f))) := by
  intro i j
  by_cases h : i = j
  · subst j
    have he : oracleBlock (tupleMatrix hn (1-P) f) i i =
        oracleBlock (repairOracleMatrix hn (1-P)) (i.map f) (i.map f) := by
      ext ⟨u,v⟩ ⟨w,z⟩
      let s := repairOracleSite hn (i.map f)
      change repairOraclePhase B (1-P)
        (i,(repairOraclePick a s u).2,(repairOraclePick b s v).2)
        (i,(repairOraclePick a s w).2,(repairOraclePick b s z).2) * _ * _ =
        repairOracleMatrix hn (1-P) ((i.map f,u),v) ((i.map f,w),z)
      rw [repairOracleMatrix_apply]
      cases i <;> simp only [repairOraclePhase_apply, ite_true, Option.map_some,
        Option.map_none, reduceCtorEq, ite_false, s] <;> rfl
    rw [he, repairOracle_action hn hi x]
    cases i <;> simp [RepairGrover.oracle, RepairGrover.sign, repairMarked]
  · have hz : oracleBlock (tupleMatrix hn (1-P) f) i j = 0 := by
      ext ⟨u,v⟩ ⟨w,z⟩
      let s := fun k : Option (Fin B) ↦ repairOracleSite hn (k.map f)
      change repairOraclePhase B (1-P)
        (i,(repairOraclePick a (s i) u).2,(repairOraclePick b (s i) v).2)
        (j,(repairOraclePick a (s j) w).2,(repairOraclePick b (s j) z).2) * _ * _ = 0
      simp only [repairOraclePhase_apply,h,ite_false,zero_mul]
    rw [hz, zero_mul, RepairGrover.oracle, Matrix.diagonal_apply_ne _ h, zero_smul]

theorem RepairGrover.Uses.region {q : ℕ} {F : Finset (Fin B) → CMatrix (Option (Fin B))}
    (h : RepairGrover.Uses q F) (hn : 0 < n) (hp : P.IsHermitian) (hi : P * P = P)
    (f : Fin B → Fin n) :
    ∃ (M : CMatrix ((Option (Fin B) × TensorPower a n) × TensorPower b n))
      (hu : M ∈ Matrix.unitaryGroup _ ℂ),
      BellRealizable (q * repairOracleBudget b B) (unitaryChannel M hu) ∧
      ∀ x, OracleAction M (repairPattern P x) (F (repairMarked (x ∘ f))) := by
  induction h with
  | localGate U hu =>
    obtain ⟨hU,hr⟩ := oracleLocal_realizable (TensorPower a n) (TensorPower b n) hu
    exact ⟨_,hU,by simpa only [zero_mul] using hr, fun _ ↦ oracleLocal_action _ _⟩
  | query =>
    have hp' : (1-P).IsHermitian := isHermitian_one.sub hp
    have hi' : (1-P)*(1-P) = 1-P := by
      rw [mul_sub, Matrix.mul_one, sub_mul, Matrix.one_mul, hi, sub_self, sub_zero]
    have hu := repairOraclePhaseLift_mem_unitaryGroup B (TensorPower a (n-1)) hp' hi'
    have hr : OracleLink (ceilLog2 (B+1) + ceilLog2 ((B+1)*Fintype.card b))
        (tupleRoute a b hn f) := by
      simpa only [tupleRoute,Fintype.card_prod, Fintype.card_option, Fintype.card_fin] using
        oracleRoute_link ((tupleIndex a hn f).trans (Equiv.prodComm _ _))
          (((Equiv.prodComm _ _).trans (tupleIndex b hn f)).trans (oracleBobOrder _ _ _))
    exact ⟨_,oraclePortUnitary (tupleRoute a b hn f) hu,
      by simpa only [one_mul, repairOracleBudget] using hr.run hu, tupleAction hn hi f⟩
  | product _ _ ih₁ ih₂ =>
    obtain ⟨M,hM,hm,h₁⟩ := ih₁
    obtain ⟨N,hN,hn',h₂⟩ := ih₂
    refine ⟨M*N,mul_mem hM hN,?_,fun x ↦ (h₁ x).mul (h₂ x)⟩
    rw [Nat.add_mul]
    exact oracleUnitary_mul hm hn'

end
end Decoupling.LOCC
