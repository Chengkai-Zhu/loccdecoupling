import Decoupling.LOCC.RepairOracleWiring

/-! Address blocks and the action of a physical circuit on invariant subspaces.
The projector need not have rank one. -/
open QIT Matrix
open scoped Kronecker
namespace Decoupling.LOCC
noncomputable section
variable {a b I : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype I] [DecidableEq I] {k l : ℕ}

def oracleBlock (M : CMatrix ((I × a) × b)) (i j : I) : CMatrix (a × b) :=
  fun u v ↦ M ((i,u.1),u.2) ((j,v.1),v.2)

omit [DecidableEq a] [DecidableEq b] [DecidableEq I] in
theorem oracleBlock_mul (M N : CMatrix ((I × a) × b)) (i j : I) :
    oracleBlock (M * N) i j = ∑ r : I, oracleBlock M i r * oracleBlock N r j := by
  ext ⟨u,v⟩ ⟨w,z⟩
  simp only [oracleBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

def OracleAction (M : CMatrix ((I × a) × b)) (Q : CMatrix (a × b)) (U : CMatrix I) : Prop :=
  ∀ i j, oracleBlock M i j * Q = U i j • Q

omit [DecidableEq a] [DecidableEq b] [DecidableEq I] in
theorem OracleAction.mul {M N : CMatrix ((I × a) × b)} {Q : CMatrix (a × b)}
    {U V : CMatrix I} (hM : OracleAction M Q U) (hN : OracleAction N Q V) :
    OracleAction (M*N) Q (U*V) := by
  intro i j
  rw [oracleBlock_mul, Finset.sum_mul, Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mul_assoc, hN r j, Matrix.mul_smul, hM i r, smul_smul, mul_comm]

def oracleLocal (a b : Type) [DecidableEq a] [DecidableEq b] (U : CMatrix I) :
    CMatrix ((I × a) × b) :=
  (U ⊗ₖ (1 : CMatrix a)) ⊗ₖ (1 : CMatrix b)

omit [Fintype a] [Fintype b] [Fintype I] [DecidableEq I] in
theorem oracleLocal_block (U : CMatrix I) (i j : I) :
    oracleBlock (oracleLocal a b U) i j = U i j • (1 : CMatrix (a × b)) := by
  ext ⟨u,v⟩ ⟨w,z⟩
  change U i j * (1 : CMatrix a) u w * (1 : CMatrix b) v z =
    U i j * (1 : CMatrix (a × b)) (u,v) (w,z)
  by_cases hu : u = w <;> by_cases hv : v = z <;> simp [Matrix.one_apply,hu,hv]

omit [Fintype I] [DecidableEq I] in
theorem oracleLocal_action (U : CMatrix I) (Q : CMatrix (a × b)) :
    OracleAction (oracleLocal a b U) Q U := by
  intro i j
  rw [oracleLocal_block, Matrix.smul_mul, Matrix.one_mul]

theorem oracleLocal_realizable (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {U : CMatrix I} (hu : U ∈ Matrix.unitaryGroup _ ℂ) :
    ∃ h : oracleLocal a b U ∈ Matrix.unitaryGroup _ ℂ,
      BellRealizable 0 (unitaryChannel _ h) := by
  have ha : U ⊗ₖ (1 : CMatrix a) ∈ Matrix.unitaryGroup _ ℂ :=
    oraclePortUnitary (Equiv.refl _) hu
  exact ⟨oraclePortUnitary (Equiv.refl _) ha,
    (OracleLink.relabel (Equiv.refl (I × a)) (Equiv.refl b)).run ha⟩

theorem oracleUnitary_mul {U V : CMatrix (a × b)}
    {hU : U ∈ Matrix.unitaryGroup _ ℂ} {hV : V ∈ Matrix.unitaryGroup _ ℂ}
    (h : BellRealizable k (unitaryChannel U hU)) (g : BellRealizable l (unitaryChannel V hV)) :
    BellRealizable (k+l) (unitaryChannel (U*V) (mul_mem hU hV)) := by
  rw [Nat.add_comm]
  convert g.thenChannel h using 1
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro M
  change (unitaryChannel (U*V) _).map M =
    (unitaryChannel U hU).map ((unitaryChannel V hV).map M)
  simp only [unitaryChannel_map, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end
end Decoupling.LOCC
