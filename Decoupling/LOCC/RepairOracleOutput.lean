import Decoupling.LOCC.RepairOracleAction

/-! Coherent action on the address and the data. Both sides of an
off-diagonal matrix element can belong to different pattern spaces. -/
open QIT Matrix
open scoped Kronecker
namespace Decoupling.LOCC
noncomputable section
variable {a b I : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype I] [DecidableEq I] {k l : ℕ}

omit [DecidableEq a] [DecidableEq b] [DecidableEq I] [Fintype I] in
theorem OracleAction.left {M : CMatrix ((I × a) × b)} {Q : CMatrix (a × b)} {U : CMatrix I}
    (h : OracleAction M Q U) {Z : CMatrix (a × b)} (hz : Q*Z = Z) (i j : I) :
    oracleBlock M i j * Z = U i j • Z := by
  calc
    _ = oracleBlock M i j * (Q * Z) := congrArg _ hz.symm
    _ = _ := by rw [← Matrix.mul_assoc,h i j,Matrix.smul_mul,hz]

omit [DecidableEq a] [DecidableEq b] [DecidableEq I] in
theorem OracleAction.apply_left {M X : CMatrix ((I × a) × b)}
    {Q Z : CMatrix (a × b)} {U R : CMatrix I} (h : OracleAction M Q U)
    (hz : Q * Z = Z) (hx : ∀ i j, oracleBlock X i j = R i j • Z) (i j : I) :
    oracleBlock (M * X) i j = (U * R) i j • Z := by
  rw [oracleBlock_mul, Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hx, Matrix.mul_smul, h.left hz, smul_smul, mul_comm]

omit [DecidableEq a] [DecidableEq b] [DecidableEq I] [Fintype a] [Fintype b] [Fintype I] in
theorem oracleBlock_adjoint {X : CMatrix ((I × a) × b)} {Z : CMatrix (a × b)}
    {R : CMatrix I} (hx : ∀ i j, oracleBlock X i j = R i j • Z) (i j : I) :
    oracleBlock Xᴴ i j = Rᴴ i j • Zᴴ := by
  change (oracleBlock X j i)ᴴ = _
  rw [hx, Matrix.conjTranspose_smul, Matrix.conjTranspose_apply]

omit [DecidableEq a] [DecidableEq b] [DecidableEq I] in
theorem OracleAction.cross {M N X : CMatrix ((I × a) × b)}
    {P Q Z : CMatrix (a × b)} {U V R : CMatrix I}
    (h : OracleAction M P U) (g : OracleAction N Q V)
    (hz : P * Z = Z) (hw : Q * Zᴴ = Zᴴ)
    (hx : ∀ i j, oracleBlock X i j = R i j • Z) (i j : I) :
    oracleBlock (M * X * Nᴴ) i j = (U * R * Vᴴ) i j • Z := by
  have he := oracleBlock_adjoint (g.apply_left hw
    (oracleBlock_adjoint (h.apply_left hz hx))) i j
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using he

omit [DecidableEq a] [DecidableEq b] [DecidableEq I] in
theorem OracleAction.conj {M X : CMatrix ((I × a) × b)}
    {Q Z : CMatrix (a × b)} {U R : CMatrix I} (h : OracleAction M Q U)
    (hz : Q * Z = Z) (hw : Z.IsHermitian)
    (hx : ∀ i j, oracleBlock X i j = R i j • Z) (i j : I) :
    oracleBlock (M * X * Mᴴ) i j = (U * R * Uᴴ) i j • Z :=
  h.cross h hz (by rw [hw.eq,hz]) hx i j

end
end Decoupling.LOCC
