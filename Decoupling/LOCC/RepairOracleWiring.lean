import Decoupling.LOCC.BellComposition
import Decoupling.LOCC.GateSimulation

/-! Reversible register routing and exact execution on a routed port. -/
open QIT Matrix
open scoped Kronecker
namespace Decoupling.LOCC
noncomputable section
variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y] {k t : ℕ}

/-- Both directions have the same cap, with independent fresh supplies. -/
def OracleLink (k : ℕ) (e : a × b ≃ c × d) : Prop :=
  BellRealizable k (Channel.reindex e) ∧ BellRealizable k (Channel.reindex e.symm)

theorem OracleLink.relabel (A : a ≃ c) (B : b ≃ d) :
    OracleLink 0 (A.prodCongr B) := by
  constructor
  · rw [← reindex_prod_eq_prodCongr]
    exact BellRealizable.localChannels _ _
  · rw [Equiv.prodCongr_symm, ← reindex_prod_eq_prodCongr]
    exact BellRealizable.localChannels _ _

private theorem oracleReindexComp (e : a ≃ b) (f : b ≃ c) :
    Channel.reindex (e.trans f) = (Channel.reindex f).comp (Channel.reindex e) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro M
  change (Channel.reindex (e.trans f)).map M =
    (Channel.reindex f).map ((Channel.reindex e).map M)
  ext i j
  rw [reindex_map_apply, reindex_map_apply, reindex_map_apply]
  rfl

theorem OracleLink.trans {e : a × b ≃ c × d} {f : c × d ≃ x × y}
    (h : OracleLink k e) (g : OracleLink t f) : OracleLink (k+t) (e.trans f) := by
  constructor
  · rw [oracleReindexComp]
    exact h.1.thenChannel g.1
  · rw [Nat.add_comm]
    change BellRealizable (t+k) (Channel.reindex (f.symm.trans e.symm))
    rw [oracleReindexComp]
    exact g.2.thenChannel h.2

theorem oracleUnitaryProd (U : CMatrix a) (hU : U ∈ Matrix.unitaryGroup a ℂ)
    (M : CMatrix (a × b)) :
    ((unitaryChannel U hU).prod (Channel.idChannel b)).map M =
      (U ⊗ₖ (1 : CMatrix b)) * M * (U ⊗ₖ (1 : CMatrix b))ᴴ := by
  let V := U ⊗ₖ (1 : CMatrix b)
  have hV : V ∈ Matrix.unitaryGroup (a × b) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    unfold V
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU,
      Matrix.one_kronecker_one]
  rw [← unitaryChannel_map V hV]
  rw [MatrixMap.map_eq_sum_single _ M, MatrixMap.map_eq_sum_single _ M]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ _ ↦ Finset.sum_congr rfl fun ⟨i',j'⟩ _ ↦ ?_
  congr 1
  change MatrixMap.kron (unitaryChannel U hU).map (Channel.idChannel b).map _ = _
  rw [single_prod_eq_kronecker_single, MatrixMap.kron_apply_kronecker, unitaryChannel_map,
    unitaryChannel_map]
  unfold V Matrix.kronecker
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  simp [Channel.idChannel, MatrixMap.ofKraus]

theorem oraclePortUnitary (e : a × b ≃ c × d)
    {U : CMatrix c} (hU : U ∈ Matrix.unitaryGroup c ℂ) :
    (U ⊗ₖ (1 : CMatrix d)).submatrix e e ∈ Matrix.unitaryGroup (a × b) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

private theorem oracleReindexMap (e : a ≃ b) (M : CMatrix a) :
    (Channel.reindex e).map M = M.submatrix e.symm e.symm := by
  ext i j
  exact reindex_map_apply _ _ _ _

theorem OracleLink.run {e : a × b ≃ c × d} (h : OracleLink k e)
    {U : CMatrix c} (hU : U ∈ Matrix.unitaryGroup c ℂ) :
    BellRealizable (2*k) (unitaryChannel _ (oraclePortUnitary e hU)) := by
  have ht := (h.1.thenChannel (BellRealizable.localChannels
    (unitaryChannel U hU) (Channel.idChannel d))).thenChannel h.2
  rw [Nat.add_zero, ← two_mul] at ht
  convert ht using 1
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro M
  change (unitaryChannel _ _).map M = (Channel.reindex e.symm).map
    (((unitaryChannel U hU).prod (Channel.idChannel d)).map ((Channel.reindex e).map M))
  rw [unitaryChannel_map, oracleReindexMap, oracleUnitaryProd, oracleReindexMap,
    Equiv.symm_symm, Matrix.conjTranspose_submatrix]
  have he : M = (M.submatrix e.symm e.symm).submatrix e e := by
    ext i j
    simp
  conv_lhs => rw [he]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

end
end Decoupling.LOCC
