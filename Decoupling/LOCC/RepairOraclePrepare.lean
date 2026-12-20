import Decoupling.LOCC.RepairOracleAction

/-! # Preparing Alice's address for an oracle query

The address can be mixed. The block formula holds on every matrix, including
off-diagonal blocks of an input correlated with an external reference.
-/

open QIT Matrix
namespace Decoupling.LOCC
noncomputable section

variable {a b I : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype I] [DecidableEq I]

private def prepareLeft (a : Type) [Fintype a] [DecidableEq a] (ρ : State I) :
    Channel a (I × a) :=
  ((Channel.replacer (a := PUnit.{1}) ρ).prod (Channel.idChannel a)).comp
    (Channel.reindex (Equiv.punitProd a).symm)

/-- Initialize the address entirely in Alice's laboratory. -/
def oraclePrepare (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State I) : Channel (a × b) ((I × a) × b) :=
  (prepareLeft a ρ).prod (Channel.idChannel b)

theorem oraclePrepare_realizable (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State I) :
    BellRealizable 0 (oraclePrepare a b ρ) :=
  BellRealizable.localChannels _ _

private theorem prepareLeft_map (ρ : State I) (M : CMatrix a) (i j : I) (u v : a) :
    (prepareLeft a ρ).map M (i,u) (j,v) = ρ.matrix i j * M u v := by
  change MatrixMap.kron (Channel.replacer (a := PUnit.{1}) ρ).map (Channel.idChannel a).map
    ((Channel.reindex (Equiv.punitProd a).symm).map M) (i,u) (j,v) = _
  let Z : CMatrix PUnit.{1} := fun r t ↦
    (Channel.reindex (Equiv.punitProd a).symm).map M (r,u) (t,v)
  have hz : Z.trace = M u v := by
    simp [Z, Matrix.trace, Matrix.diag, reindex_map_apply]
  rw [MatrixMap.kron_idChannel_apply_slice]
  exact (congrFun (congrFun (Channel.replacer_map ρ Z) i) j).trans (by
    rw [Matrix.smul_apply, smul_eq_mul, hz, mul_comm])

theorem oraclePrepare_map (ρ : State I) (X : CMatrix (a × b)) (i j : I) :
    oracleBlock ((oraclePrepare a b ρ).map X) i j = ρ.matrix i j • X := by
  ext ⟨u,v⟩ ⟨w,z⟩
  change MatrixMap.kron (prepareLeft a ρ).map (Channel.idChannel b).map X
    ((i,u),v) ((j,w),z) = ρ.matrix i j * X (u,v) (w,z)
  rw [MatrixMap.kron_idChannel_apply_slice]
  exact prepareLeft_map ρ _ i j u w

end
end Decoupling.LOCC
