import Decoupling.LOCC.RepairRankCut
import Decoupling.LOCC.ReliabilityRouting

/-! # Local layouts for independent rows and columns

The canonical flat register orders the columns first. Either arrangement
is obtained by the same change of coordinates in both laboratories.
-/

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} {m n l q B : ℕ}

/-- Row-indexed words flattened in column order. -/
def oracleGridWord (x : Fin B → Fin q → Fin 2) (t : Fin (q*B)) : Fin 2 :=
  x (finProdFinEquiv.symm t).2 (finProdFinEquiv.symm t).1

/-- Regroup sites according to any bijective assignment of cells to addresses. -/
def oracleGridLayout (a : Type) (e : Fin m × Fin l ≃ Fin n) :
    TensorPower a n ≃ TensorPower (TensorPower a l) m where
  toFun z := (tensorPowerEquiv m).symm fun i ↦
    (tensorPowerEquiv l).symm fun j ↦ tensorPowerEquiv n z (e (i,j))
  invFun z := (tensorPowerEquiv n).symm fun t ↦
    tensorPowerEquiv l (tensorPowerEquiv m z (e.symm t).1) (e.symm t).2
  left_inv z := by
    apply (tensorPowerEquiv n).injective
    funext t
    simp
  right_inv z := by
    apply (tensorPowerEquiv m).injective
    funext i
    apply (tensorPowerEquiv l).injective
    funext j
    simp

def oracleGridBlock (e : Fin m × Fin l ≃ Fin n)
    (u : TensorPower a n × TensorPower b n) (i : Fin m) : TensorPower a l × TensorPower b l :=
  (tensorPowerEquiv m (oracleGridLayout a e u.1) i,
    tensorPowerEquiv m (oracleGridLayout b e u.2) i)

def oracleGridBlocks (e : Fin m × Fin l ≃ Fin n)
    (Y : Fin m → CMatrix (TensorPower a l × TensorPower b l)) :
    CMatrix (TensorPower a n × TensorPower b n) :=
  fun u v ↦ ∏ i, Y i (oracleGridBlock e u i) (oracleGridBlock e v i)

def oracleGridCol (u : TensorPower a (q*B) × TensorPower b (q*B)) (i : Fin q) :
    TensorPower a B × TensorPower b B :=
  oracleGridBlock finProdFinEquiv u i

def oracleGridRow (u : TensorPower a (q*B) × TensorPower b (q*B)) (j : Fin B) :
    TensorPower a q × TensorPower b q :=
  oracleGridBlock ((Equiv.prodComm _ _).trans finProdFinEquiv) u j

def oracleGridTensor (Y : Fin q → CMatrix (TensorPower a B × TensorPower b B)) :
    CMatrix (TensorPower a (q*B) × TensorPower b (q*B)) :=
  oracleGridBlocks finProdFinEquiv Y

def oracleRowTensor (Y : Fin B → CMatrix (TensorPower a q × TensorPower b q)) :
    CMatrix (TensorPower a (q*B) × TensorPower b (q*B)) :=
  oracleGridBlocks ((Equiv.prodComm _ _).trans finProdFinEquiv) Y

theorem oracleGridTensor_apply (Y : Fin q → CMatrix (TensorPower a B × TensorPower b B))
    (u v : TensorPower a (q*B) × TensorPower b (q*B)) :
    oracleGridTensor Y u v = ∏ i, Y i (oracleGridCol u i) (oracleGridCol v i) := rfl

theorem oracleRowTensor_apply (Y : Fin B → CMatrix (TensorPower a q × TensorPower b q))
    (u v : TensorPower a (q*B) × TensorPower b (q*B)) :
    oracleRowTensor Y u v = ∏ j, Y j (oracleGridRow u j) (oracleGridRow v j) := rfl

theorem oracleGridBlocks_submatrix (e : Fin m × Fin l ≃ Fin n)
    (Y : Fin m → CMatrix (TensorPower a l × TensorPower b l)) :
    oracleGridBlocks e Y =
      (RepairRankCut.tensor Y).submatrix
        ((oracleGridLayout a e).prodCongr (oracleGridLayout b e))
        ((oracleGridLayout a e).prodCongr (oracleGridLayout b e)) := rfl

variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem oracleGrid_string_entry (ρ σ : State (a × b)) (x : Fin n → Fin 2)
    (u v : TensorPower a n × TensorPower b n) :
    (reliabilityString ρ σ n x).matrix u v =
      ∏ i, (if x i = 1 then σ else ρ).matrix
        (tensorPowerEquiv n u.1 i, tensorPowerEquiv n u.2 i)
        (tensorPowerEquiv n v.1 i, tensorPowerEquiv n v.2 i) := by
  induction n with
  | zero => rw [reliabilityString, Finset.univ_eq_empty, Finset.prod_empty]; rfl
  | succ n ih =>
    rw [reliabilityString, Fin.prod_univ_succ]
    exact congrArg ((if x 0 = 1 then σ else ρ).matrix (u.1.1,u.2.1) (v.1.1,v.2.1) * ·)
      (ih (fun i ↦ x i.succ) (u.1.2,u.2.2) (v.1.2,v.2.2))

theorem oracleGridBlocks_string (ρ σ : State (a × b)) (e : Fin m × Fin l ≃ Fin n)
    (x : Fin n → Fin 2) :
    oracleGridBlocks e (fun i ↦ (reliabilityString ρ σ l (fun j ↦ x (e (i,j)))).matrix) =
      (reliabilityString ρ σ n x).matrix := by
  ext u v
  rw [oracleGrid_string_entry, ← Equiv.prod_comp e, Fintype.prod_prod_type]
  simp [oracleGridBlocks, oracleGrid_string_entry, oracleGridBlock, oracleGridLayout]

theorem oracleGridTensor_string (ρ σ : State (a × b)) (x : Fin B → Fin q → Fin 2) :
    oracleGridTensor (fun i ↦ (reliabilityString ρ σ B (fun j ↦ x j i)).matrix) =
      (reliabilityString ρ σ (q*B) (oracleGridWord x)).matrix := by
  simpa only [oracleGridTensor, oracleGridWord, Equiv.symm_apply_apply] using
    oracleGridBlocks_string ρ σ finProdFinEquiv (oracleGridWord x)

theorem oracleRowTensor_string (ρ σ : State (a × b)) (x : Fin B → Fin q → Fin 2) :
    oracleRowTensor (fun j ↦ (reliabilityString ρ σ q (x j)).matrix) =
      (reliabilityString ρ σ (q*B) (oracleGridWord x)).matrix := by
  simpa [oracleRowTensor, oracleGridWord] using
    oracleGridBlocks_string ρ σ ((Equiv.prodComm (Fin B) (Fin q)).trans finProdFinEquiv)
      (oracleGridWord x)

theorem oracleRowTensor_iid (μ : State (a × b)) (q B : ℕ) :
    oracleRowTensor (fun _ : Fin B ↦ (μ.tensorPowerBipartite q).matrix) =
      (μ.tensorPowerBipartite (q*B)).matrix := by
  have he (m : ℕ) (x : Fin m → Fin 2) : (reliabilityString μ μ m x).matrix =
      (μ.tensorPowerBipartite m).matrix := by
    ext i j
    simp [oracleGrid_string_entry, Decoupling.Converse.tensorPowerBipartite_matrix_apply]
  simpa only [he] using oracleRowTensor_string μ μ (fun _ : Fin B ↦ fun _ : Fin q ↦ 0)

end
end Decoupling.LOCC
