import Decoupling.LOCC.RepairOracleGridParallel

/-! # Transposing an array of physical repair protocols

The initial and final layouts use local permutations. The physical cost is
the number of parallel executions times the single execution budget.
-/

open QIT Matrix
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {m n l k : ℕ}

/-- Run the same channel on every block of a specified partition. -/
theorem oracleGridRun (e : Fin m × Fin l ≃ Fin n)
    {F : Channel (TensorPower a l × TensorPower b l) (TensorPower a l × TensorPower b l)}
    (hf : BellRealizable k F) :
    ∃ G : Channel (TensorPower a n × TensorPower b n) (TensorPower a n × TensorPower b n),
      BellRealizable (m*k) G ∧ ∀ Y : Fin m → CMatrix (TensorPower a l × TensorPower b l),
        G.map (oracleGridBlocks e Y) = oracleGridBlocks e (fun i ↦ F.map (Y i)) := by
  obtain ⟨U, hu, eu⟩ := oracleGridParallel hf m
  let A := oracleGridLayout a e
  let B := oracleGridLayout b e
  have hg := ((BellRealizable.localChannels (Channel.reindex A)
    (Channel.reindex B)).thenChannel hu).thenChannel
      (BellRealizable.localChannels (Channel.reindex A.symm) (Channel.reindex B.symm))
  rw [Nat.zero_add, Nat.add_zero, reindex_prod_eq_prodCongr, reindex_prod_eq_prodCongr] at hg
  refine ⟨_,hg,?_⟩
  intro Y
  have hpre : (Channel.reindex (A.prodCongr B)).map (oracleGridBlocks e Y) =
      RepairRankCut.tensor Y := by
    ext ⟨i,j⟩ ⟨i',j'⟩
    rw [reindex_map_apply, oracleGridBlocks_submatrix, Matrix.submatrix_apply]
    simp [A,B]
  simp only [Channel.comp, LinearMap.comp_apply, hpre, eu]
  ext u v
  rw [reindex_map_apply, oracleGridBlocks_submatrix]
  rfl

/-- Regrouping identical column states recovers exactly the flat IID output. -/
theorem oracleGridTensor_iid (μ : State (a × b)) (q B : ℕ) :
    oracleGridTensor (fun _ : Fin q ↦ (μ.tensorPowerBipartite B).matrix) =
      (μ.tensorPowerBipartite (q*B)).matrix := by
  have he (m : ℕ) (x : Fin m → Fin 2) : (reliabilityString μ μ m x).matrix =
      (μ.tensorPowerBipartite m).matrix := by
    ext i j
    simp [oracleGrid_string_entry, Decoupling.Converse.tensorPowerBipartite_matrix_apply]
  simpa only [he] using oracleGridTensor_string μ μ (fun _ : Fin B ↦ fun _ : Fin q ↦ 0)

/-- Apply the B-site repair channel in parallel to the q columns.
The implementation is uniform over all input words. -/
theorem oracleGrid (ρ σ : State (a × b)) (q B K : ℕ)
    (C : Channel (TensorPower a B × TensorPower b B) (TensorPower a B × TensorPower b B))
    (hC : BellRealizable K C) :
    ∃ G : Channel (TensorPower a (q*B) × TensorPower b (q*B))
        (TensorPower a (q*B) × TensorPower b (q*B)),
      BellRealizable (q*K) G ∧ ∀ x : Fin B → Fin q → Fin 2,
        G.map (reliabilityString ρ σ (q*B) (oracleGridWord x)).matrix =
          oracleGridTensor (fun i ↦ C.map (reliabilityString ρ σ B (fun j ↦ x j i)).matrix) := by
  obtain ⟨G,hg,he⟩ := oracleGridRun (m := q) finProdFinEquiv hC
  refine ⟨G,hg,fun x ↦ ?_⟩
  rw [← oracleGridTensor_string]
  exact he _

/-- Apply the q-site input protocol in parallel to all B rows and return
the resulting matrices in the same column ordering used by the repair. -/
theorem oracleRows (μ : State (a × b)) (q B k : ℕ)
    (F : Channel (TensorPower a q × TensorPower b q) (TensorPower a q × TensorPower b q))
    (hF : BellRealizable k F) :
    ∃ G : Channel (TensorPower a (q*B) × TensorPower b (q*B))
        (TensorPower a (q*B) × TensorPower b (q*B)),
      BellRealizable (k*B) G ∧
        G.map (μ.tensorPowerBipartite (q*B)).matrix =
          oracleRowTensor (fun _ : Fin B ↦ (F.applyState (μ.tensorPowerBipartite q)).matrix) := by
  obtain ⟨G,hg,he⟩ := oracleGridRun ((Equiv.prodComm (Fin B) (Fin q)).trans finProdFinEquiv) hF
  rw [Nat.mul_comm k B]
  refine ⟨G,hg,?_⟩
  rw [← oracleRowTensor_iid μ q B]
  exact he _

end Decoupling.LOCC
