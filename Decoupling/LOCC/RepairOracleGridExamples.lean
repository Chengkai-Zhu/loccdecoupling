import Decoupling.LOCC.RepairOracleGrid

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Send a product input through the rows and then through the columns. -/
example (ρ σ : State (a × b)) (q B k K : ℕ)
    (F : Channel (TensorPower a q × TensorPower b q) (TensorPower a q × TensorPower b q))
    (C : Channel (TensorPower a B × TensorPower b B) (TensorPower a B × TensorPower b B))
    (hF : BellRealizable k F) (hC : BellRealizable K C)
    (h : F.applyState (ρ.tensorPowerBipartite q) = σ.tensorPowerBipartite q) :
    ∃ G : Channel (TensorPower a (q*B) × TensorPower b (q*B))
        (TensorPower a (q*B) × TensorPower b (q*B)),
      BellRealizable (k*B + q*K) G ∧
        G.map (ρ.tensorPowerBipartite (q*B)).matrix =
          oracleGridTensor (fun _ : Fin q ↦ C.map (σ.tensorPowerBipartite B).matrix) := by
  obtain ⟨U,hU,eU⟩ := oracleRows ρ q B k F hF
  obtain ⟨V,hV,eV⟩ := oracleGridRun (m := q) finProdFinEquiv hC
  refine ⟨_,hU.thenChannel hV,?_⟩
  simp only [Channel.comp, LinearMap.comp_apply, eU, h, oracleRowTensor_iid, ← oracleGridTensor_iid σ q B]
  exact eV _

#print axioms Decoupling.LOCC.oracleGridTensor_iid
#print axioms Decoupling.LOCC.oracleGridRun
#print axioms Decoupling.LOCC.oracleGrid
#print axioms Decoupling.LOCC.oracleRows
