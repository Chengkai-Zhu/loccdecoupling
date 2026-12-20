import Decoupling.LOCC.RepairReadoutRegion
import Decoupling.LOCC.RepairOracleReadout

/-! Action of an adaptive search on an arbitrary coherence between two sectors. -/
open QIT Matrix
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n B : ℕ} {P : CMatrix (a × b)}

private theorem readoutCross {I : Type} [Fintype I] [DecidableEq I]
    (U V : CMatrix I) (ψ : PureVector I) (j : I) :
    (U * ψ.state.matrix * Vᴴ) j j = (U *ᵥ ψ.amp) j * star ((V *ᵥ ψ.amp) j) := by
  change (U * rankOneMatrix ψ.amp * Vᴴ) j j = _
  rw [rankOneMatrix, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_apply]
  simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose, mul_comm]

theorem RepairGrover.Uses.runRegion {q : ℕ} {F : Finset (Fin B) → CMatrix (Option (Fin B))}
    (h : RepairGrover.Uses q F) (hn : 0 < n) (hp : P.IsHermitian) (hi : P * P = P)
    (f : Fin B → Fin n) (ψ : PureVector (Option (Fin B))) {k : ℕ}
    (D : Option (Fin B) → Channel (TensorPower a n × TensorPower b n)
      (TensorPower a n × TensorPower b n)) (hD : ∀ j, BellRealizable k (D j)) :
    ∃ G, BellRealizable (q * repairOracleBudget b B + k) G ∧
      ∀ (x y : Fin n → Fin 2) (Z : CMatrix (TensorPower a n × TensorPower b n)),
        repairPattern P x * Z = Z → repairPattern P y * Zᴴ = Zᴴ →
        G.map Z = ∑ j, ((F (repairMarked (x ∘ f)) *ᵥ ψ.amp) j *
          star ((F (repairMarked (y ∘ f)) *ᵥ ψ.amp) j)) • (D j).map Z := by
  obtain ⟨M,hM,hc,ha⟩ := h.region hn hp hi f
  obtain ⟨T,hT,ht⟩ := oracleReadout D hD
  have hC := ((oraclePrepare_realizable (TensorPower a n) (TensorPower b n) ψ.state).thenChannel
    hc).thenChannel hT
  rw [Nat.zero_add] at hC
  refine ⟨_,hC,?_⟩
  intro x y Z hx hy
  change T.map ((unitaryChannel M hM).map ((oraclePrepare _ _ ψ.state).map Z)) = _
  rw [ht, unitaryChannel_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(ha x).cross (ha y) hx hy (oraclePrepare_map ψ.state Z) j j, readoutCross, map_smul]

end
end Decoupling.LOCC
