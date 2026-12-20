import Decoupling.LOCC.RepairBranch
import Decoupling.LOCC.RepairPattern
import Decoupling.LOCC.RepairString
import Decoupling.LOCC.ReliabilityConvexEstimate

/-!
# Recovering the cost of the good positions

Postselection here is a statement about decompositions of a state. No
physical freedom to project onto an entangled subspace is assumed.
-/
open QIT Decoupling.Information Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Decoupling.LOCC.RepairSelect
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem extract {L j s k : ℕ} (ρ σ : State (a × b)) (P : CMatrix (a × b))
    (hP : P.IsHermitian) (hi : P*P=P)
    (hρ : P*ρ.matrix=ρ.matrix) (hσ : P*σ.matrix=0) (p : unitInterval)
    (hp : (p : ℝ) ≤ (1/4:ℝ)^L) (hm : 2 ≤ L*j)
    {t : ℝ} (ht : 0 < t) (ht' : 2*t < 1) (hm' : (1/2:ℝ)^(L*j) ≤ t)
    (τ : State (TensorPower a (L*j) × TensorPower b (L*j)))
    (hs : schmidtNumber τ ≤ 2^s)
    (he : traceNorm (τ.matrix - ((convexMix p p.2.1 p.2.2 ρ σ).tensorPowerBipartite (L*j)).matrix)
      ≤ t^2 / 4)
    (hop : ∀ x : Fin (L*j) → Fin 2, ∃ T, OpRankLE T (2^k) ∧
      ‖repairPattern P x - T‖ ≤ (1/4:ℝ)^(L*j)) :
    ∃ x : Fin (L*j) → Fin 2, bellFlagCount x ≤ j ∧
      ∃ ξ : State (TensorPower a (L*j) × TensorPower b (L*j)), schmidtNumber ξ ≤ 2^(k+s) ∧
        traceNorm (ξ.matrix - (reliabilityString ρ σ (L*j) x).matrix) ≤ 4*t := by
  let μ := (convexMix p p.2.1 p.2.2 ρ σ).tensorPowerBipartite (L*j)
  obtain ⟨r,Φ,v,hu,hv,hn,hd⟩ := reliabilityLift μ τ _ hs
  have hsq : ampNormSq (Φ.amp - v) ≤ t^2 / 4 := by
    rw [← Real.sq_sqrt (ampNormSq_nonneg _)]
    exact (pow_le_pow_left₀ (ampNorm_nonneg _) hd 2).trans
      ((Real.sq_sqrt (traceNorm_nonneg _)).le.trans he)
  obtain ⟨x,hx,hw,herr⟩ := exists_branch hp hm ht _ (repairPattern_complete P hP hi _) _ hsq
  obtain ⟨T,hT,hclose⟩ := hop x
  refine ⟨x,hx,?_⟩
  rw [pow_add]
  apply branch_approx _ Φ.amp v (repairPattern P x) T hT hn hv (lt_trans (by positivity) hw)
    _ ht ht' herr
  · have hhalf : ((1/2:ℝ)^(L*j))^2 = (1/4:ℝ)^(L*j) := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    have hhalf' := (Real.le_sqrt (by positivity) (flaggedWeight_nonneg p x)).mpr (hhalf.le.trans hw.le)
    exact hclose.trans (hhalf.ge.trans (by
      rw [pow_two]
      exact mul_le_mul hm' hhalf' (by positivity) ht.le))
  · change partialTraceA (rankOneMatrix Φ.amp) = μ.matrix at hu
    rw [partialTraceA_rankOne_applyTarget, hu]
    exact repairPattern_branch ρ σ P hP hρ hσ p x

theorem block_cost {L j s k d : ℕ} (hL : 1 ≤ L) (ρ σ : State (a × b))
    (hd : Fintype.card a ≤ 2^d) (x : Fin (L*j) → Fin 2) (hx : bellFlagCount x ≤ j)
    (ξ : State (TensorPower a (L*j) × TensorPower b (L*j)))
    (hs : schmidtNumber ξ ≤ 2^(k+s))
    (he : traceNorm (ξ.matrix - (reliabilityString ρ σ (L*j) x).matrix)
      ≤ ((1/2 : ℝ)^(L+1))^2) :
    ((L:ℝ)*j - j) * (entanglementCost ρ).toReal ≤
      (k:ℝ) + s + 1 + (d:ℝ)*(L*j : ℕ)/L := by
  have hdim : Fintype.card (TensorPower a (L*j)) ≤ 2^(d*(L*j)) := by
    rw [tensorPower_card, pow_mul 2 d]
    exact Nat.pow_le_pow_left hd _
  have H := entanglementCost_le_of_close_rank _ _ _ _ _ hL hs hdim he
  rw [Nat.cast_add, Nat.cast_mul d] at H
  refine le_trans ?_ ((repairString_cost ρ σ _ x).trans H)
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  have hle := bellFlagCount_le _ x
  rw [Nat.cast_sub hle, Nat.cast_mul]
  gcongr

end
end Decoupling.LOCC.RepairSelect
