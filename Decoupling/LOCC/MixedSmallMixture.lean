import Decoupling.LOCC.ConversionMarginal
import Decoupling.LOCC.ReliabilityRouting
import Decoupling.LOCC.ReliabilityConvexMix
import Decoupling.LOCC.FlaggedEntanglementCost

/-! A bounded protocol for moving from a state to a binary mixture containing it.
All samples use the same physical Bell supply. -/
open QIT Matrix Filter
open scoped Topology ComplexOrder MatrixOrder

namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem mixedSupply (μ τ : State (a × b)) (n k : ℕ) :
    ConversionStep (k * repairTeleportationCost a b) 0 (μ.tensorPowerBipartite n)
      (bipartiteProd (μ.tensorPowerBipartite n) (τ.tensorPowerBipartite k)) := by
  obtain ⟨F,hF,h⟩ := exists_appendCopies_realizable τ n k
  have he : ConversionStep (k * repairTeleportationCost a b) 0 (μ.tensorPowerBipartite n)
      (((μ.tensorPowerBipartite n).prod (τ.tensorPowerBipartite k)).reindex
        (pairAppendEquiv a b n k)) := ⟨F,hF,by rw [h]; simp⟩
  apply he.after (TensorPower.takeDropEquiv a n k) (TensorPower.takeDropEquiv b n k)
  apply State.ext
  ext i j
  simp only [State.reindex_matrix, Matrix.submatrix_apply, pairAppendEquiv_symm_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, Equiv.apply_symm_apply]
  rfl

theorem mixedBinaryBudget (μ τ : State (a × b)) (p : unitInterval) (n k : ℕ) :
    ConversionStep (k * repairTeleportationCost a b) (2 * flaggedTailWeight p n k)
      (μ.tensorPowerBipartite n)
      ((convexMix p p.2.1 p.2.2 μ τ).tensorPowerBipartite n) := by
  let ξ := bipartiteProd (μ.tensorPowerBipartite n) (τ.tensorPowerBipartite k)
  let e (z : Fin n → Fin 2) : ℝ := if k < bellFlagCount z then 2 else 0
  have hs (z : Fin n → Fin 2) : ConversionStep 0 (e z) ξ (reliabilityString μ τ n z) := by
    unfold e
    split
    · exact ⟨_, BellRealizable.localChannels
        (Channel.replacer (μ.tensorPowerBipartite n).marginalA)
        (Channel.replacer (μ.tensorPowerBipartite n).marginalB),
        State.traceNormDistance_le_two _ _⟩
    · exact reliabilityRoute μ τ n z n k (Nat.sub_le _ _) (by omega)
  have h := ConversionStep.mix ξ (fun z ↦ flaggedWeight p z) (flaggedWeight_nonneg p)
    (sum_flaggedWeight p n) (reliabilityString μ τ n) e _ (reliabilityString_average μ τ p n) hs
  have he : ∑ z, flaggedWeight p z * e z = 2 * flaggedTailWeight p n k := by
    rw [flaggedTailWeight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    unfold e
    split <;> simp [mul_comm]
  rw [he] at h
  simpa only [Nat.add_zero, zero_add] using (mixedSupply μ τ n k).trans h

theorem mixedBudget_limit (p : unitInterval) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (((flaggedPreparationBudget p n * d : ℕ) : ℝ) -
      n * ((p : ℝ)*d)) / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ ((flaggedPreparationBudget p n : ℝ) - n * (p : ℝ)) / n)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ div_nonneg (sub_nonneg.mpr
      (le_flaggedPreparationBudget p n)) (Nat.cast_nonneg _)) ?_
      tendsto_flaggedBudgetPad_add_one_div_nat
    intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith [flaggedPreparationBudget_lt_upper p n]
  simpa only [zero_mul, Nat.cast_mul, ← mul_assoc, ← sub_mul, div_mul_eq_mul_div] using
    h.mul_const (d : ℝ)

theorem mixedRepair_binary (μ τ : State (a × b)) (p : unitInterval) :
    MixedRepair μ (convexMix p p.2.1 p.2.2 μ τ) ((p : ℝ) * repairTeleportationCost a b) := by
  choose F hf he using fun n ↦ mixedBinaryBudget μ τ p n (flaggedPreparationBudget p n)
  refine ⟨fun n ↦ flaggedPreparationBudget p n * repairTeleportationCost a b, F,
    fun n ↦ 2 * flaggedTailWeight p n (flaggedPreparationBudget p n), hf, mixedBudget_limit p _, ?_, fun n ν ↦ ?_⟩
  · simpa using (tendsto_flaggedTailWeight p).const_mul 2
  · exact (conversion_triangle _ ((F n).applyState (μ.tensorPowerBipartite n)) _).trans
      (add_le_add (conversion_contract _ _ _) (he n))

end
end Decoupling.LOCC
