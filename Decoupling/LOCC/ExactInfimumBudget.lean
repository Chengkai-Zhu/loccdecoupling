import Decoupling.LOCC.ExactInfimum
import Decoupling.Converse.Threshold

/-! # Integer minimum budgets and the fixed-block zero-tolerance limit

At a nonnegative tolerance the real infimum defining `thresholdMinBudget`
is an integer. This statement concerns budgets for the operational infimum.
At zero tolerance the product-support hypothesis also gives a realizing protocol.
-/

open QIT Decoupling.Converse
open scoped ENNReal

namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- For arbitrary states the sublevel set of budgets has a least element. -/
theorem exists_isLeast_thresholdMinBudget (ρ : State (a × b)) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ k : ℕ, IsLeast {b | iidOperationalError n b ρ ≤ ε} k ∧
      thresholdMinBudget ρ n ε = (k : ℝ) := by
  classical
  have hex : ∃ b : ℕ, iidOperationalError n b ρ ≤ ε := by
    obtain ⟨b, P, hP⟩ := exists_zeroErrorBudget ρ n
    exact ⟨b, (iidOperationalError_le_protocolError n b ρ P).trans (hP.le.trans hε)⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun _ h ↦ Nat.find_min' hex h⟩,
    le_antisymm (thresholdMinBudget_le_of_error_le ρ n _ _ (Nat.find_spec hex)) ?_⟩
  exact le_thresholdMinBudget_of_forall ρ n ε hex _ fun _ h ↦ Nat.cast_le.mpr (Nat.find_min' hex h)

/-- No relaxation in passing from integer budgets to the real infimum. -/
theorem thresholdMinBudget_le_nat_iff (ρ : State (a × b)) (n k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    thresholdMinBudget ρ n ε ≤ (k : ℝ) ↔ iidOperationalError n k ρ ≤ ε := by
  obtain ⟨m, hm, he⟩ := exists_isLeast_thresholdMinBudget ρ n hε
  refine ⟨fun hk ↦ ?_, thresholdMinBudget_le_of_error_le ρ n k ε⟩
  rw [he, Nat.cast_le] at hk
  exact (iidOperationalError_antitone hk n ρ).trans hm.1

/-- At fixed block length, the exact budget persists on a positive interval of
tolerances. Its width may depend on the state and the length. -/
theorem thresholdMinBudget_eq_exactBellBudget_near_zero (ρ : State (a × b))
    (hprod : HasProductVectorInSupport ρ) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε < δ →
      thresholdMinBudget ρ n ε = (exactBellBudget ρ n : ℝ) := by
  let k := exactBellBudget ρ n
  have hz : iidOperationalError n k ρ = 0 :=
    (iidOperationalError_eq_zero_iff_exactBellBudget_le ρ hprod n k).mpr le_rfl
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, m < k → δ ≤ iidOperationalError n m ρ := by
    by_cases hk : k = 0
    · exact ⟨1, zero_lt_one, fun m hm ↦ by omega⟩
    · exact ⟨_, iidOperationalError_pos_of_lt_exactBellBudget ρ hprod
        (show k - 1 < k by omega), fun m hm ↦ iidOperationalError_antitone (by omega) n ρ⟩
  obtain ⟨δ, hδ, hgap⟩ := hδ
  refine ⟨δ, hδ, fun ε he he' ↦ le_antisymm
    (thresholdMinBudget_le_of_error_le ρ n k ε (hz.le.trans he)) ?_⟩
  apply le_thresholdMinBudget_of_forall ρ n ε ⟨k, hz.le.trans he⟩
  intro m hm
  exact Nat.cast_le.mpr (le_of_not_gt fun h ↦ he'.not_ge ((hgap m h).trans hm))

/-- The zero-tolerance threshold is the exact Schmidt-number ceiling. -/
theorem thresholdMinBudget_zero_eq_ceilLog2 (ρ : State (a × b))
    (hprod : HasProductVectorInSupport ρ) (n : ℕ) :
    thresholdMinBudget ρ n 0 = (ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n)) : ℝ) := by
  obtain ⟨δ, hδ, h⟩ := thresholdMinBudget_eq_exactBellBudget_near_zero ρ hprod n
  rw [h 0 le_rfl hδ, exactBellBudget_eq_ceilLog2_schmidtNumber ρ n hprod]

/-- The block-repetition lower bound also holds for the operational minimum. -/
theorem n_mul_entanglementCost_le_thresholdMinBudget_zero (ρ : State (a × b))
    (hprod : HasProductVectorInSupport ρ) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ≥0∞) * entanglementCost ρ ≤ ENNReal.ofReal (thresholdMinBudget ρ n 0) := by
  obtain ⟨δ, hδ, h⟩ := thresholdMinBudget_eq_exactBellBudget_near_zero ρ hprod n
  rw [h 0 le_rfl hδ, ENNReal.ofReal_natCast]
  exact n_mul_entanglementCost_le_exactBellBudget ρ n hn hprod

end
end Decoupling.LOCC
