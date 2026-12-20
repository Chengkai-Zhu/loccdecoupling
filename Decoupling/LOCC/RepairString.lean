import Decoupling.LOCC.ReliabilityRouting
import Decoupling.LOCC.ReliabilityAdditivity

/-! # Recovering the good registers of a fixed repair string

The locations are parameters of the local protocol. No measurement to
identify the good registers from an unknown mixture is assumed.
-/

open QIT

namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Discard precisely the registers marked one, retaining the others in order. -/
theorem repairString_discard (ρ σ : State (a × b)) (n : ℕ) (x : Fin n → Fin 2) :
    ConversionStep 0 0 (reliabilityString ρ σ n x)
      (ρ.tensorPowerBipartite (n - bellFlagCount x)) := by
  induction n with
  | zero =>
    rw [reliabilityString, Nat.zero_sub]
    exact reliabilityTrim ρ le_rfl
  | succ n ih =>
    let y : Fin n → Fin 2 := fun i ↦ x i.succ
    have hc : bellFlagCount x = (if x 0 = 1 then 1 else 0) + bellFlagCount y := by
      simp only [bellFlagCount, Finset.card_filter, Fin.sum_univ_succ, y]
    have hy := bellFlagCount_le n y
    rw [reliabilityString]
    by_cases hx : x 0 = 1
    · rw [ite_eq_left hx] at hc ⊢
      rw [show n+1 - bellFlagCount x = n - bellFlagCount y by omega]
      let τ := reliabilityString ρ σ n y
      have hd := ConversionStep.before _ _ (bipartiteProd_exch σ τ) (reliabilityDiscard τ σ)
      have h := hd.trans (ih y)
      rw [Nat.add_zero, add_zero] at h
      exact h
    · rw [ite_eq_right hx] at hc ⊢
      rw [show n+1 - bellFlagCount x = n - bellFlagCount y + 1 by omega]
      exact (ih y).idleLeft ρ

/-- Each retained copy contributes its full operational entanglement cost. -/
theorem repairString_cost (ρ σ : State (a × b)) (n : ℕ) (x : Fin n → Fin 2) :
    ((n - bellFlagCount x : ℕ) : ℝ) * (entanglementCost ρ).toReal ≤
      (entanglementCost (reliabilityString ρ σ n x)).toReal := by
  by_cases h : n - bellFlagCount x = 0
  · rw [h, Nat.cast_zero, zero_mul]
    exact ENNReal.toReal_nonneg
  have he := entanglementCost_le_add_of_conversion (repairString_discard ρ σ n x)
  rw [Nat.cast_zero, add_zero, entanglementCost_tensorPowerBipartite ρ _
    (Nat.pos_of_ne_zero h)] at he
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (reliabilityECFinite _) he

end Decoupling.LOCC
