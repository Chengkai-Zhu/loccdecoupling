import Decoupling.LOCC.ReliabilityMonotone
import Decoupling.LOCC.ConversionTensor

/-! # Entanglement cost accounting for exact Bell-assisted conversions -/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology
open Filter QIT Matrix

namespace Decoupling.LOCC

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  {ρ : State (a × b)} {σ : State (c × d)} {k t : ℕ}

theorem reliabilityExactCopies (h : ConversionStep t 0 ρ σ) (n : ℕ) :
    ConversionStep (t*n) 0 (ρ.tensorPowerBipartite n) (σ.tensorPowerBipartite n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero]
    exact ConversionStep.layout (Equiv.refl PUnit) (Equiv.refl PUnit) (by apply State.ext; rfl)
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (t*n) t]
    have h' := h.tensor ih
    rw [add_zero] at h'
    exact h'

theorem reliabilityExactPostprocess (h : ConversionStep t 0 ρ σ)
    (P : MultiRoundLOCC (a × BellHalf k) (b × BellHalf k) a b) :
    ∃ Q : MultiRoundLOCC (c × BellHalf (k+t)) (d × BellHalf (k+t)) c d,
      preparationError (k+t) Q σ ≤ preparationError k P ρ := by
  obtain ⟨F, hF, he⟩ := h
  have hz : F.applyState ρ = σ := by
    apply State.ext
    apply sub_eq_zero.mp
    apply (traceNorm_eq_zero_iff _).mp
    exact le_antisymm he (traceNorm_nonneg _)
  obtain ⟨Q, _, hQ⟩ := reliabilityPostprocess ρ P hF
  rw [hz] at hQ
  exact ⟨Q, hQ⟩

theorem reliabilityAchievable_add (h : ConversionStep t 0 ρ σ) {r : ℝ≥0∞}
    (hr : achievablePrepRate ρ r) : achievablePrepRate σ (r + t) := by
  obtain ⟨k, P, he, hb⟩ := hr
  choose Q hQ using fun n ↦ reliabilityExactPostprocess (reliabilityExactCopies h n) (P n)
  refine ⟨fun n ↦ k n + t*n, Q, squeeze_zero (fun n ↦ preparationError_nonneg _ _ _) hQ he, ?_⟩
  filter_upwards [hb] with n hn
  rw [Nat.cast_add, Nat.cast_mul, add_mul]
  exact add_le_add_left hn _

/-- Every exact adaptive conversion costing t Bell pairs raises the asymptotic
preparation cost by at most t per copy. -/
theorem entanglementCost_le_add_of_conversion (h : ConversionStep t 0 ρ σ) :
    entanglementCost σ ≤ entanglementCost ρ + t := by
  rw [entanglementCost_eq_sInf ρ, sInf_eq_iInf', ENNReal.iInf_add]
  exact le_iInf fun r ↦ entanglementCost_le_of_achievablePrepRate
    (reliabilityAchievable_add h r.property)

/-- In particular, giving the two parties access to a fresh physical Bell register
has at most the size of that register as its entanglement cost. -/
theorem entanglementCost_appendBell_le (ρ : State (a × b)) (t : ℕ) :
    entanglementCost ((appendBellResource t).applyState ρ) ≤ entanglementCost ρ + t := by
  apply entanglementCost_le_add_of_conversion
  let A := Equiv.refl (a × BellHalf t)
  let B := Equiv.refl (b × BellHalf t)
  let T : MultiRoundLOCC (a × BellHalf t) (b × BellHalf t) (a × BellHalf t) (b × BellHalf t) :=
    .terminal (Channel.reindex A) (Channel.reindex B)
  refine ⟨_, protocolEffectiveChannel_realizable T, ?_⟩
  have he : (protocolEffectiveChannel t T).applyState ρ = (appendBellResource t).applyState ρ := by
    rw [protocolEffectiveChannel, Channel.applyState_comp]
    change ((Channel.reindex A).prod (Channel.reindex B)).applyState
      ((appendBellResource t).applyState ρ) = _
    rw [reindex_prod_eq_prodCongr, Channel.reindex_applyState]
    apply State.ext
    rfl
  rw [he]
  simp

end Decoupling.LOCC
