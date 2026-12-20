import Decoupling.LOCC.ExactInfimumCompact
import Decoupling.LOCC.ExactInfimumComponent
import Decoupling.LOCC.ReliabilityConverse

/-! # Fixed-block lower bound for the infimum error

The remark after Proposition `sm:prop:exact` uses a weight fixed before choosing
the block length. Even the binary extension can be fixed before the protocol.
Only the bounded Schmidt-number class is optimized over a compact set.
-/

open QIT
open scoped ComplexOrder MatrixOrder

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A single flagged extension tests every protocol at the given budget.
The minimizing state need not be an attainable output. -/
theorem exists_binary_schmidtNumber_gap (ρ σ : State (a × b)) (budget : ℕ)
    {w : ℝ} (hw : 0 < w) (hle : (w : ℂ) • σ.matrix ≤ ρ.matrix)
    (hs : schmidtNumber σ ≤ 1) (hD : 2 ^ budget < schmidtNumber ρ) :
    ∃ ξ : State (a × b), schmidtNumber ξ ≤ 2 ^ budget ∧
      0 < traceNorm (ξ.matrix - ρ.matrix) ∧
      (∀ η : State (a × b), schmidtNumber η ≤ 2 ^ budget →
        traceNorm (ξ.matrix - ρ.matrix) ≤ traceNorm (η.matrix - ρ.matrix)) ∧
      ∃ τ : State (Fin 2 × (a × b)), τ.marginalB = ρ ∧
        ∀ P : MultiRoundLOCC (a × BellHalf budget) (b × BellHalf budget) a b,
          w * traceNorm (ξ.matrix - ρ.matrix) ≤
            extensionError (effectiveChannel budget P) ρ τ := by
  have hσ : schmidtNumber σ ≤ 2 ^ budget := hs.trans (Nat.one_le_pow _ _ (by decide))
  obtain ⟨ξ, hξ, hpos, hmin⟩ := exists_positive_schmidtNumber_min ρ ⟨σ, hσ⟩ hD
  refine ⟨ξ, hξ, hpos, hmin, flaggedExtension ρ w σ.matrix hw.le σ.pos hle,
    flaggedExtension_marginalB ρ w σ.matrix hw.le σ.pos hle, fun P ↦ ?_⟩
  let R := effectiveChannel budget P
  have hη : schmidtNumber (R.applyState σ) ≤ 2 ^ budget :=
    (schmidtNumber_effectiveChannel_applyState_le budget P σ).trans
      ((Nat.mul_le_mul_left _ hs).trans_eq (mul_one _))
  have herr := traceNorm_map_sub_le_of_flagged R ρ hw σ.pos hle
  rw [σ.trace_eq_one, Complex.one_re, Complex.ofReal_one, one_smul] at herr
  exact (le_inv_mul_iff₀ hw).mp ((hmin _ hη).trans herr)

/-- The quantitative fixed-block bound. The same positive weight works for
every block length and every budget below the Schmidt-number threshold. -/
theorem exists_weighted_iidOperationalError_lower (ρ : State (a × b))
    (hprod : HasProductVectorInSupport ρ) :
    ∃ w : ℝ, 0 < w ∧ ∀ n budget : ℕ,
      2 ^ budget < schmidtNumber (ρ.tensorPowerBipartite n) →
      ∃ ξ : State (TensorPower a n × TensorPower b n), schmidtNumber ξ ≤ 2 ^ budget ∧
        0 < traceNorm (ξ.matrix - (ρ.tensorPowerBipartite n).matrix) ∧
        (∀ η : State (TensorPower a n × TensorPower b n), schmidtNumber η ≤ 2 ^ budget →
          traceNorm (ξ.matrix - (ρ.tensorPowerBipartite n).matrix) ≤
            traceNorm (η.matrix - (ρ.tensorPowerBipartite n).matrix)) ∧
        w ^ n * traceNorm (ξ.matrix - (ρ.tensorPowerBipartite n).matrix) ≤
          iidOperationalError n budget ρ := by
  obtain ⟨σ, w, hw, hs, hle⟩ := exists_weighted_schmidtNumber_one ρ hprod
  refine ⟨w, hw, fun n budget hD ↦ ?_⟩
  have hs' : schmidtNumber (σ.tensorPowerBipartite n) ≤ 1 := by
    simpa [hs] using schmidtNumber_tensorPowerBipartite_le_pow σ n
  obtain ⟨ξ, hξ, hpos, hmin, τ, hτ, hbound⟩ := exists_binary_schmidtNumber_gap
    _ _ budget (pow_pos hw n) (weighted_tensorPowerBipartite_le hw.le hle n) hs' hD
  refine ⟨ξ, hξ, hpos, hmin, le_operationalError _ _ fun P ↦ ?_⟩
  exact (hbound P).trans (extensionError_le_canonicalPurificationError _ _ _ hτ)

/-- The infimum of errors is strictly positive at any smaller budget. -/
theorem iidOperationalError_pos_of_lt_exactBellBudget (ρ : State (a × b))
    (hprod : HasProductVectorInSupport ρ) {n budget : ℕ} (hb : budget < exactBellBudget ρ n) :
    0 < iidOperationalError n budget ρ := by
  rw [exactBellBudget_eq_ceilLog2_schmidtNumber ρ n hprod, ← not_le, ceilLog2_le_iff,
    not_le] at hb
  obtain ⟨w, hw, h⟩ := exists_weighted_iidOperationalError_lower ρ hprod
  obtain ⟨ξ, _, hpos, _, he⟩ := h n budget hb
  exact (mul_pos (pow_pos hw n) hpos).trans_le he

/-- The exact preparation threshold also characterizes the operational infimum. -/
theorem iidOperationalError_eq_zero_iff_exactBellBudget_le (ρ : State (a × b))
    (hprod : HasProductVectorInSupport ρ) (n budget : ℕ) :
    iidOperationalError n budget ρ = 0 ↔ exactBellBudget ρ n ≤ budget := by
  constructor
  · intro he
    exact le_of_not_gt fun h ↦ (iidOperationalError_pos_of_lt_exactBellBudget ρ hprod h).ne' he
  · intro hb
    rw [exactBellBudget_eq_ceilLog2_schmidtNumber ρ n hprod, ceilLog2_le_iff] at hb
    exact operationalError_eq_zero_of_schmidtNumber_le_two_pow budget _ hb

/-- In particular, a zero infimum here is attained by a physical protocol. -/
theorem iidOperationalError_eq_zero_iff_zeroErrorBudget (ρ : State (a × b))
    (hprod : HasProductVectorInSupport ρ) (n budget : ℕ) :
    iidOperationalError n budget ρ = 0 ↔ ZeroErrorBudget ρ n budget := by
  rw [iidOperationalError_eq_zero_iff_exactBellBudget_le ρ hprod]
  constructor
  · intro hb
    rw [exactBellBudget_eq_ceilLog2_schmidtNumber ρ n hprod, ceilLog2_le_iff] at hb
    exact exists_protocolError_eq_zero_of_schmidtNumber_le_two_pow budget _ hb
  · rintro ⟨P, hP⟩
    exact le_exactBellBudget ρ n P hP

end
end Decoupling.LOCC
