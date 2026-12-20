import Decoupling.LOCC.MixedRepairMarginal

/-!
# The marginal conversion rate is the reciprocal preparation cost

There is no distillation, decoupling or correction hypothesis here. Repeating
a fixed marginal protocol keeps the worst single-pair error unchanged.
-/

open scoped Topology ENNReal
open Filter QIT

namespace Decoupling.LOCC
noncomputable section

variable {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  {σ : State (c × d)}

/-- Choose one tree per output length by approximating the infimum. No
compactness or attainment of the optimum is required. -/
private theorem diagonal {α : ℕ → Type 1} (D : ∀ n, α n) (f : ∀ n, α n → ℝ)
    (hf : ∀ n P, 0 ≤ f n P)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ P, f n P ≤ ε) :
    ∃ P : ∀ n, α n, Tendsto (fun n ↦ f n (P n)) atTop (𝓝 0) := by
  let e n := sInf (Set.range (f n))
  have hδ (n : ℕ) : e n < e n + 1 / ((n+1 : ℕ) : ℝ) := lt_add_of_pos_right _ (by positivity)
  have hs n : ∃ P, f n P < e n + 1 / ((n+1 : ℕ) : ℝ) := by
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ :=
      exists_lt_of_csInf_lt (show (Set.range (f n)).Nonempty from ⟨_, D n, rfl⟩) (hδ n)
    exact ⟨P, hP⟩
  choose P hP using hs
  refine ⟨P, tendsto_order.mpr ⟨fun x hx ↦ Eventually.of_forall fun n ↦
    hx.trans_le (hf n _), fun ε hε ↦ ?_⟩⟩
  have ht : Tendsto (fun n : ℕ ↦ 1 / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  filter_upwards [he _ (half_pos hε), ht.eventually (Iio_mem_nhds (half_pos hε))] with n hn hsmall
  obtain ⟨Q, hQ⟩ := hn
  have hinf : e n ≤ f n Q := csInf_le
    (show BddBelow (Set.range (f n)) from ⟨0, by rintro _ ⟨R, rfl⟩; exact hf n R⟩)
    ⟨Q, rfl⟩
  exact (hP n).trans_le ((add_le_add (hinf.trans hQ) (le_of_lt hsmall)).trans_eq (add_halves ε))

/-- At any strict subrate of marginal conversion, Bell budgets rounded down
from the reciprocal suffice at all output lengths. -/
theorem achievableMarginalPrepRate_inv_of_lt {r : ℝ} (hr : 0 < r)
    (hs : ENNReal.ofReal r < conversionRateMarginal phi2State σ) :
    achievableMarginalPrepRate σ (ENNReal.ofReal r)⁻¹ := by
  obtain ⟨t, _, hrt', ht⟩ := ENNReal.lt_iff_exists_real_btwn.mp hs
  have hrt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hrt'
  let B (n : ℕ) := ⌊r⁻¹ * (n : ℝ)⌋₊
  have he (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∃ P, marginalPreparationError n (B n) σ P ≤ ε := by
    obtain ⟨m, q, P, _, hq, hmq, herr⟩ :=
      exists_marginal_block_of_lt (hr.trans hrt) ht hε
    filter_upwards [(MixedMarginalBlock.of_protocol P herr.le).tile hq hr hrt hmq] with n hn
    exact hn.preparation le_rfl
  obtain ⟨P, hp⟩ := diagonal
    (fun n ↦ identityProtocol (a := TensorPower c n) (b := TensorPower d n) (B n))
    (fun n ↦ marginalPreparationError n (B n) σ)
    (fun n ↦ marginalPreparationError_nonneg n (B n) σ) he
  refine ⟨B, P, hp, ?_⟩
  filter_upwards with n
  have h := ENNReal.ofReal_le_ofReal
    (show (B n : ℝ) ≤ r⁻¹ * (n : ℝ) from Nat.floor_le (by positivity))
  rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (inv_pos.mpr hr).le,
    ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_natCast] at h
  exact h

/-- Unconditional marginal reciprocal identification, including infinite
conversion rate and zero preparation cost. -/
theorem conversionRateMarginal_phi2_eq_inv (σ : State (c × d)) :
    conversionRateMarginal phi2State σ = (marginalPreparationCost σ)⁻¹ := by
  refine le_antisymm ?_ (inv_marginalPreparationCost_le_rate σ)
  by_contra! hlt
  obtain ⟨r, _, hr, hs⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have h := achievableMarginalPrepRate_inv_of_lt (ENNReal.ofReal_pos.mp (zero_le.trans_lt hr)) hs
  exact (ENNReal.inv_lt_iff_inv_lt.mp hr).not_ge (sInf_le h)

end
end Decoupling.LOCC
