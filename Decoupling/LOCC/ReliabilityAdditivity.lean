import Decoupling.LOCC.ReliabilityBell
import Decoupling.LOCC.ReliabilityBlocks
import Decoupling.LOCC.ReliabilityBounds

/-! # Identical-copy additivity and the reliability converse under Winter continuity

The direct inequality uses the subsequence of multiples. In reverse, prepare one
extra block past the quotient and discard all surplus copies by local channels.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology
open Filter QIT Matrix

namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private theorem group_rate (ρ : State (a × b)) {k : ℕ} (hk : 0 < k)
    {r : ℝ≥0∞} (h : achievablePrepRate ρ r) :
    achievablePrepRate (ρ.tensorPowerBipartite k) (k * r) := by
  obtain ⟨b, P, he, hb⟩ := h
  have ht : Tendsto (fun n : ℕ ↦ k*n) atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro n
    exact Nat.le_mul_of_pos_left n hk
  choose Q hQ using fun n ↦ reliabilityExactPostprocess (reliabilityGroup ρ k n) (P (k*n))
  refine ⟨fun n ↦ b (k*n), Q, squeeze_zero (fun n ↦ preparationError_nonneg _ _ _) hQ
    (he.comp ht), ?_⟩
  filter_upwards [ht.eventually hb] with n hn
  simpa only [Nat.cast_mul, ← mul_assoc, mul_comm r (k : ℝ≥0∞)] using hn

private theorem ungroup_rate (ρ : State (a × b)) {k : ℕ} (hk : 0 < k)
    {r : ℝ≥0∞} (h : achievablePrepRate (ρ.tensorPowerBipartite k) r) :
    entanglementCost ρ ≤ r / k := by
  by_cases hf : r = ⊤
  · rw [hf, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)]
    exact le_top
  obtain ⟨b, P, he, hb⟩ := h
  let q := fun n : ℕ ↦ n / k + 1
  have ht : Tendsto q atTop atTop := by
    refine tendsto_atTop.2 fun m ↦ ?_
    filter_upwards [eventually_ge_atTop (m*k)] with n hn
    exact ((Nat.le_div_iff_mul_le hk).mpr hn).trans (Nat.le_succ _)
  have trim (n : ℕ) : ConversionStep 0 0 ((ρ.tensorPowerBipartite k).tensorPowerBipartite (q n))
      (ρ.tensorPowerBipartite n) := by
    have hn : n ≤ k * q n := by
      rw [Nat.mul_comm]
      exact ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (n / k))).le
    simpa using (reliabilityUngroup ρ k (q n)).trans (reliabilityTrim ρ hn)
  choose Q hQ using fun n ↦ reliabilityExactPostprocess (trim n) (P (q n))
  have herr : Tendsto (fun n ↦ preparationError (b (q n)) (Q n) (ρ.tensorPowerBipartite n))
      atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ preparationError_nonneg _ _ _) hQ (he.comp ht)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h0 := div_nonneg ENNReal.toReal_nonneg hk'.le (a := r.toReal)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hrate : ENNReal.ofReal (r.toReal / k + (ε : ℝ)) = r / k + (ε : ℝ≥0∞) := by
    rw [ENNReal.ofReal_add h0 hε'.le, ENNReal.ofReal_div_of_pos hk',
      ENNReal.ofReal_toReal hf, ENNReal.ofReal_natCast]
    simp
  rw [← hrate]
  apply entanglementCost_le_of_protocols_ofReal (budget := fun n ↦ b (q n)) (P := Q)
    herr (add_nonneg h0 hε'.le)
  obtain ⟨m, hm⟩ := exists_nat_gt (r.toReal / (ε : ℝ))
  filter_upwards [ht.eventually hb, eventually_ge_atTop m] with n hn hmn
  have heps : r.toReal ≤ ε * (n : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε').mp (hm.le.trans (by exact_mod_cast hmn))
  have hquot : ((n / k : ℕ) : ℝ) ≤ n / (k : ℝ) :=
    (le_div_iff₀ hk').mpr (by exact_mod_cast Nat.div_mul_le_self n k)
  have hreal : (b (q n) : ℝ) ≤ r.toReal * (q n : ℝ) := by
    simpa using ENNReal.toReal_mono (ENNReal.mul_ne_top hf (ENNReal.natCast_ne_top _)) hn
  calc
    _ ≤ r.toReal * (q n : ℝ) := hreal
    _ ≤ r.toReal * (n / (k : ℝ) + 1) := by
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      simpa [q] using add_le_add_left hquot (1 : ℝ)
    _ ≤ _ := by
      rw [mul_add, mul_one, add_mul, ← mul_div_assoc, div_mul_eq_mul_div]
      exact add_le_add_right heps _

/-- Exact identical-copy additivity of the operational infimum. -/
theorem entanglementCost_tensorPowerBipartite (ρ : State (a × b)) (k : ℕ) (hk : 1 ≤ k) :
    entanglementCost (ρ.tensorPowerBipartite k) = (k : ℝ≥0∞) * entanglementCost ρ := by
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hkt := ENNReal.natCast_ne_top k
  apply le_antisymm
  · rw [entanglementCost_eq_sInf ρ, sInf_eq_iInf', ENNReal.mul_iInf_of_ne hk0 hkt]
    exact le_iInf fun r ↦ entanglementCost_le_of_achievablePrepRate (group_rate ρ hk r.property)
  · apply le_entanglementCost
    intro r hr
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl hk0) (.inl hkt)]
    exact ungroup_rate ρ hk hr

/-- The remaining continuity input of the converse. -/
def ReliabilityWinter (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    Prop :=
  ∀ (n : ℕ) (σ τ : State (TensorPower a n × TensorPower b n)),
    |(entanglementCost σ).toReal - (entanglementCost τ).toReal| ≤
      winterBound (min (Fintype.card a) (Fintype.card b)) n (winterX σ τ)

theorem reliabilityCostProperties_of_winter (h : ReliabilityWinter a b) :
    ReliabilityCostProperties a b where
  copies := entanglementCost_tensorPowerBipartite
  mono := fun _ ↦ reliabilityEffective_mono
  bell := fun _ k σ ↦ entanglementCost_appendBell_le σ k
  winter := h

theorem reliabilityRate_ge_of_winter (ρ : State (a × b)) (h : ReliabilityWinter a b)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ENNReal.ofReal (reliabilityCost ρ γ) ≤ reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2)) := by
  rw [← converseCost_eq_reliabilityCost]
  exact converseCostHypothesis_of_costProperties ρ (reliabilityCostProperties_of_winter h) γ hγ

end Decoupling.LOCC
