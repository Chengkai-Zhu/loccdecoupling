import Decoupling.LOCC.SignCorrectionState
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Overflow probability by the potential

This module proves the scalar overflow estimates of the adaptive
sign-correction loop (issues #39–#41, hSim task T5):

* `om_le_potential`: the overflow weight `om` is bounded by the potential
  `∑ h ∈ S, 2^{-alive h} · mgf h + 2^{-tele} · mgfTel` for every finite set of
  groups `S` which is downward closed inside `ℕ≥1` on the groups of the gate
  list (design decision C2).
* `mgf_le_prod`, `mgf_root_le` and `mgfTel_root_le`: the per-gate product
  bounds for the exponential moments, with no hypothesis on the head gate
  (design decision D10) and using `List.prod` for the product over the tail.
* `overflow_root_le`: at the root state of `rootState M gates`, with
  `M ≥ m0 = 1/32`, `M = gateAngleSum gates + log₂ (1/δ)` and `0 < δ < 2`
  (design decision C3), the overflow weight is at most `δ/4`. The
  real-analytic part (geometric series, `1 + u ≤ exp u`,
  `exp u ≤ 2^{u / ln 2}`, and the final arithmetic) is isolated in three
  helper lemmas so that the numerical constants can be changed in one place.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix

open QIT

namespace Decoupling.LOCC

noncomputable section

/-! ## Elementary helpers -/

private theorem one_le_two_pow (n : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ n :=
  one_le_pow₀ (by norm_num)

private theorem half_pow_pos (n : ℕ) : (0 : ℝ) < (1 / 2 : ℝ) ^ n :=
  pow_pos (by norm_num) n

private theorem half_pow_eq_iff {a b : ℕ} :
    (1 / 2 : ℝ) ^ a = (1 / 2 : ℝ) ^ b ↔ a = b :=
  (pow_right_injective₀ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≠ 1)).eq_iff

private theorem half_pow_sub_one {a : ℕ} (ha : 1 ≤ a) :
    (1 / 2 : ℝ) ^ (a - 1) = 2 * (1 / 2 : ℝ) ^ a := by
  have hpow : (1 / 2 : ℝ) ^ a = (1 / 2 : ℝ) ^ (a - 1) * (1 / 2) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega]
    rw [pow_succ]
  rw [hpow]
  ring

private theorem half_pow_eq_two_rpow_neg (n : ℕ) :
    (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div_pow,
    one_div]

/-- The potential of `om_le_potential` for a finite set of groups `S`. -/
private def overflowPotential {a b : Type} {m : ℕ} (S : Finset ℕ) (st : LoopState a b m) : ℝ :=
  ∑ h ∈ S, (1 / 2 : ℝ) ^ st.cfg.alive h * mgf h st + (1 / 2 : ℝ) ^ st.cfg.tele * mgfTel st

/-! ## Group arithmetic of the requested angle -/

/-- The requested angle is the doubled gate angle at the current stage. -/
private theorem theta_eq_correction {a b : Type} {m : ℕ} (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (h : st.gates = g :: gs) :
    st.theta = (2 : ℝ) ^ st.stage * g.1 := by
  simp [LoopState.theta, h, correctionAngle]

private theorem abs_theta_eq {a b : Type} {m : ℕ} (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (h : st.gates = g :: gs) :
    |st.theta| = (2 : ℝ) ^ st.stage * |g.1| := by
  rw [theta_eq_correction st h, abs_mul, abs_of_pos (pow_pos (by norm_num) _)]

private theorem gate_ne_zero_of_theta_ne_zero {a b : Type} {m : ℕ} (st : LoopState a b m)
    {g : Gate a b} {gs : List (Gate a b)} (h : st.gates = g :: gs) (h0 : st.theta ≠ 0) :
    g.1 ≠ 0 := by
  intro hz
  apply h0
  rw [theta_eq_correction st h, hz, mul_zero]

/-- On a weak-angle request (`0 < |θ| ≤ 1/2`) the stage is strictly smaller than
the group of the gate angle, so `groupOf_doubling` applies. -/
private theorem stage_lt_groupOf {a b : Type} {m : ℕ} (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (h : st.gates = g :: gs) (h0 : st.theta ≠ 0)
    (h1 : |st.theta| ≤ 1 / 2) :
    st.stage < groupOf g.1 := by
  have hx0 : 0 < |g.1| := by
    have hpos : 0 < |st.theta| := abs_pos.2 h0
    rw [abs_theta_eq st h] at hpos
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) st.stage]
  have hle : (2 : ℝ) ^ st.stage * |g.1| ≤ 1 / 2 := by
    have := h1
    rwa [abs_theta_eq st h] at this
  have hxle : |g.1| ≤ 1 / 2 := by
    calc |g.1| = 1 * |g.1| := by ring
      _ ≤ (2 : ℝ) ^ st.stage * |g.1| :=
        mul_le_mul_of_nonneg_right (one_le_two_pow _) (abs_nonneg _)
      _ ≤ 1 / 2 := hle
  by_contra hcon
  have hge : groupOf g.1 ≤ st.stage := not_lt.1 hcon
  have hspec := (groupOf_spec hx0 (hxle.trans (by norm_num))).1
  have hmul : (2 : ℝ) ^ st.stage * (1 / 2 : ℝ) ^ (groupOf g.1 + 1) <
      (2 : ℝ) ^ st.stage * |g.1| :=
    mul_lt_mul_of_pos_left hspec (pow_pos (by norm_num) _)
  have hprod : (1 / 2 : ℝ) ≤
      (2 : ℝ) ^ st.stage * (1 / 2 : ℝ) ^ (groupOf g.1 + 1) := by
    have h2G : (2 : ℝ) ^ groupOf g.1 * (1 / 2 : ℝ) ^ groupOf g.1 = 1 := by
      rw [← mul_pow]
      norm_num
    have hs : st.stage = groupOf g.1 + (st.stage - groupOf g.1) := by omega
    have hk : (1 : ℝ) ≤ (2 : ℝ) ^ (st.stage - groupOf g.1) := one_le_two_pow _
    rw [hs, pow_add, pow_succ]
    calc (1 / 2 : ℝ)
        = (2 : ℝ) ^ groupOf g.1 * (1 / 2 : ℝ) ^ groupOf g.1 * 1 * (1 / 2) := by
          rw [h2G]; ring
      _ ≤ (2 : ℝ) ^ groupOf g.1 * (1 / 2 : ℝ) ^ groupOf g.1 *
            (2 : ℝ) ^ (st.stage - groupOf g.1) * (1 / 2) := by
          rw [h2G]
          nlinarith [hk]
      _ = (2 : ℝ) ^ groupOf g.1 * (2 : ℝ) ^ (st.stage - groupOf g.1) *
            ((1 / 2 : ℝ) ^ groupOf g.1 * (1 / 2)) := by ring
  linarith

/-- On a weak-angle request, the requested group is `groupOf x - stage`. -/
private theorem groupOf_theta_eq {a b : Type} {m : ℕ} (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (h : st.gates = g :: gs) (h0 : st.theta ≠ 0)
    (h1 : |st.theta| ≤ 1 / 2) :
    groupOf st.theta = groupOf g.1 - st.stage := by
  have hlt := stage_lt_groupOf st h h0 h1
  have hx0 : 0 < |g.1| := by
    have hpos : 0 < |st.theta| := abs_pos.2 h0
    rw [abs_theta_eq st h] at hpos
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) st.stage]
  have hxle : |g.1| ≤ 1 / 2 := by
    have hle : (2 : ℝ) ^ st.stage * |g.1| ≤ 1 / 2 := by
      have := h1
      rwa [abs_theta_eq st h] at this
    calc |g.1| = 1 * |g.1| := by ring
      _ ≤ (2 : ℝ) ^ st.stage * |g.1| :=
        mul_le_mul_of_nonneg_right (one_le_two_pow _) (abs_nonneg _)
      _ ≤ 1 / 2 := hle
  rw [theta_eq_correction st h]
  exact groupOf_doubling hx0 hxle hlt

/-! ## The potential inequality (C2) -/

/-- **C2**: `S` must be downward closed inside `ℕ≥1` on the groups of the gate list. -/
theorem om_le_potential {a b : Type} {m : ℕ} (st : LoopState a b m) (S : Finset ℕ)
    (hS : ∀ g ∈ st.gates, g.1 ≠ 0 → ∀ h : ℕ, 1 ≤ h → h ≤ groupOf g.1 → h ∈ S) :
    om st ≤ ∑ h ∈ S, (1 / 2 : ℝ) ^ st.cfg.alive h * mgf h st +
      (1 / 2 : ℝ) ^ st.cfg.tele * mgfTel st := by
  revert hS
  revert S
  apply om.induct (fun _ st => ∀ (S : Finset ℕ),
    (∀ g ∈ st.gates, g.1 ≠ 0 → ∀ h : ℕ, 1 ≤ h → h ≤ groupOf g.1 → h ∈ S) →
    om st ≤ ∑ h ∈ S, (1 / 2 : ℝ) ^ st.cfg.alive h * mgf h st +
      (1 / 2 : ℝ) ^ st.cfg.tele * mgfTel st)
  · -- empty gate list
    intro m st hg S hS
    rcases st with ⟨gates, stage, cfg⟩
    simp only at hg
    subst hg
    rw [om_nil stage cfg]
    have hsum : 0 ≤ ∑ h ∈ S, (1 / 2 : ℝ) ^ cfg.alive h *
        mgf h (⟨[], stage, cfg⟩ : LoopState a b m) := by
      apply Finset.sum_nonneg
      intro h _
      exact mul_nonneg (half_pow_pos _).le (by linarith [one_le_mgf h (⟨[], stage, cfg⟩ : LoopState a b m)])
    have htel : 0 ≤ (1 / 2 : ℝ) ^ cfg.tele *
        mgfTel (⟨[], stage, cfg⟩ : LoopState a b m) :=
      mul_nonneg (half_pow_pos _).le (by linarith [one_le_mgfTel (⟨[], stage, cfg⟩ : LoopState a b m)])
    linarith
  · -- zero requested angle
    intro m st g gs hg h0 ih S hS
    have hS' : ∀ g' ∈ (st.advance gs).gates, g'.1 ≠ 0 →
        ∀ h : ℕ, 1 ≤ h → h ≤ groupOf g'.1 → h ∈ S := by
      intro g' hg' hne h hh hle
      exact hS g' (by rw [hg]; exact List.mem_cons_of_mem g (by simpa [LoopState.advance] using hg'))
        hne h hh hle
    have hIH := ih S hS'
    rw [om_zero_angle st h0 hg]
    have hΦ : overflowPotential S (st.advance gs) = overflowPotential S st := by
      unfold overflowPotential
      congr 1
      · apply Finset.sum_congr rfl
        intro h _
        rw [mgf_zero_angle h st h0 hg]
        rfl
      · rw [mgfTel_zero_angle st h0 hg]
        rfl
    change om (st.advance gs) ≤ overflowPotential S st
    rw [← hΦ]
    exact hIH
  · -- weak-angle stage node
    intro m st g gs hg h0 h1 q hq ih1 ih2 S hS
    have hgne : g.1 ≠ 0 := gate_ne_zero_of_theta_ne_zero st hg h0
    have hgrp : groupOf st.theta = groupOf g.1 - st.stage := groupOf_theta_eq st hg h0 h1
    have hhpos : 1 ≤ groupOf st.theta := groupOf_pos (abs_pos.2 h0) h1
    have hhle : groupOf st.theta ≤ groupOf g.1 := by rw [hgrp]; exact Nat.sub_le _ _
    have hmem : groupOf st.theta ∈ S :=
      hS g (by rw [hg]; exact List.mem_cons_self) hgne _ hhpos hhle
    have hqang : st.cfg.ang q = (1 / 2 : ℝ) ^ groupOf st.theta :=
      SlotCfg.findGroup_some hq
    have hS1 : ∀ g' ∈ ((st.consume q).advance gs).gates, g'.1 ≠ 0 →
        ∀ h : ℕ, 1 ≤ h → h ≤ groupOf g'.1 → h ∈ S := by
      intro g' hg' hne h hh hle
      have hg'' : g' ∈ gs := by simpa [LoopState.consume, LoopState.advance] using hg'
      have hmem' : g' ∈ g :: gs := List.mem_cons_of_mem g hg''
      exact hS g' (by rwa [hg]) hne h hh hle
    have hS2 : ∀ g' ∈ ((st.consume q).double).gates, g'.1 ≠ 0 →
        ∀ h : ℕ, 1 ≤ h → h ≤ groupOf g'.1 → h ∈ S := by
      intro g' hg' hne h hh hle
      exact hS g' (by simpa [LoopState.consume, LoopState.double] using hg') hne h hh hle
    have hIH1 : om ((st.consume q).advance gs) ≤
        overflowPotential S ((st.consume q).advance gs) := ih1 S hS1
    have hIH2 : om ((st.consume q).double) ≤
        overflowPotential S ((st.consume q).double) := ih2 S hS2
    rw [om_stage st h0 h1 hg hq]
    refine le_trans (div_le_div_of_nonneg_right (add_le_add hIH1 hIH2) (by norm_num)) ?_
    have halive1 : ∀ h : ℕ, ((st.consume q).advance gs).cfg.alive h =
        st.cfg.alive h - (if groupOf st.theta = h then 1 else 0) := by
      intro h
      change (st.cfg.consume q).alive h = _
      rw [SlotCfg.consume_alive]
      have hcond : (st.cfg.ang q = (1 / 2 : ℝ) ^ h) ↔
          groupOf st.theta = h := by
        rw [hqang, half_pow_eq_iff]
      by_cases hh : groupOf st.theta = h
      · rw [ite_eq_left (hcond.2 hh), ite_eq_left hh]
      · rw [ite_eq_right (fun hc => hh (hcond.1 hc)), ite_eq_right hh]
    have halive2 : ∀ h : ℕ, ((st.consume q).double).cfg.alive h =
        st.cfg.alive h - (if groupOf st.theta = h then 1 else 0) := by
      intro h
      change (st.cfg.consume q).alive h = _
      rw [SlotCfg.consume_alive]
      have hcond : (st.cfg.ang q = (1 / 2 : ℝ) ^ h) ↔
          groupOf st.theta = h := by
        rw [hqang, half_pow_eq_iff]
      by_cases hh : groupOf st.theta = h
      · rw [ite_eq_left (hcond.2 hh), ite_eq_left hh]
      · rw [ite_eq_right (fun hc => hh (hcond.1 hc)), ite_eq_right hh]
    have hcomb : (overflowPotential S ((st.consume q).advance gs) +
        overflowPotential S ((st.consume q).double)) / 2 = overflowPotential S st := by
      unfold overflowPotential
      have hsum_eq : (∑ h ∈ S, (1 / 2 : ℝ) ^ ((st.consume q).advance gs).cfg.alive h *
            mgf h ((st.consume q).advance gs)) +
          (∑ h ∈ S, (1 / 2 : ℝ) ^ ((st.consume q).double).cfg.alive h *
            mgf h ((st.consume q).double)) =
          2 * ∑ h ∈ S, (1 / 2 : ℝ) ^ st.cfg.alive h * mgf h st := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h hh
        have hm := mgf_stage h st h0 h1 hg hq
        by_cases hgh : groupOf st.theta = h
        · have hpow := half_pow_sub_one (a := st.cfg.alive h) (by
            have hqmem : q ∈ Finset.univ.filter
                (fun i : Fin st.cfg.k => st.cfg.ang i = (1 / 2 : ℝ) ^ h) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hqang, hgh]
            exact Finset.card_pos.2 ⟨q, hqmem⟩)
          have hm' : mgf h st = mgf h ((st.consume q).advance gs) +
              mgf h ((st.consume q).double) := by
            rw [hm]
            have : (if groupOf st.theta = h then (1 : ℕ) else 0) = 1 := ite_eq_left hgh
            rw [this, pow_one]
            ring
          rw [halive1 h, halive2 h, ite_eq_left hgh, hm', hpow]
          ring
        · have hm' : mgf h st = (mgf h ((st.consume q).advance gs) +
              mgf h ((st.consume q).double)) / 2 := by
            rw [hm]
            have : (if groupOf st.theta = h then (1 : ℕ) else 0) = 0 := ite_eq_right hgh
            rw [this, pow_zero, one_mul]
          rw [halive1 h, halive2 h, ite_eq_right hgh, Nat.sub_zero, hm']
          ring
      have htel_eq : (1 / 2 : ℝ) ^ ((st.consume q).advance gs).cfg.tele *
            mgfTel ((st.consume q).advance gs) +
          (1 / 2 : ℝ) ^ ((st.consume q).double).cfg.tele *
            mgfTel ((st.consume q).double) =
          2 * ((1 / 2 : ℝ) ^ st.cfg.tele * mgfTel st) := by
        have hmt := mgfTel_stage st h0 h1 hg hq
        change (1 / 2 : ℝ) ^ st.cfg.tele *
            mgfTel ((st.consume q).advance gs) +
          (1 / 2 : ℝ) ^ st.cfg.tele *
            mgfTel ((st.consume q).double) = _
        rw [hmt]
        ring
      linarith [hsum_eq, htel_eq]
    rw [hcomb]
    exact le_rfl
  · -- weak-angle overflow leaf
    intro m st g gs hg h0 h1 hqnone S hS
    have hgne : g.1 ≠ 0 := gate_ne_zero_of_theta_ne_zero st hg h0
    have hgrp : groupOf st.theta = groupOf g.1 - st.stage := groupOf_theta_eq st hg h0 h1
    have hhpos : 1 ≤ groupOf st.theta := groupOf_pos (abs_pos.2 h0) h1
    have hhle : groupOf st.theta ≤ groupOf g.1 := by rw [hgrp]; exact Nat.sub_le _ _
    have hmem : groupOf st.theta ∈ S :=
      hS g (by rw [hg]; exact List.mem_cons_self) hgne _ hhpos hhle
    have halive : st.cfg.alive (groupOf st.theta) = 0 := by
      rw [SlotCfg.alive, Finset.card_eq_zero]
      rw [Finset.filter_eq_empty_iff]
      intro i _
      exact SlotCfg.findGroup_none hqnone i
    rw [om_overflow_weak st h0 h1 hg hqnone]
    have hnonneg : ∀ h ∈ S, 0 ≤ (1 / 2 : ℝ) ^ st.cfg.alive h * mgf h st := by
      intro h _
      exact mul_nonneg (half_pow_pos _).le (by linarith [one_le_mgf h st])
    have hle_sum : (1 / 2 : ℝ) ^ st.cfg.alive (groupOf st.theta) *
        mgf (groupOf st.theta) st ≤
        ∑ h ∈ S, (1 / 2 : ℝ) ^ st.cfg.alive h * mgf h st :=
      Finset.single_le_sum hnonneg hmem
    have hterm : (1 / 2 : ℝ) ^ st.cfg.alive (groupOf st.theta) *
        mgf (groupOf st.theta) st = mgf (groupOf st.theta) st := by
      rw [halive, pow_zero, one_mul]
    have htel : 0 ≤ (1 / 2 : ℝ) ^ st.cfg.tele * mgfTel st :=
      mul_nonneg (half_pow_pos _).le (by linarith [one_le_mgfTel st])
    have hone : 1 ≤ mgf (groupOf st.theta) st := one_le_mgf _ st
    linarith
  · -- high-angle overflow leaf, register size zero
    intro g gs st h0 hnotle hg S hS
    have h1 : 1 / 2 < |st.theta| := not_le.1 hnotle
    have ht : st.cfg.tele = 0 := by
      have := st.cfg.hfit
      omega
    rw [om_overflow_tele st h1 hg ht]
    have hnonneg : ∀ h ∈ S, 0 ≤ (1 / 2 : ℝ) ^ st.cfg.alive h * mgf h st := by
      intro h _
      exact mul_nonneg (half_pow_pos _).le (by linarith [one_le_mgf h st])
    have hsum : 0 ≤ ∑ h ∈ S, (1 / 2 : ℝ) ^ st.cfg.alive h * mgf h st :=
      Finset.sum_nonneg hnonneg
    have htel : (1 / 2 : ℝ) ^ st.cfg.tele * mgfTel st = mgfTel st := by
      rw [ht, pow_zero, one_mul]
    have hone : 1 ≤ mgfTel st := one_le_mgfTel st
    linarith
  · -- high-angle overflow leaf, register size one
    intro g gs st h0 hnotle hg S hS
    have h1 : 1 / 2 < |st.theta| := not_le.1 hnotle
    have ht : st.cfg.tele = 0 := by
      have := st.cfg.hfit
      omega
    rw [om_overflow_tele st h1 hg ht]
    have hnonneg : ∀ h ∈ S, 0 ≤ (1 / 2 : ℝ) ^ st.cfg.alive h * mgf h st := by
      intro h _
      exact mul_nonneg (half_pow_pos _).le (by linarith [one_le_mgf h st])
    have hsum : 0 ≤ ∑ h ∈ S, (1 / 2 : ℝ) ^ st.cfg.alive h * mgf h st :=
      Finset.sum_nonneg hnonneg
    have htel : (1 / 2 : ℝ) ^ st.cfg.tele * mgfTel st = mgfTel st := by
      rw [ht, pow_zero, one_mul]
    have hone : 1 ≤ mgfTel st := one_le_mgfTel st
    linarith
  · -- high-angle node with a reserved Bell pair
    intro g gs m' st h0 hnotle hg ht ih S hS
    change st.cfg.tele = st.cfg.tele - 1 + 1 at ht
    have h1 : 1 / 2 < |st.theta| := not_le.1 hnotle
    have hS' : ∀ g' ∈ ((st.teleport ht).advance gs).gates, g'.1 ≠ 0 →
        ∀ h : ℕ, 1 ≤ h → h ≤ groupOf g'.1 → h ∈ S := by
      intro g' hg' hne h hh hle
      have hg'' : g' ∈ gs := by
        simpa [LoopState.teleport, LoopState.advance] using hg'
      have hmem' : g' ∈ g :: gs := List.mem_cons_of_mem g hg''
      exact hS g' (by rwa [hg]) hne h hh hle
    have hIH : om ((st.teleport ht).advance gs) ≤
        overflowPotential S ((st.teleport ht).advance gs) := ih S hS'
    rw [om_highAngle st h1 hg ht]
    refine le_trans hIH ?_
    have hmgf : ∀ h : ℕ, mgf h st = mgf h ((st.teleport ht).advance gs) := by
      intro h
      exact mgf_highAngle h st h1 hg ht
    have hmtel : mgfTel st = 2 * mgfTel ((st.teleport ht).advance gs) :=
      mgfTel_highAngle st h1 hg ht
    have halive : ∀ h : ℕ, st.cfg.alive h =
        ((st.teleport ht).advance gs).cfg.alive h := fun h => rfl
    have hctel : ((st.teleport ht).advance gs).cfg.tele = st.cfg.tele - 1 := rfl
    have hΦ : overflowPotential S st =
        overflowPotential S ((st.teleport ht).advance gs) := by
      unfold overflowPotential
      congr 1
      · apply Finset.sum_congr rfl
        intro h _
        rw [halive h, hmgf h]
      · rw [hmtel, hctel]
        have ha : 1 ≤ st.cfg.tele := by
          cases htel : st.cfg.tele with
          | zero => rw [htel] at ht; simp at ht
          | succ t => omega
        have hpow := half_pow_sub_one (a := st.cfg.tele) ha
        rw [hpow]
        ring
    change overflowPotential S ((st.teleport ht).advance gs) ≤ overflowPotential S st
    rw [hΦ]
  · -- high-angle overflow leaf with a reserved-size register but no Bell pair
    intro g gs m' st h0 hnotle hg hf S hS
    have h1 : 1 / 2 < |st.theta| := not_le.1 hnotle
    have ht : st.cfg.tele = 0 := by
      cases htel : st.cfg.tele with
      | zero => rfl
      | succ t =>
        exfalso
        apply hf
        change st.cfg.tele = st.cfg.tele - 1 + 1
        rw [htel]
        rfl
    rw [om_overflow_tele st h1 hg ht]
    have hnonneg : ∀ h ∈ S, 0 ≤ (1 / 2 : ℝ) ^ st.cfg.alive h * mgf h st := by
      intro h _
      exact mul_nonneg (half_pow_pos _).le (by linarith [one_le_mgf h st])
    have hsum : 0 ≤ ∑ h ∈ S, (1 / 2 : ℝ) ^ st.cfg.alive h * mgf h st :=
      Finset.sum_nonneg hnonneg
    have htel : (1 / 2 : ℝ) ^ st.cfg.tele * mgfTel st = mgfTel st := by
      rw [ht, pow_zero, one_mul]
    have hone : 1 ≤ mgfTel st := one_le_mgfTel st
    linarith

/-! ## Root bounds for the exponential moments -/

/-- The per-gate factor `1 + B_s(g, h)` of the `mgf` bound. -/
private def headBound (h s : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (h + 1 + s) * |x| * (if s ≤ groupOf x - h then 1 else 0)

private theorem headBound_zero (h : ℕ) (x : ℝ) :
    headBound h 0 x = (2 : ℝ) ^ (h + 1) * |x| := by
  unfold headBound
  rw [ite_eq_left (Nat.zero_le _)]
  simp

private theorem headBound_nonneg (h s : ℕ) (x : ℝ) : 0 ≤ headBound h s x := by
  unfold headBound
  have h1 : 0 ≤ (2 : ℝ) ^ (h + 1 + s) * |x| :=
    mul_nonneg (pow_nonneg (by norm_num) _) (abs_nonneg x)
  have h2 : 0 ≤ (if s ≤ groupOf x - h then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  exact mul_nonneg h1 h2

private theorem headBound_succ_le_two_mul (h s : ℕ) (x : ℝ) :
    headBound h (s + 1) x ≤ 2 * headBound h s x := by
  unfold headBound
  have hpow : (2 : ℝ) ^ (h + 1 + (s + 1)) = 2 * (2 : ℝ) ^ (h + 1 + s) := by
    rw [show h + 1 + (s + 1) = (h + 1 + s) + 1 by omega, pow_succ]
    ring
  rw [hpow]
  have hbase : 0 ≤ (2 : ℝ) ^ (h + 1 + s) * |x| :=
    mul_nonneg (pow_nonneg (by norm_num) _) (abs_nonneg x)
  have hind : (if s + 1 ≤ groupOf x - h then (1 : ℝ) else 0) ≤
      (if s ≤ groupOf x - h then 1 else 0) := by
    by_cases h1 : s + 1 ≤ groupOf x - h
    · have h2 : s ≤ groupOf x - h := by omega
      rw [ite_eq_left h1, ite_eq_left h2]
    · by_cases h2 : s ≤ groupOf x - h
      · rw [ite_eq_right h1, ite_eq_left h2]
        norm_num
      · rw [ite_eq_right h1, ite_eq_right h2]
  have hmul := mul_le_mul_of_nonneg_left hind hbase
  nlinarith [hmul]

private theorem one_le_headBound_of_groupOf_eq {h s : ℕ} {x : ℝ}
    (hx0 : 0 < |x|) (hxle : |x| ≤ 1) (hG : groupOf x = h + s) :
    1 ≤ headBound h s x := by
  unfold headBound
  have hpow : h + 1 + s = groupOf x + 1 := by omega
  have hsub : s ≤ groupOf x - h := by omega
  rw [hpow, ite_eq_left hsub, mul_one]
  have hspec := (groupOf_spec hx0 hxle).1
  have hmul := mul_lt_mul_of_pos_left hspec
    (pow_pos (show (0 : ℝ) < 2 by norm_num) (groupOf x + 1))
  have hone : (2 : ℝ) ^ (groupOf x + 1) * (1 / 2 : ℝ) ^ (groupOf x + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hone] at hmul
  linarith

private theorem one_le_mgfTailProd {a b : Type} (h : ℕ) (gs : List (Gate a b)) :
    1 ≤ (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod := by
  apply List.one_le_prod
  intro x hx
  obtain ⟨g', _, rfl⟩ := List.mem_map.1 hx
  have hnn : 0 ≤ (2 : ℝ) ^ (h + 1) * |g'.1| :=
    mul_nonneg (pow_nonneg (by norm_num) _) (abs_nonneg _)
  linarith

/-- **M3**: stated for a non-empty gate list, with `g.1` instead of the undeclared
`headAngle`. **D10**: no hypothesis on the gate list — a head gate with `|x| > 1/2`
takes the high-angle branch, where the head factor is `1` (§3.5). The product over
the tail is a `List.prod` (`∏ g' ∈ gs, …` does not elaborate for a `List`). -/
theorem mgf_le_prod {a b : Type} {m : ℕ} (h : ℕ) (hh : 1 ≤ h) (st : LoopState a b m)
    {g : Gate a b} {gs : List (Gate a b)} (hst : st.gates = g :: gs) :
    mgf h st ≤ (1 + (2 : ℝ) ^ (h + 1 + st.stage) * |g.1| *
        (if st.stage ≤ groupOf g.1 - h then 1 else 0)) *
      (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod := by
  have _ : 1 ≤ h := hh
  change mgf h st ≤ (1 + headBound h st.stage g.1) *
    (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod
  revert hst
  revert gs
  revert g
  apply mgf.induct (fun _ st => ∀ (g : Gate a b) (gs : List (Gate a b)),
    st.gates = g :: gs →
    mgf h st ≤ (1 + headBound h st.stage g.1) *
      (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod)
  · -- empty list
    intro m st hg g gs hst
    rw [hg] at hst
    cases hst
  · -- zero requested angle
    intro m st g0 gs0 hg h0 ih g gs hst
    rw [hg] at hst
    injection hst with h1 h2
    subst g0
    subst gs0
    have hg0 : g.1 = 0 := by
      have htheta := theta_eq_correction st hg
      rw [h0] at htheta
      have hmul := (mul_eq_zero.1 htheta.symm)
      exact hmul.resolve_left (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))
    have hbound0 : headBound h st.stage g.1 = 0 := by
      unfold headBound
      simp [hg0]
    rw [mgf_zero_angle h st h0 hg, hbound0, add_zero, one_mul]
    cases gs with
    | nil =>
      have hnil : mgf h (st.advance []) = 1 := by
        change mgf h (⟨[], 0, st.cfg⟩ : LoopState a b m) = 1
        exact mgf_nil h 0 st.cfg
      rw [hnil]
      simp
    | cons g' gs' =>
      have hIH := ih g' gs' (by rfl)
      change mgf h (st.advance (g' :: gs')) ≤
        (1 + headBound h 0 g'.1) *
          (List.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|) gs').prod at hIH
      rw [headBound_zero] at hIH
      simpa [List.map_cons, List.prod_cons] using hIH
  · -- weak-angle stage node
    intro m st g0 gs0 hg h0 h1 q hq ih1 ih2 g gs hst
    rw [hg] at hst
    injection hst with h1' h2'
    subst g0
    subst gs0
    set P : ℝ := (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod with hPdef
    have hP : 1 ≤ P := by
      rw [hPdef]
      exact one_le_mgfTailProd h gs
    have hA2 : mgf h ((st.consume q).double) ≤
        (1 + headBound h (st.stage + 1) g.1) * P := by
      have hgates : (st.consume q).double.gates = g :: gs := by
        simpa only [LoopState.double, LoopState.consume] using hg
      have hIH := ih2 g gs hgates
      change mgf h ((st.consume q).double) ≤
        (1 + headBound h (st.stage + 1) g.1) *
          (List.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|) gs).prod at hIH
      rw [hPdef]
      exact hIH
    have hA1 : mgf h ((st.consume q).advance gs) ≤ P := by
      cases gs with
      | nil =>
        have hnil : mgf h ((st.consume q).advance []) = 1 := by
          change mgf h (⟨[], 0, (st.consume q).cfg⟩ : LoopState a b m) = 1
          exact mgf_nil h 0 (st.consume q).cfg
        rw [hnil, hPdef]
        simp
      | cons g' gs' =>
        have hIH := ih1 g' gs' (by rfl)
        change mgf h ((st.consume q).advance (g' :: gs')) ≤
          (1 + headBound h 0 g'.1) *
            (List.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|) gs').prod at hIH
        rw [headBound_zero] at hIH
        rw [hPdef]
        simpa [List.map_cons, List.prod_cons] using hIH
    have hsum_le : mgf h ((st.consume q).advance gs) +
        mgf h ((st.consume q).double) ≤ (2 + headBound h (st.stage + 1) g.1) * P := by
      have hadd := add_le_add hA1 hA2
      have heq : P + (1 + headBound h (st.stage + 1) g.1) * P =
          (2 + headBound h (st.stage + 1) g.1) * P := by ring
      linarith
    rw [mgf_stage h st h0 h1 hg hq]
    by_cases hgh : groupOf st.theta = h
    · have hlt := stage_lt_groupOf st hg h0 h1
      have hgrp := groupOf_theta_eq st hg h0 h1
      have hG : groupOf g.1 = h + st.stage := by
        have hle : st.stage ≤ groupOf g.1 := Nat.le_of_lt hlt
        have hsub : groupOf g.1 - st.stage = h := by rw [← hgrp, hgh]
        calc groupOf g.1 = groupOf g.1 - st.stage + st.stage := (Nat.sub_add_cancel hle).symm
          _ = h + st.stage := by rw [hsub]
      have hx0 : 0 < |g.1| := by
        have hpos : 0 < |st.theta| := abs_pos.2 h0
        rw [abs_theta_eq st hg] at hpos
        nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) st.stage]
      have hxle : |g.1| ≤ 1 := by
        have hle : (2 : ℝ) ^ st.stage * |g.1| ≤ 1 / 2 := by
          have := h1
          rwa [abs_theta_eq st hg] at this
        calc |g.1| = 1 * |g.1| := by ring
          _ ≤ (2 : ℝ) ^ st.stage * |g.1| :=
            mul_le_mul_of_nonneg_right (one_le_two_pow _) (abs_nonneg _)
          _ ≤ 1 / 2 := hle
          _ ≤ 1 := by norm_num
      have hB1 : 1 ≤ headBound h st.stage g.1 :=
        one_le_headBound_of_groupOf_eq hx0 hxle hG
      have hB'0 : headBound h (st.stage + 1) g.1 = 0 := by
        unfold headBound
        have hnot : ¬ (st.stage + 1 ≤ groupOf g.1 - h) := by omega
        rw [ite_eq_right hnot, mul_zero]
      have hsum2 : mgf h ((st.consume q).advance gs) +
          mgf h ((st.consume q).double) ≤ 2 * P := by
        calc mgf h ((st.consume q).advance gs) + mgf h ((st.consume q).double)
            ≤ (2 + headBound h (st.stage + 1) g.1) * P := hsum_le
          _ = 2 * P := by rw [hB'0]; ring
      rw [ite_eq_left hgh, pow_one]
      have h2P : 2 * P ≤ (1 + headBound h st.stage g.1) * P := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith
      have hleft : 2 * (mgf h ((st.consume q).advance gs) +
          mgf h ((st.consume q).double)) / 2 =
          mgf h ((st.consume q).advance gs) + mgf h ((st.consume q).double) := by ring
      rw [hleft]
      exact le_trans hsum2 h2P
    · have hB'le := headBound_succ_le_two_mul h st.stage g.1
      have htwo : (2 + headBound h (st.stage + 1) g.1) / 2 ≤
          1 + headBound h st.stage g.1 := by linarith
      have hP0 : 0 ≤ P := by linarith
      rw [ite_eq_right hgh, pow_zero, one_mul]
      have hdiv : (mgf h ((st.consume q).advance gs) +
          mgf h ((st.consume q).double)) / 2 ≤
          ((2 + headBound h (st.stage + 1) g.1) * P) / 2 :=
        div_le_div_of_nonneg_right hsum_le (by norm_num)
      have hbound : ((2 + headBound h (st.stage + 1) g.1) * P) / 2 ≤
          (1 + headBound h st.stage g.1) * P := by
        have hmul := mul_le_mul_of_nonneg_right htwo hP0
        calc ((2 + headBound h (st.stage + 1) g.1) * P) / 2
            = ((2 + headBound h (st.stage + 1) g.1) / 2) * P := by ring
          _ ≤ (1 + headBound h st.stage g.1) * P := hmul
      exact le_trans hdiv hbound
  · -- weak-angle overflow leaf
    intro m st g0 gs0 hg h0 h1 hqnone g gs hst
    rw [hg] at hst
    injection hst with h1' h2'
    subst g0
    subst gs0
    rw [mgf_overflow_weak h st h0 h1 hg hqnone]
    have hB : 0 ≤ headBound h st.stage g.1 := headBound_nonneg h st.stage g.1
    have hP : 1 ≤ (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod :=
      one_le_mgfTailProd h gs
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 + headBound h st.stage g.1) *
          (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod :=
        mul_le_mul (by linarith) hP (by norm_num) (by linarith)
  · -- high-angle overflow leaf, register size zero
    intro g0 gs0 st h0 hnotle hg g gs hst
    rw [hg] at hst
    injection hst with h1' h2'
    subst g0
    subst gs0
    have h1 : 1 / 2 < |st.theta| := not_le.1 hnotle
    have ht : st.cfg.tele = 0 := by
      have := st.cfg.hfit
      omega
    rw [mgf_overflow_tele h st h1 hg ht]
    have hB : 0 ≤ headBound h st.stage g.1 := headBound_nonneg h st.stage g.1
    have hP : 1 ≤ (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod :=
      one_le_mgfTailProd h gs
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 + headBound h st.stage g.1) *
          (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod :=
        mul_le_mul (by linarith) hP (by norm_num) (by linarith)
  · -- high-angle overflow leaf, register size one
    intro g0 gs0 st h0 hnotle hg g gs hst
    rw [hg] at hst
    injection hst with h1' h2'
    subst g0
    subst gs0
    have h1 : 1 / 2 < |st.theta| := not_le.1 hnotle
    have ht : st.cfg.tele = 0 := by
      have := st.cfg.hfit
      omega
    rw [mgf_overflow_tele h st h1 hg ht]
    have hB : 0 ≤ headBound h st.stage g.1 := headBound_nonneg h st.stage g.1
    have hP : 1 ≤ (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod :=
      one_le_mgfTailProd h gs
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 + headBound h st.stage g.1) *
          (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod :=
        mul_le_mul (by linarith) hP (by norm_num) (by linarith)
  · -- high-angle node with a reserved Bell pair
    intro g0 gs0 m' st h0 hnotle hg ht ih g gs hst
    change st.cfg.tele = st.cfg.tele - 1 + 1 at ht
    rw [hg] at hst
    injection hst with h1' h2'
    subst g0
    subst gs0
    have h1 : 1 / 2 < |st.theta| := not_le.1 hnotle
    rw [mgf_highAngle h st h1 hg ht]
    have htail : mgf h ((st.teleport ht).advance gs) ≤
        (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod := by
      cases gs with
      | nil =>
        have hnil : mgf h ((st.teleport ht).advance []) = 1 := by
          change mgf h (⟨[], 0, (st.teleport ht).cfg⟩ : LoopState a b m') = 1
          exact mgf_nil h 0 (st.teleport ht).cfg
        rw [hnil]
        simp
      | cons g' gs' =>
        have hIH := ih g' gs' (by rfl)
        change mgf h ((st.teleport ht).advance (g' :: gs')) ≤
          (1 + headBound h 0 g'.1) *
            (List.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|) gs').prod at hIH
        rw [headBound_zero] at hIH
        simpa [List.map_cons, List.prod_cons] using hIH
    have hB : 0 ≤ headBound h st.stage g.1 := headBound_nonneg h st.stage g.1
    have hP0 : 0 ≤ (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod := by
      have := one_le_mgfTailProd h gs
      linarith
    refine le_trans htail ?_
    calc (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod
        = 1 * (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod := by ring
      _ ≤ (1 + headBound h st.stage g.1) *
          (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod :=
        mul_le_mul_of_nonneg_right (by linarith) hP0
  · -- high-angle overflow leaf with a reserved-size register but no Bell pair
    intro g0 gs0 m' st h0 hnotle hg hf g gs hst
    rw [hg] at hst
    injection hst with h1' h2'
    subst g0
    subst gs0
    have h1 : 1 / 2 < |st.theta| := not_le.1 hnotle
    have ht : st.cfg.tele = 0 := by
      cases htel : st.cfg.tele with
      | zero => rfl
      | succ t =>
        exfalso
        apply hf
        change st.cfg.tele = st.cfg.tele - 1 + 1
        rw [htel]
        rfl
    rw [mgf_overflow_tele h st h1 hg ht]
    have hB : 0 ≤ headBound h st.stage g.1 := headBound_nonneg h st.stage g.1
    have hP : 1 ≤ (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod :=
      one_le_mgfTailProd h gs
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 + headBound h st.stage g.1) *
          (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod :=
        mul_le_mul (by linarith) hP (by norm_num) (by linarith)

private theorem mgf_root_le_aux {a b : Type} (M : ℝ) (gates : List (Gate a b)) (h : ℕ)
    (hh : 1 ≤ h) :
    mgf h (rootState M gates) ≤ (gates.map (fun g => 1 + (2 : ℝ) ^ (h + 1) * |g.1|)).prod := by
  cases gates with
  | nil =>
    let L : List (Gate a b) := []
    have hnil : mgf h (rootState M L) = 1 := by
      change mgf h (⟨[], 0, rootCfg M L⟩ : LoopState a b (rootSize M L)) = 1
      exact mgf_nil h 0 (rootCfg M L)
    change mgf h (rootState M L) ≤ (L.map (fun g => 1 + (2 : ℝ) ^ (h + 1) * |g.1|)).prod
    rw [hnil]
    simp [L]
  | cons g gs =>
    have hb := mgf_le_prod h hh (rootState M (g :: gs)) (g := g) (gs := gs) rfl
    simpa [rootState, List.map_cons, List.prod_cons] using hb

theorem mgf_root_le {a b : Type} (M : ℝ) (gates : List (Gate a b)) (h : ℕ) (hh : 1 ≤ h) :
    mgf h (rootState M gates) ≤ (gates.map (fun g => 1 + (2 : ℝ) ^ (h + 1) * |g.1|)).prod :=
  mgf_root_le_aux M gates h hh

/-- The per-gate factor `1 + C_s(g)` of the `mgfTel` bound. -/
private def telHeadBound (s : ℕ) (x : ℝ) : ℝ := (2 : ℝ) ^ (s + 1) * |x|

private theorem telHeadBound_zero (x : ℝ) : telHeadBound 0 x = 2 * |x| := by
  unfold telHeadBound
  norm_num

private theorem telHeadBound_nonneg (s : ℕ) (x : ℝ) : 0 ≤ telHeadBound s x :=
  mul_nonneg (pow_nonneg (by norm_num) _) (abs_nonneg x)

private theorem telHeadBound_succ (s : ℕ) (x : ℝ) :
    telHeadBound (s + 1) x = 2 * telHeadBound s x := by
  unfold telHeadBound
  rw [show s + 1 + 1 = (s + 1) + 1 by omega, pow_succ]
  ring

private theorem one_le_mgfTelTailProd {a b : Type} (gs : List (Gate a b)) :
    1 ≤ (gs.map (fun g' => 1 + 2 * |g'.1|)).prod := by
  apply List.one_le_prod
  intro x hx
  obtain ⟨g', _, rfl⟩ := List.mem_map.1 hx
  have hnn : 0 ≤ 2 * |g'.1| := mul_nonneg (by norm_num) (abs_nonneg _)
  linarith

private theorem mgfTel_le_prod {a b : Type} {m : ℕ} (st : LoopState a b m)
    {g : Gate a b} {gs : List (Gate a b)} (hst : st.gates = g :: gs) :
    mgfTel st ≤ (1 + telHeadBound st.stage g.1) *
      (gs.map (fun g' => 1 + 2 * |g'.1|)).prod := by
  revert hst
  revert gs
  revert g
  apply mgfTel.induct (fun _ st => ∀ (g : Gate a b) (gs : List (Gate a b)),
    st.gates = g :: gs →
    mgfTel st ≤ (1 + telHeadBound st.stage g.1) *
      (gs.map (fun g' => 1 + 2 * |g'.1|)).prod)
  · -- empty list
    intro m st hg g gs hst
    rw [hg] at hst
    cases hst
  · -- zero requested angle
    intro m st g0 gs0 hg h0 ih g gs hst
    rw [hg] at hst
    injection hst with h1 h2
    subst g0
    subst gs0
    have hg0 : g.1 = 0 := by
      have htheta := theta_eq_correction st hg
      rw [h0] at htheta
      have hmul := (mul_eq_zero.1 htheta.symm)
      exact hmul.resolve_left (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))
    have hB0 : telHeadBound st.stage g.1 = 0 := by
      unfold telHeadBound
      simp [hg0]
    rw [mgfTel_zero_angle st h0 hg, hB0, add_zero, one_mul]
    cases gs with
    | nil =>
      have hnil : mgfTel (st.advance []) = 1 := by
        change mgfTel (⟨[], 0, st.cfg⟩ : LoopState a b m) = 1
        exact mgfTel_nil 0 st.cfg
      rw [hnil]
      simp
    | cons g' gs' =>
      have hIH := ih g' gs' (by rfl)
      change mgfTel (st.advance (g' :: gs')) ≤
        (1 + telHeadBound 0 g'.1) * (List.map (fun g' => 1 + 2 * |g'.1|) gs').prod at hIH
      rw [telHeadBound_zero] at hIH
      simpa [List.map_cons, List.prod_cons] using hIH
  · -- weak-angle stage node
    intro m st g0 gs0 hg h0 h1 q hq ih1 ih2 g gs hst
    rw [hg] at hst
    injection hst with h1' h2'
    subst g0
    subst gs0
    set P : ℝ := (gs.map (fun g' => 1 + 2 * |g'.1|)).prod with hPdef
    have hP : 1 ≤ P := by
      rw [hPdef]
      exact one_le_mgfTelTailProd gs
    have hA2 : mgfTel ((st.consume q).double) ≤ (1 + telHeadBound (st.stage + 1) g.1) * P := by
      have hgates : (st.consume q).double.gates = g :: gs := by
        simpa only [LoopState.double, LoopState.consume] using hg
      have hIH := ih2 g gs hgates
      change mgfTel ((st.consume q).double) ≤
        (1 + telHeadBound (st.stage + 1) g.1) * (List.map (fun g' => 1 + 2 * |g'.1|) gs).prod at hIH
      rw [hPdef]
      exact hIH
    have hA1 : mgfTel ((st.consume q).advance gs) ≤ P := by
      cases gs with
      | nil =>
        have hnil : mgfTel ((st.consume q).advance []) = 1 := by
          change mgfTel (⟨[], 0, (st.consume q).cfg⟩ : LoopState a b m) = 1
          exact mgfTel_nil 0 (st.consume q).cfg
        rw [hnil, hPdef]
        simp
      | cons g' gs' =>
        have hIH := ih1 g' gs' (by rfl)
        change mgfTel ((st.consume q).advance (g' :: gs')) ≤
          (1 + telHeadBound 0 g'.1) * (List.map (fun g' => 1 + 2 * |g'.1|) gs').prod at hIH
        rw [telHeadBound_zero] at hIH
        rw [hPdef]
        simpa [List.map_cons, List.prod_cons] using hIH
    have hsum_le : mgfTel ((st.consume q).advance gs) +
        mgfTel ((st.consume q).double) ≤ (2 + telHeadBound (st.stage + 1) g.1) * P := by
      have hadd := add_le_add hA1 hA2
      have heq : P + (1 + telHeadBound (st.stage + 1) g.1) * P =
          (2 + telHeadBound (st.stage + 1) g.1) * P := by ring
      linarith
    rw [mgfTel_stage st h0 h1 hg hq]
    have hsucc := telHeadBound_succ st.stage g.1
    have hdiv : (mgfTel ((st.consume q).advance gs) +
        mgfTel ((st.consume q).double)) / 2 ≤
        ((2 + telHeadBound (st.stage + 1) g.1) * P) / 2 :=
      div_le_div_of_nonneg_right hsum_le (by norm_num)
    have hbound : ((2 + telHeadBound (st.stage + 1) g.1) * P) / 2 ≤
        (1 + telHeadBound st.stage g.1) * P := by
      have hP0 : 0 ≤ P := by linarith
      have hmul := mul_le_mul_of_nonneg_right (by linarith : (2 + telHeadBound (st.stage + 1) g.1) / 2 ≤ 1 + telHeadBound st.stage g.1) hP0
      calc ((2 + telHeadBound (st.stage + 1) g.1) * P) / 2
          = ((2 + telHeadBound (st.stage + 1) g.1) / 2) * P := by ring
        _ ≤ (1 + telHeadBound st.stage g.1) * P := hmul
    exact le_trans hdiv hbound
  · -- weak-angle overflow leaf
    intro m st g0 gs0 hg h0 h1 hqnone g gs hst
    rw [hg] at hst
    injection hst with h1' h2'
    subst g0
    subst gs0
    rw [mgfTel_overflow_weak st h0 h1 hg hqnone]
    have hB : 0 ≤ telHeadBound st.stage g.1 := telHeadBound_nonneg st.stage g.1
    have hP : 1 ≤ (gs.map (fun g' => 1 + 2 * |g'.1|)).prod := one_le_mgfTelTailProd gs
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 + telHeadBound st.stage g.1) *
          (gs.map (fun g' => 1 + 2 * |g'.1|)).prod :=
        mul_le_mul (by linarith) hP (by norm_num) (by linarith)
  · -- high-angle overflow leaf, register size zero
    intro g0 gs0 st h0 hnotle hg g gs hst
    rw [hg] at hst
    injection hst with h1' h2'
    subst g0
    subst gs0
    have h1 : 1 / 2 < |st.theta| := not_le.1 hnotle
    have ht : st.cfg.tele = 0 := by
      have := st.cfg.hfit
      omega
    rw [mgfTel_overflow_tele st h1 hg ht]
    have hB : 0 ≤ telHeadBound st.stage g.1 := telHeadBound_nonneg st.stage g.1
    have hP : 1 ≤ (gs.map (fun g' => 1 + 2 * |g'.1|)).prod := one_le_mgfTelTailProd gs
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 + telHeadBound st.stage g.1) *
          (gs.map (fun g' => 1 + 2 * |g'.1|)).prod :=
        mul_le_mul (by linarith) hP (by norm_num) (by linarith)
  · -- high-angle overflow leaf, register size one
    intro g0 gs0 st h0 hnotle hg g gs hst
    rw [hg] at hst
    injection hst with h1' h2'
    subst g0
    subst gs0
    have h1 : 1 / 2 < |st.theta| := not_le.1 hnotle
    have ht : st.cfg.tele = 0 := by
      have := st.cfg.hfit
      omega
    rw [mgfTel_overflow_tele st h1 hg ht]
    have hB : 0 ≤ telHeadBound st.stage g.1 := telHeadBound_nonneg st.stage g.1
    have hP : 1 ≤ (gs.map (fun g' => 1 + 2 * |g'.1|)).prod := one_le_mgfTelTailProd gs
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 + telHeadBound st.stage g.1) *
          (gs.map (fun g' => 1 + 2 * |g'.1|)).prod :=
        mul_le_mul (by linarith) hP (by norm_num) (by linarith)
  · -- high-angle node with a reserved Bell pair
    intro g0 gs0 m' st h0 hnotle hg ht ih g gs hst
    change st.cfg.tele = st.cfg.tele - 1 + 1 at ht
    rw [hg] at hst
    injection hst with h1' h2'
    subst g0
    subst gs0
    have h1 : 1 / 2 < |st.theta| := not_le.1 hnotle
    rw [mgfTel_highAngle st h1 hg ht]
    have htail : mgfTel ((st.teleport ht).advance gs) ≤
        (gs.map (fun g' => 1 + 2 * |g'.1|)).prod := by
      cases gs with
      | nil =>
        have hnil : mgfTel ((st.teleport ht).advance []) = 1 := by
          change mgfTel (⟨[], 0, (st.teleport ht).cfg⟩ : LoopState a b m') = 1
          exact mgfTel_nil 0 (st.teleport ht).cfg
        rw [hnil]
        simp
      | cons g' gs' =>
        have hIH := ih g' gs' (by rfl)
        change mgfTel ((st.teleport ht).advance (g' :: gs')) ≤
          (1 + telHeadBound 0 g'.1) * (List.map (fun g' => 1 + 2 * |g'.1|) gs').prod at hIH
        rw [telHeadBound_zero] at hIH
        simpa [List.map_cons, List.prod_cons] using hIH
    have hgt : 1 < telHeadBound st.stage g.1 := by
      unfold telHeadBound
      have habs := abs_theta_eq st hg
      rw [show st.stage + 1 = 1 + st.stage by omega, pow_add, pow_one]
      have hpos := pow_pos (show (0 : ℝ) < 2 by norm_num) st.stage
      nlinarith
    have hP0 : 0 ≤ (gs.map (fun g' => 1 + 2 * |g'.1|)).prod := by
      have := one_le_mgfTelTailProd gs
      linarith
    have h2le : 2 * (gs.map (fun g' => 1 + 2 * |g'.1|)).prod ≤
        (1 + telHeadBound st.stage g.1) * (gs.map (fun g' => 1 + 2 * |g'.1|)).prod :=
      mul_le_mul_of_nonneg_right (by linarith) hP0
    exact le_trans (mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 2)) h2le
  · -- high-angle overflow leaf with a reserved-size register but no Bell pair
    intro g0 gs0 m' st h0 hnotle hg hf g gs hst
    rw [hg] at hst
    injection hst with h1' h2'
    subst g0
    subst gs0
    have h1 : 1 / 2 < |st.theta| := not_le.1 hnotle
    have ht : st.cfg.tele = 0 := by
      cases htel : st.cfg.tele with
      | zero => rfl
      | succ t =>
        exfalso
        apply hf
        change st.cfg.tele = st.cfg.tele - 1 + 1
        rw [htel]
        rfl
    rw [mgfTel_overflow_tele st h1 hg ht]
    have hB : 0 ≤ telHeadBound st.stage g.1 := telHeadBound_nonneg st.stage g.1
    have hP : 1 ≤ (gs.map (fun g' => 1 + 2 * |g'.1|)).prod := one_le_mgfTelTailProd gs
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 + telHeadBound st.stage g.1) *
          (gs.map (fun g' => 1 + 2 * |g'.1|)).prod :=
        mul_le_mul (by linarith) hP (by norm_num) (by linarith)

theorem mgfTel_root_le {a b : Type} (M : ℝ) (gates : List (Gate a b)) :
    mgfTel (rootState M gates) ≤ (gates.map (fun g => 1 + 2 * |g.1|)).prod := by
  cases gates with
  | nil =>
    let L : List (Gate a b) := []
    have hnil : mgfTel (rootState M L) = 1 := by
      change mgfTel (⟨[], 0, rootCfg M L⟩ : LoopState a b (rootSize M L)) = 1
      exact mgfTel_nil 0 (rootCfg M L)
    change mgfTel (rootState M L) ≤ (L.map (fun g => 1 + 2 * |g.1|)).prod
    rw [hnil]
    simp [L]
  | cons g gs =>
    have hb := mgfTel_le_prod (rootState M (g :: gs)) (g := g) (gs := gs) rfl
    simpa [rootState, telHeadBound, List.map_cons, List.prod_cons] using hb

/-! ## Real-analytic estimates and the root overflow bound -/

private theorem gateAngleSum_nonneg {a b : Type} (gates : List (Gate a b)) :
    0 ≤ gateAngleSum gates := by
  induction gates with
  | nil => simp [gateAngleSum]
  | cons g gs ih =>
    simp only [gateAngleSum]
    exact add_nonneg (abs_nonneg _) ih

/-- `exp u = 2^{u / ln 2}`. -/
private theorem exp_eq_two_rpow_div_log (u : ℝ) :
    Real.exp u = (2 : ℝ) ^ (u / Real.log 2) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  field_simp

/-- **Second real-analytic lemma**: `1 + u ≤ exp u` combined with
`exp u = 2^{u / ln 2}` gives `1 + u ≤ 2^{u / ln 2}`. -/
theorem one_add_le_two_rpow_div_log (u : ℝ) :
    1 + u ≤ (2 : ℝ) ^ (u / Real.log 2) := by
  rw [← exp_eq_two_rpow_div_log u]
  have h := Real.add_one_le_exp u
  linarith

/-- The product of the per-gate factors `1 + c |x_g|` is at most
`2^{c T / ln 2}`. -/
private theorem gateProd_le {a b : Type} (c : ℝ) (hc : 0 ≤ c) (gates : List (Gate a b)) :
    (gates.map (fun g => 1 + c * |g.1|)).prod ≤
      (2 : ℝ) ^ (c * gateAngleSum gates / Real.log 2) := by
  induction gates with
  | nil =>
    simp [gateAngleSum]
  | cons g gs ih =>
    rw [List.map_cons, List.prod_cons, gateAngleSum]
    have hcabs : 0 ≤ c * |g.1| := mul_nonneg hc (abs_nonneg _)
    have h1 : 1 + c * |g.1| ≤ (2 : ℝ) ^ (c * |g.1| / Real.log 2) :=
      one_add_le_two_rpow_div_log _
    have hprod0 : 0 ≤ (gs.map (fun g => 1 + c * |g.1|)).prod := by
      clear ih
      induction gs with
      | nil => simp
      | cons g' gs' ih' =>
        rw [List.map_cons, List.prod_cons]
        have hcabs' : 0 ≤ c * |g'.1| := mul_nonneg hc (abs_nonneg _)
        exact mul_nonneg (by linarith) ih'
    have hpowpos : 0 ≤ (2 : ℝ) ^ (c * |g.1| / Real.log 2) :=
      Real.rpow_nonneg (by norm_num) _
    have hmul := mul_le_mul h1 ih hprod0 hpowpos
    calc (1 + c * |g.1|) * (gs.map (fun g => 1 + c * |g.1|)).prod
        ≤ (2 : ℝ) ^ (c * |g.1| / Real.log 2) *
            (2 : ℝ) ^ (c * gateAngleSum gs / Real.log 2) := hmul
      _ = (2 : ℝ) ^ (c * |g.1| / Real.log 2 +
            c * gateAngleSum gs / Real.log 2) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = (2 : ℝ) ^ (c * (|g.1| + gateAngleSum gs) / Real.log 2) := by
          congr 1
          ring

/-- For `M ≥ m0 = 1/32` and `δ < 2`, the total angle satisfies `T < M + 1 ≤ 33 M`. -/
private theorem angleSum_le_33_mul {a b : Type} {M δ : ℝ} (gates : List (Gate a b))
    (hM : m0 ≤ M) (hM_eq : M = gateAngleSum gates + Real.logb 2 (1 / δ))
    (hδ0 : 0 < δ) (hδ : δ < 2) :
    gateAngleSum gates ≤ 33 * M := by
  have hhalf : (1 / 2 : ℝ) < 1 / δ := by
    rw [lt_div_iff₀ hδ0]
    linarith
  have hpow1 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
    rw [Real.rpow_neg_one]
    norm_num
  have hpow2 : (2 : ℝ) ^ Real.logb 2 (1 / δ) = 1 / δ :=
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      (by positivity)
  have hlogb_gt : (-1 : ℝ) < Real.logb 2 (1 / δ) := by
    have hlt : (2 : ℝ) ^ (-1 : ℝ) < (2 : ℝ) ^ Real.logb 2 (1 / δ) := by
      rw [hpow1, hpow2]
      exact hhalf
    exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 hlt
  have hTlt : gateAngleSum gates < M + 1 := by linarith
  have hM32 : (1 : ℝ) / 32 ≤ M := by simpa [m0] using hM
  have hM1 : M + 1 ≤ 33 * M := by linarith
  linarith

/-- The per-group exponential rate is at most `200 · 2^h · M`. -/
private theorem rate_le_200 {a b : Type} (h : ℕ) {M δ : ℝ} (gates : List (Gate a b))
    (hM : m0 ≤ M) (hM_eq : M = gateAngleSum gates + Real.logb 2 (1 / δ))
    (hδ0 : 0 < δ) (hδ : δ < 2) :
    (2 : ℝ) ^ (h + 1) * gateAngleSum gates / Real.log 2 ≤
      200 * (2 : ℝ) ^ h * M := by
  have hT33 := angleSum_le_33_mul gates hM hM_eq hδ0 hδ
  have hM32 : (1 : ℝ) / 32 ≤ M := by simpa [m0] using hM
  have hMpos : 0 ≤ M := by linarith
  have hlnpos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hln33 : (33 : ℝ) / 100 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [div_le_iff₀ hlnpos]
  have hpow : (2 : ℝ) ^ (h + 1) = 2 * (2 : ℝ) ^ h := by rw [pow_succ]; ring
  have h2hM : 0 ≤ (2 : ℝ) ^ h * M :=
    mul_nonneg (pow_nonneg (by norm_num) h) hMpos
  have hcoef : 66 ≤ 200 * Real.log 2 := by nlinarith
  have hstep1 : (2 : ℝ) ^ (h + 1) * gateAngleSum gates ≤
      (2 : ℝ) ^ (h + 1) * (33 * M) :=
    mul_le_mul_of_nonneg_left hT33 (pow_nonneg (by norm_num) _)
  have hstep2 : (2 : ℝ) ^ (h + 1) * (33 * M) ≤
      200 * (2 : ℝ) ^ h * M * Real.log 2 := by
    have hmulcoef := mul_le_mul_of_nonneg_right hcoef h2hM
    calc (2 : ℝ) ^ (h + 1) * (33 * M)
        = 66 * ((2 : ℝ) ^ h * M) := by rw [hpow]; ring
      _ ≤ (200 * Real.log 2) * ((2 : ℝ) ^ h * M) := hmulcoef
      _ = 200 * (2 : ℝ) ^ h * M * Real.log 2 := by ring
  exact le_trans hstep1 hstep2

private theorem nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    calc n + 1 + 1 ≤ 2 ^ n + 1 := by omega
      _ ≤ 2 ^ n + 2 ^ n := by omega
      _ = 2 ^ n * 2 := by ring

/-- **First real-analytic lemma**: the truncated geometric series. -/
private theorem geom_sum_Icc_bound {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (n : ℕ) :
    ∑ h ∈ Finset.Icc 1 n, r ^ (h + 1) ≤ 2 * r ^ 2 := by
  have hstrong : ∀ n : ℕ,
      ∑ h ∈ Finset.Icc 1 n, r ^ (h + 1) ≤ 2 * r ^ 2 - 2 * r ^ (n + 2) := by
    intro n
    induction n with
    | zero =>
      have hIcc : Finset.Icc 1 0 = ∅ :=
        Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1)
      rw [hIcc, Finset.sum_empty]
      rw [show (0 : ℕ) + 2 = 2 by norm_num,
        show 2 * r ^ 2 - 2 * r ^ 2 = 0 by ring]
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : n + 1 ∉ Finset.Icc 1 n := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnot]
      rw [show (n + 1) + 1 = n + 2 by omega,
        show (n + 1) + 2 = n + 3 by omega]
      have hrn : 2 * r ^ (n + 3) ≤ r ^ (n + 2) := by
        have hexp : r ^ (n + 3) = r ^ (n + 2) * r := by
          rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]
        rw [hexp]
        have hrnp : 0 ≤ r ^ (n + 2) := pow_nonneg hr0 _
        have hmul := mul_le_mul_of_nonneg_left hr hrnp
        nlinarith
      linarith [ih, hrn]
  have h := hstrong n
  have htail : 0 ≤ 2 * r ^ (n + 2) :=
    mul_nonneg (by norm_num) (pow_nonneg hr0 _)
  linarith

/-- **First real-analytic lemma**: the geometric-series estimate
`∑_{h=1}^n r^{h+1} + r ≤ 2r` for `0 ≤ r ≤ 1/2`. -/
theorem geom_sum_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (n : ℕ) :
    ∑ h ∈ Finset.Icc 1 n, r ^ (h + 1) + r ≤ 2 * r := by
  have hsum := geom_sum_Icc_bound hr0 hr n
  have hr2 : 2 * r ^ 2 ≤ r := by
    have hmul := mul_le_mul_of_nonneg_right hr hr0
    nlinarith
  linarith

private theorem two_rpow_neg_mul_natCast {M : ℝ} (n : ℕ) :
    (2 : ℝ) ^ (-(200 * M * (n : ℝ))) = ((2 : ℝ) ^ (-(200 * M))) ^ n := by
  rw [show -(200 * M * (n : ℝ)) = (-(200 * M)) * (n : ℝ) by ring,
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

/-- **Third real-analytic lemma**: the final arithmetic of the overflow estimate.
For `M ≥ m0`, `M = T + log₂(1/δ)` with `T ≥ 0`, and `0 < δ < 2`, one has
`2^{1 − 200 M} ≤ δ / 4`. -/
theorem two_rpow_one_sub_le_delta_quarter {M T δ : ℝ} (hM : m0 ≤ M)
    (hM_eq : M = T + Real.logb 2 (1 / δ)) (hT : 0 ≤ T) (hδ0 : 0 < δ) (hδ : δ < 2) :
    (2 : ℝ) ^ (1 - 200 * M) ≤ δ / 4 := by
  have _ : δ < 2 := hδ
  have hM32 : (1 : ℝ) / 32 ≤ M := by simpa [m0] using hM
  have hexp : 1 - 200 * M ≤ -M - 2 := by nlinarith
  have hstep1 : (2 : ℝ) ^ (1 - 200 * M) ≤ (2 : ℝ) ^ (-M - 2) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 hexp
  have hlog : Real.logb 2 (1 / δ) ≤ M := by linarith
  have hMge : -M ≤ -Real.logb 2 (1 / δ) := by linarith
  have hpow1 : (2 : ℝ) ^ (-M) ≤ (2 : ℝ) ^ (-Real.logb 2 (1 / δ)) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 hMge
  have hpow2 : (2 : ℝ) ^ (-Real.logb 2 (1 / δ)) = δ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
        (by positivity)]
    field_simp
  have hpow3 : (2 : ℝ) ^ (-M - 2) = (2 : ℝ) ^ (-M) * (2 : ℝ) ^ (-2 : ℝ) := by
    rw [show -M - 2 = -M + (-2 : ℝ) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hminv : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hstep2 : (2 : ℝ) ^ (-M - 2) ≤ δ / 4 := by
    rw [hpow3, hminv]
    have hpow1' : (2 : ℝ) ^ (-M) ≤ δ := by
      rwa [hpow2] at hpow1
    have hmul := mul_le_mul_of_nonneg_right hpow1' (by norm_num : (0 : ℝ) ≤ 1 / 4)
    linarith
  exact le_trans hstep1 hstep2

/-- **C3**: `M` and `δ` are tied by `hM_eq`. -/
theorem overflow_root_le {a b : Type} (M : ℝ) (gates : List (Gate a b)) {δ : ℝ}
    (hM : m0 ≤ M) (hM_eq : M = gateAngleSum gates + Real.logb 2 (1 / δ))
    (hδ0 : 0 < δ) (hδ : δ < 2) : om (rootState M gates) ≤ δ / 4 := by
  have hT0 : 0 ≤ gateAngleSum gates := gateAngleSum_nonneg gates
  have hMpos : 0 < M := by
    have h : (1 : ℝ) / 32 ≤ M := by simpa [m0] using hM
    linarith
  have hpot := om_le_potential (rootState M gates) (Finset.Icc 1 (hmax gates)) (by
    intro g hg hne h hh hH
    simp only [Finset.mem_Icc]
    refine ⟨hh, le_trans hH ?_⟩
    exact hmax_spec gates g (by simpa [rootState] using hg))
  set r : ℝ := (2 : ℝ) ^ (-(200 * M)) with hrdef
  have hr0 : 0 ≤ r := by
    rw [hrdef]
    exact Real.rpow_nonneg (by norm_num) _
  have hr_pos : 0 < r := by
    rw [hrdef]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hr_le : r ≤ 1 / 2 := by
    have hM32 : (1 : ℝ) / 32 ≤ M := by simpa [m0] using hM
    have hle : -(200 * M) ≤ (-1 : ℝ) := by nlinarith
    have hpow := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 hle
    have hhalf : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
      rw [Real.rpow_neg_one]
      norm_num
    rw [hrdef]
    rwa [hhalf] at hpow
  have hterm : ∀ h ∈ Finset.Icc 1 (hmax gates),
      (1 / 2 : ℝ) ^ (rootState M gates).cfg.alive h * mgf h (rootState M gates) ≤
        r ^ (h + 1) := by
    intro h hmem
    simp only [Finset.mem_Icc] at hmem
    obtain ⟨hh1, hh2⟩ := hmem
    have halive : (rootState M gates).cfg.alive h = reserve M h :=
      rootCfg_alive M gates hMpos hh1 hh2
    rw [halive]
    have hmgf : mgf h (rootState M gates) ≤ (2 : ℝ) ^ (200 * (2 : ℝ) ^ h * M) := by
      have h1 := mgf_root_le M gates h hh1
      have h2 := gateProd_le ((2 : ℝ) ^ (h + 1))
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (h + 1)) gates
      have h3 : mgf h (rootState M gates) ≤
          (2 : ℝ) ^ ((2 : ℝ) ^ (h + 1) * gateAngleSum gates / Real.log 2) :=
        le_trans h1 h2
      have hrate := rate_le_200 (a := a) (b := b) h gates hM hM_eq hδ0 hδ
      have hmono := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 hrate
      exact le_trans h3 hmono
    have hRceil : 400 * M * (2 : ℝ) ^ h ≤ (reserve M h : ℝ) := by
      rw [reserve]
      exact Nat.le_ceil _
    have hRnonneg : 0 ≤ (reserve M h : ℕ) := Nat.zero_le _
    rw [half_pow_eq_two_rpow_neg]
    have hbase_nonneg : 0 ≤ (2 : ℝ) ^ (-((reserve M h : ℕ) : ℝ)) :=
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
    have hhalf_le : 200 * (2 : ℝ) ^ h * M ≤ (reserve M h : ℝ) / 2 := by
      nlinarith [hRceil]
    calc (2 : ℝ) ^ (-((reserve M h : ℕ) : ℝ)) * mgf h (rootState M gates)
        ≤ (2 : ℝ) ^ (-((reserve M h : ℕ) : ℝ)) * (2 : ℝ) ^ (200 * (2 : ℝ) ^ h * M) :=
          mul_le_mul_of_nonneg_left hmgf hbase_nonneg
      _ = (2 : ℝ) ^ (-((reserve M h : ℕ) : ℝ) + 200 * (2 : ℝ) ^ h * M) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 : ℝ) ^ (-((reserve M h : ℕ) : ℝ) / 2) := by
          apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2
          linarith
      _ ≤ (2 : ℝ) ^ (-(200 * M * (2 : ℝ) ^ h)) := by
          apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2
          have : 200 * M * (2 : ℝ) ^ h ≤ (reserve M h : ℝ) / 2 := by
            have hRceil' : 400 * M * (2 : ℝ) ^ h ≤ (reserve M h : ℝ) := hRceil
            nlinarith
          linarith
      _ ≤ (2 : ℝ) ^ (-(200 * M * ((h + 1 : ℕ) : ℝ))) := by
          apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2
          have hh_le : ((h + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ h := by
            have hnat := nat_add_one_le_two_pow h
            exact_mod_cast hnat
          have h200M : 0 ≤ 200 * M := by linarith
          have hmul := mul_le_mul_of_nonneg_left hh_le h200M
          nlinarith
      _ = r ^ (h + 1) := by
          rw [hrdef]
          exact two_rpow_neg_mul_natCast (M := M) (h + 1)
  have htele : (1 / 2 : ℝ) ^ (rootState M gates).cfg.tele * mgfTel (rootState M gates) ≤ r := by
    have hteleres : (rootState M gates).cfg.tele = teleReserve M := rootCfg_tele M gates
    rw [hteleres]
    have hmgf : mgfTel (rootState M gates) ≤ (2 : ℝ) ^ (200 * M) := by
      have h1 := mgfTel_root_le M gates
      have h2 := gateProd_le 2 (by norm_num) gates
      have h3 : mgfTel (rootState M gates) ≤
          (2 : ℝ) ^ (2 * gateAngleSum gates / Real.log 2) := le_trans h1 h2
      have hrate := rate_le_200 (a := a) (b := b) 0 gates hM hM_eq hδ0 hδ
      have hrate' : 2 * gateAngleSum gates / Real.log 2 ≤ 200 * M := by
        simpa using hrate
      have hmono := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 hrate'
      exact le_trans h3 hmono
    have hTceil : 400 * M ≤ (teleReserve M : ℝ) := by
      rw [teleReserve]
      exact Nat.le_ceil _
    have hTnonneg : 0 ≤ (teleReserve M : ℕ) := Nat.zero_le _
    rw [half_pow_eq_two_rpow_neg]
    have hbase_nonneg : 0 ≤ (2 : ℝ) ^ (-((teleReserve M : ℕ) : ℝ)) :=
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
    calc (2 : ℝ) ^ (-((teleReserve M : ℕ) : ℝ)) * mgfTel (rootState M gates)
        ≤ (2 : ℝ) ^ (-((teleReserve M : ℕ) : ℝ)) * (2 : ℝ) ^ (200 * M) :=
          mul_le_mul_of_nonneg_left hmgf hbase_nonneg
      _ = (2 : ℝ) ^ (-((teleReserve M : ℕ) : ℝ) + 200 * M) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 : ℝ) ^ (-((teleReserve M : ℕ) : ℝ) / 2) := by
          apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2
          have : 200 * M ≤ (teleReserve M : ℝ) / 2 := by nlinarith [hTceil]
          linarith
      _ ≤ (2 : ℝ) ^ (-(200 * M)) := by
          apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2
          have : 200 * M ≤ (teleReserve M : ℝ) / 2 := by nlinarith [hTceil]
          linarith
      _ = r := by rw [hrdef]
  have hsum_le : ∑ h ∈ Finset.Icc 1 (hmax gates),
      (1 / 2 : ℝ) ^ (rootState M gates).cfg.alive h * mgf h (rootState M gates) ≤
      ∑ h ∈ Finset.Icc 1 (hmax gates), r ^ (h + 1) :=
    Finset.sum_le_sum hterm
  have hmain : om (rootState M gates) ≤
      ∑ h ∈ Finset.Icc 1 (hmax gates), r ^ (h + 1) + r := by
    refine le_trans hpot ?_
    exact add_le_add hsum_le htele
  have hgeom := geom_sum_le_two_mul hr0 hr_le (hmax gates)
  have hrpow : 2 * r = (2 : ℝ) ^ (1 - 200 * M) := by
    rw [hrdef]
    rw [show (2 : ℝ) ^ (1 - 200 * M) = 2 ^ (1 : ℝ) * 2 ^ (-(200 * M)) by
      rw [show 1 - 200 * M = (1 : ℝ) + (-(200 * M)) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)], Real.rpow_one]
  have hfinal := two_rpow_one_sub_le_delta_quarter hM hM_eq hT0 hδ0 hδ
  calc om (rootState M gates)
      ≤ ∑ h ∈ Finset.Icc 1 (hmax gates), r ^ (h + 1) + r := hmain
    _ ≤ 2 * r := hgeom
    _ = (2 : ℝ) ^ (1 - 200 * M) := hrpow
    _ ≤ δ / 4 := hfinal

end

end Decoupling.LOCC
