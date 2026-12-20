import Decoupling.LOCC.SignCorrectionOverflow

/-!
Regression checks for the overflow probability estimates of the adaptive
sign-correction loop. The `#check` lines pin the public interface, the
`example` blocks restate the principal signatures and the `#print axioms` lines
record the logical footprint of the main results.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix
open QIT

namespace Decoupling.LOCC

noncomputable section

#check om_le_potential
#check mgf_le_prod
#check mgf_root_le
#check mgfTel_root_le
#check overflow_root_le
#check geom_sum_le_two_mul
#check one_add_le_two_rpow_div_log
#check two_rpow_one_sub_le_delta_quarter

/-- The potential inequality with the downward-closed hypothesis (C2). -/
example {a b : Type} {m : ℕ} (st : LoopState a b m) (S : Finset ℕ)
    (hS : ∀ g ∈ st.gates, g.1 ≠ 0 → ∀ h : ℕ, 1 ≤ h → h ≤ groupOf g.1 → h ∈ S) :
    om st ≤ ∑ h ∈ S, (1 / 2 : ℝ) ^ st.cfg.alive h * mgf h st +
      (1 / 2 : ℝ) ^ st.cfg.tele * mgfTel st :=
  om_le_potential st S hS

/-- The per-gate moment bound (M3, D10). -/
example {a b : Type} {m : ℕ} (h : ℕ) (hh : 1 ≤ h) (st : LoopState a b m)
    {g : Gate a b} {gs : List (Gate a b)} (hst : st.gates = g :: gs) :
    mgf h st ≤ (1 + (2 : ℝ) ^ (h + 1 + st.stage) * |g.1| *
        (if st.stage ≤ groupOf g.1 - h then 1 else 0)) *
      (gs.map (fun g' => 1 + (2 : ℝ) ^ (h + 1) * |g'.1|)).prod :=
  mgf_le_prod h hh st hst

/-- The root bound for `mgf h`. -/
example {a b : Type} (M : ℝ) (gates : List (Gate a b)) (h : ℕ) (hh : 1 ≤ h) :
    mgf h (rootState M gates) ≤
      (gates.map (fun g => 1 + (2 : ℝ) ^ (h + 1) * |g.1|)).prod :=
  mgf_root_le M gates h hh

/-- The root bound for `mgfTel`. -/
example {a b : Type} (M : ℝ) (gates : List (Gate a b)) :
    mgfTel (rootState M gates) ≤ (gates.map (fun g => 1 + 2 * |g.1|)).prod :=
  mgfTel_root_le M gates

/-- The root overflow estimate with `M` and `δ` tied by `hM_eq` (C3). -/
example {a b : Type} (M : ℝ) (gates : List (Gate a b)) {δ : ℝ}
    (hM : m0 ≤ M) (hM_eq : M = gateAngleSum gates + Real.logb 2 (1 / δ))
    (hδ0 : 0 < δ) (hδ : δ < 2) : om (rootState M gates) ≤ δ / 4 :=
  overflow_root_le M gates hM hM_eq hδ0 hδ

/-- The geometric-series lemma at `r = 1/4` and `n = 3`. -/
example :
    (∑ h ∈ Finset.Icc 1 3, (1 / 4 : ℝ) ^ (h + 1)) + 1 / 4 ≤ 2 * (1 / 4 : ℝ) :=
  geom_sum_le_two_mul (by norm_num) (by norm_num) 3

/-- The exponential bound at `u = 1`. -/
example : (1 : ℝ) + 1 ≤ (2 : ℝ) ^ ((1 : ℝ) / Real.log 2) :=
  one_add_le_two_rpow_div_log 1

/-- The final arithmetic at `M = 1`, `δ = 1/2`. -/
example :
    (2 : ℝ) ^ (1 - 200 * (1 : ℝ)) ≤ (1 / 2 : ℝ) / 4 := by
  have hlog : (1 : ℝ) = 0 + Real.logb 2 (1 / (1 / 2)) := by
    rw [show (1 / (1 / 2 : ℝ)) = 2 by norm_num,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  exact two_rpow_one_sub_le_delta_quarter (M := 1) (T := 0) (δ := 1 / 2)
    (by norm_num [m0]) hlog (by norm_num) (by norm_num) (by norm_num)

/-- On the empty gate list the overflow weight vanishes. -/
example : om (rootState (1 : ℝ) ([] : List (Gate Unit Unit))) = 0 := by
  change om (⟨[], 0, rootCfg (1 : ℝ) ([] : List (Gate Unit Unit))⟩ :
    LoopState Unit Unit (rootSize (1 : ℝ) ([] : List (Gate Unit Unit)))) = 0
  exact om_nil 0 _

/-- The root estimate applies on the empty gate list with `M = 1`, `δ = 1/2`. -/
example : om (rootState (1 : ℝ) ([] : List (Gate Unit Unit))) ≤ (1 / 2 : ℝ) / 4 := by
  have hlog : (1 : ℝ) =
      gateAngleSum ([] : List (Gate Unit Unit)) + Real.logb 2 (1 / (1 / 2)) := by
    rw [show gateAngleSum ([] : List (Gate Unit Unit)) = 0 from rfl,
      show (1 / (1 / 2 : ℝ)) = 2 by norm_num,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  exact overflow_root_le (M := 1) (gates := ([] : List (Gate Unit Unit))) (δ := 1 / 2)
    (by norm_num [m0]) hlog (by norm_num) (by norm_num)

#print axioms om_le_potential
#print axioms mgf_le_prod
#print axioms mgf_root_le
#print axioms mgfTel_root_le
#print axioms overflow_root_le
#print axioms geom_sum_le_two_mul
#print axioms one_add_le_two_rpow_div_log
#print axioms two_rpow_one_sub_le_delta_quarter

end

end Decoupling.LOCC
