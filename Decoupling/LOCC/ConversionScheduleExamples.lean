import Decoupling.LOCC.ConversionDistillation

/-! Checks for resource scheduling, including zero demand and all input lengths. -/

open Filter QIT
open scoped Topology ENNReal
open Decoupling.LOCC

example : Tendsto (fun N : ℕ ↦ ⌈Real.sqrt N⌉₊) atTop atTop := by
  apply (distillLength_atTop (fun _ ↦ 0) 1).congr'
  filter_upwards with N
  simp [distillLength]

example : distillLength (fun _ ↦ 3) 2 4 = 4 := by
  have hs : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    (by norm_num)
  have hc : ⌈(3 : ℝ) / 2⌉₊ = 2 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  have ht : ⌈(2 : ℝ)⌉₊ = 2 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num)
  norm_num [distillLength, hs, hc, ht]

example : ∀ᶠ l in atTop, 3 * conversionRepetitions 4 l ≤ l := by
  apply conversionRepetitions_fit (cost := fun N ↦ 3 * N) (by norm_num)
  filter_upwards with N
  push_cast
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (a × b)) {d : ℝ} (hd : 0 < d)
    (hED : ENNReal.ofReal d < distillableEntanglement ρ) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      ∀ᶠ l in atTop, conversionInputs 1 (fun _ ↦ 0) d (N l) ≤ l ∧
        (1 / 2 : ℝ) * l ≤ N l := by
  obtain ⟨N, _, _, hN, _, h⟩ := exists_conversion_schedule ρ (m := 1) (q := 1)
    (κ := 0) (r := 1 / 2) (by decide) hd hED le_rfl (by norm_num) (by norm_num)
    (fun _ ↦ 0) (by
      intro ε hε
      filter_upwards with n
      simp only [Nat.cast_zero, mul_zero, zero_add]
      positivity)
  exact ⟨N, hN, h.mono fun l hl ↦ ⟨hl.1, by simpa using hl.2.2⟩⟩

#print axioms distillLength_atTop
#print axioms distillLength_covers
#print axioms distillLength_lt
#print axioms distillLength_overhead
#print axioms conversionInputs_eventually_le
#print axioms conversionRepetitions_atTop
#print axioms conversionRepetitions_fit
#print axioms conversionRepetitions_rate
#print axioms exists_distillation_for_budget
#print axioms exists_conversion_schedule
