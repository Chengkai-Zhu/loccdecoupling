import Decoupling.Probability.BinaryEntropy

open scoped BigOperators ComplexOrder unitInterval Topology Classical

open QIT Filter MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-!
# D4: the binary-entropy inverse (collaboration issue #4)

Every declaration of `SPEC5.lean` (E1–E11), proved on top of the certified
`Decoupling.Probability.BinaryEntropy`.

`binaryEntropy q = -(q log q + (1-q) log (1-q))` (natural logarithms). The
inverse is total by the convention: the unique preimage on `[0,1/2]` for
`0 ≤ h ≤ log 2`, the value `0` below the range and the maximizer `1/2` above
it. The paper only uses the inverse on `[0, log 2]` (base two: `[0,1]`).
-/

/-- E1: existence and uniqueness of the preimage on the lower half. -/
theorem exists_binaryEntropy_eq {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ Real.log 2) :
    ∃! q, q ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ binaryEntropy q = h := by
  have hcont : ContinuousOn binaryEntropy (Set.Icc (0 : ℝ) (1 / 2)) :=
    continuous_binaryEntropy.mono (Set.Icc_subset_Icc_right (by norm_num))
  have hmem : h ∈ Set.Icc (binaryEntropy 0) (binaryEntropy (1 / 2)) := by
    rw [binaryEntropy_zero, binaryEntropy_half]
    exact ⟨hh0, hh1⟩
  obtain ⟨q, hq, hqh⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  refine ⟨q, ⟨hq, hqh⟩, ?_⟩
  rintro q' ⟨hq', hq'h⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := strictMonoOn_binaryEntropy hq' hq hlt
    linarith
  · have h := strictMonoOn_binaryEntropy hq hq' hgt
    linarith

/-- E2: the inverse, total by the convention described above. -/
def binaryEntropyInv (h : ℝ) : ℝ :=
  if hr : 0 ≤ h ∧ h ≤ Real.log 2 then
    Classical.choose (exists_binaryEntropy_eq hr.1 hr.2)
  else if h < 0 then 0 else 1 / 2

/-- The specification of the chosen preimage, spelled out. -/
private lemma exists_binaryEntropy_eq_choose_spec_aux {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ Real.log 2) :
    (Classical.choose (exists_binaryEntropy_eq hh0 hh1) ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      binaryEntropy (Classical.choose (exists_binaryEntropy_eq hh0 hh1)) = h) ∧
      ∀ y, (y ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ binaryEntropy y = h) →
        y = Classical.choose (exists_binaryEntropy_eq hh0 hh1) :=
  Classical.choose_spec (exists_binaryEntropy_eq hh0 hh1)

/-- The chosen branch of the inverse on the range. -/
private lemma binaryEntropyInv_of_mem_aux {h : ℝ} (hh : 0 ≤ h ∧ h ≤ Real.log 2) :
    binaryEntropyInv h = Classical.choose (exists_binaryEntropy_eq hh.1 hh.2) := by
  rw [binaryEntropyInv, dite_eq_left hh]

/-- Binary entropy is nonnegative on the lower half. -/
private lemma binaryEntropy_nonneg_aux {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    0 ≤ binaryEntropy q := by
  rw [← binaryEntropy_zero]
  exact strictMonoOn_binaryEntropy.monotoneOn
    (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 (1 / 2)) ⟨hq0, hq1⟩ hq0

/-- Binary entropy is at most `log 2` on the lower half. -/
private lemma binaryEntropy_le_log_two_aux {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    binaryEntropy q ≤ Real.log 2 := by
  rw [← binaryEntropy_half]
  exact strictMonoOn_binaryEntropy.monotoneOn ⟨hq0, hq1⟩
    (⟨by norm_num, le_rfl⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2)) hq1

/-- E3: left inverse on the range. -/
theorem binaryEntropy_binaryEntropyInv {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ Real.log 2) :
    binaryEntropy (binaryEntropyInv h) = h := by
  rw [binaryEntropyInv_of_mem_aux ⟨hh0, hh1⟩]
  exact (exists_binaryEntropy_eq_choose_spec_aux hh0 hh1).1.2

/-- E4: right inverse on the lower half. -/
theorem binaryEntropyInv_binaryEntropy {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    binaryEntropyInv (binaryEntropy q) = q := by
  have hh0 := binaryEntropy_nonneg_aux hq0 hq1
  have hh1 := binaryEntropy_le_log_two_aux hq0 hq1
  rw [binaryEntropyInv_of_mem_aux ⟨hh0, hh1⟩]
  exact ((exists_binaryEntropy_eq_choose_spec_aux hh0 hh1).2 q ⟨⟨hq0, hq1⟩, rfl⟩).symm

/-- E5: the inverse takes values in the lower half above entropy zero. -/
theorem binaryEntropyInv_mem {h : ℝ} (hh0 : 0 ≤ h) :
    binaryEntropyInv h ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  by_cases hh1 : h ≤ Real.log 2
  · rw [binaryEntropyInv_of_mem_aux ⟨hh0, hh1⟩]
    exact (exists_binaryEntropy_eq_choose_spec_aux hh0 hh1).1.1
  · have hnd : ¬ (0 ≤ h ∧ h ≤ Real.log 2) := fun h' => hh1 h'.2
    have hnn : ¬ h < 0 := not_lt.mpr hh0
    rw [binaryEntropyInv, dite_eq_right hnd, ite_eq_right hnn]
    exact ⟨by norm_num, le_rfl⟩

/-- E6: endpoint values. -/
theorem binaryEntropyInv_zero : binaryEntropyInv 0 = 0 := by
  have h := binaryEntropyInv_binaryEntropy (le_rfl : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [binaryEntropy_zero] at h
  exact h

theorem binaryEntropyInv_log_two : binaryEntropyInv (Real.log 2) = 1 / 2 := by
  have h := binaryEntropyInv_binaryEntropy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2)
  rw [binaryEntropy_half] at h
  exact h

/-- E7: the totalizing branches. -/
theorem binaryEntropyInv_of_neg {h : ℝ} (hh : h < 0) : binaryEntropyInv h = 0 := by
  have hnd : ¬ (0 ≤ h ∧ h ≤ Real.log 2) := fun h' => not_le_of_gt hh h'.1
  rw [binaryEntropyInv, dite_eq_right hnd, ite_eq_left hh]

theorem binaryEntropyInv_of_gt {h : ℝ} (hh : Real.log 2 < h) :
    binaryEntropyInv h = 1 / 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnd : ¬ (0 ≤ h ∧ h ≤ Real.log 2) := fun h' => not_le_of_gt hh h'.2
  have hnn : ¬ h < 0 := by linarith
  rw [binaryEntropyInv, dite_eq_right hnd, ite_eq_right hnn]

/-- E8: strict increase on the range. -/
theorem strictMonoOn_binaryEntropyInv :
    StrictMonoOn binaryEntropyInv (Set.Icc 0 (Real.log 2)) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  have hq₁ := binaryEntropyInv_mem hh₁.1
  have hq₂ := binaryEntropyInv_mem hh₂.1
  have hf₁ := binaryEntropy_binaryEntropyInv hh₁.1 hh₁.2
  have hf₂ := binaryEntropy_binaryEntropyInv hh₂.1 hh₂.2
  by_contra hle
  have hge : binaryEntropyInv h₂ ≤ binaryEntropyInv h₁ := not_lt.mp hle
  have h := strictMonoOn_binaryEntropy.monotoneOn hq₂ hq₁ hge
  linarith

/-- E9: continuity on the range. -/
theorem continuousOn_binaryEntropyInv :
    ContinuousOn binaryEntropyInv (Set.Icc 0 (Real.log 2)) := by
  intro h₀ hh₀
  have hq₀ : binaryEntropyInv h₀ ∈ Set.Icc (0 : ℝ) (1 / 2) := binaryEntropyInv_mem hh₀.1
  have hfh₀ : binaryEntropy (binaryEntropyInv h₀) = h₀ :=
    binaryEntropy_binaryEntropyInv hh₀.1 hh₀.2
  change Tendsto binaryEntropyInv (𝓝[Set.Icc 0 (Real.log 2)] h₀) (𝓝 (binaryEntropyInv h₀))
  rw [tendsto_order]
  constructor
  · intro b hb
    by_cases hb0 : b < 0
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hm : 0 ≤ binaryEntropyInv h := (binaryEntropyInv_mem hh.1).1
      linarith
    · let c := (b + binaryEntropyInv h₀) / 2
      have hc_mem : c ∈ Set.Icc (0 : ℝ) (1 / 2) :=
        ⟨by dsimp [c]; linarith [hq₀.1], by dsimp [c]; linarith [hq₀.2]⟩
      have hcβ : c < binaryEntropyInv h₀ := by dsimp [c]; linarith
      have hbc : b < c := by dsimp [c]; linarith
      have hfc : binaryEntropy c < h₀ := by
        rw [← hfh₀]
        exact strictMonoOn_binaryEntropy hc_mem hq₀ hcβ
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hfc)] with h hh hhc
      have hγc' : binaryEntropy c < h := hhc
      have hd_mem := binaryEntropyInv_mem hh.1
      have hfd := binaryEntropy_binaryEntropyInv hh.1 hh.2
      have hcd : c < binaryEntropyInv h := by
        by_contra hle
        have h1 := strictMonoOn_binaryEntropy.monotoneOn hd_mem hc_mem (not_lt.mp hle)
        linarith
      exact hbc.trans hcd
  · intro b hb
    by_cases hb1 : 1 / 2 < b
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hm : binaryEntropyInv h ≤ 1 / 2 := (binaryEntropyInv_mem hh.1).2
      linarith
    · let c := (binaryEntropyInv h₀ + b) / 2
      have hc_mem : c ∈ Set.Icc (0 : ℝ) (1 / 2) :=
        ⟨by dsimp [c]; linarith [hq₀.1],
          by dsimp [c]; linarith [hq₀.2, not_lt.mp hb1]⟩
      have hβc : binaryEntropyInv h₀ < c := by dsimp [c]; linarith
      have hcb : c < b := by dsimp [c]; linarith
      have hfc : h₀ < binaryEntropy c := by
        rw [← hfh₀]
        exact strictMonoOn_binaryEntropy hq₀ hc_mem hβc
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hfc)] with h hh hhc
      have hγc' : h < binaryEntropy c := hhc
      have hd_mem := binaryEntropyInv_mem hh.1
      have hfd := binaryEntropy_binaryEntropyInv hh.1 hh.2
      have hdc : binaryEntropyInv h < c := by
        by_contra hle
        have h1 := strictMonoOn_binaryEntropy.monotoneOn hc_mem hd_mem (not_lt.mp hle)
        linarith
      exact hdc.trans hcb

/-- E10: the base-two binary entropy. -/
def binaryEntropy2 (q : ℝ) : ℝ := binaryEntropy q / Real.log 2

theorem binaryEntropy2_zero : binaryEntropy2 0 = 0 := by
  rw [binaryEntropy2, binaryEntropy_zero, zero_div]

theorem binaryEntropy2_one : binaryEntropy2 1 = 0 := by
  rw [binaryEntropy2, binaryEntropy_one, zero_div]

theorem binaryEntropy2_half : binaryEntropy2 (1 / 2) = 1 := by
  rw [binaryEntropy2, binaryEntropy_half, div_self (Real.log_pos (by norm_num)).ne']

theorem continuous_binaryEntropy2 : ContinuousOn binaryEntropy2 (Set.Icc 0 1) :=
  continuous_binaryEntropy.div_const _

theorem binaryEntropy2_symm {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    binaryEntropy2 (1 - q) = binaryEntropy2 q := by
  rw [binaryEntropy2, binaryEntropy2, binaryEntropy_symm hq0 hq1]

theorem strictMonoOn_binaryEntropy2 : StrictMonoOn binaryEntropy2 (Set.Icc 0 (1 / 2)) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  exact div_lt_div_of_pos_right (strictMonoOn_binaryEntropy hq₁ hq₂ hlt)
    (Real.log_pos (by norm_num))

/-- E11: the base-two inverse. -/
def binaryEntropy2Inv (h : ℝ) : ℝ := binaryEntropyInv (h * Real.log 2)

theorem binaryEntropy2_binaryEntropy2Inv {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    binaryEntropy2 (binaryEntropy2Inv h) = h := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh0' : 0 ≤ h * Real.log 2 := mul_nonneg hh0 hlog2.le
  have hh1' : h * Real.log 2 ≤ Real.log 2 := by
    simpa using mul_le_mul_of_nonneg_right hh1 hlog2.le
  rw [binaryEntropy2Inv, binaryEntropy2, binaryEntropy_binaryEntropyInv hh0' hh1',
    mul_div_cancel_right₀ _ hlog2.ne']

theorem binaryEntropy2Inv_binaryEntropy2 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    binaryEntropy2Inv (binaryEntropy2 q) = q := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [binaryEntropy2Inv, binaryEntropy2, div_mul_cancel₀ _ hlog2]
  exact binaryEntropyInv_binaryEntropy hq0 hq1

theorem binaryEntropy2Inv_zero : binaryEntropy2Inv 0 = 0 := by
  rw [binaryEntropy2Inv, zero_mul, binaryEntropyInv_zero]

theorem binaryEntropy2Inv_one : binaryEntropy2Inv 1 = 1 / 2 := by
  rw [binaryEntropy2Inv, one_mul, binaryEntropyInv_log_two]

theorem binaryEntropy2Inv_of_neg {h : ℝ} (hh : h < 0) : binaryEntropy2Inv h = 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binaryEntropy2Inv]
  exact binaryEntropyInv_of_neg (mul_neg_of_neg_of_pos hh hlog2)

theorem binaryEntropy2Inv_of_gt {h : ℝ} (hh : 1 < h) : binaryEntropy2Inv h = 1 / 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log 2 < h * Real.log 2 := by
    simpa using mul_lt_mul_of_pos_right hh hlog2
  rw [binaryEntropy2Inv]
  exact binaryEntropyInv_of_gt hlt

theorem strictMonoOn_binaryEntropy2Inv : StrictMonoOn binaryEntropy2Inv (Set.Icc 0 1) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh₁' : h₁ * Real.log 2 ∈ Set.Icc (0 : ℝ) (Real.log 2) :=
    ⟨mul_nonneg hh₁.1 hlog2.le, by simpa using mul_le_mul_of_nonneg_right hh₁.2 hlog2.le⟩
  have hh₂' : h₂ * Real.log 2 ∈ Set.Icc (0 : ℝ) (Real.log 2) :=
    ⟨mul_nonneg hh₂.1 hlog2.le, by simpa using mul_le_mul_of_nonneg_right hh₂.2 hlog2.le⟩
  exact strictMonoOn_binaryEntropyInv hh₁' hh₂' (mul_lt_mul_of_pos_right hlt hlog2)

theorem continuousOn_binaryEntropy2Inv : ContinuousOn binaryEntropy2Inv (Set.Icc 0 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmaps : Set.MapsTo (fun h : ℝ => h * Real.log 2) (Set.Icc 0 1)
      (Set.Icc 0 (Real.log 2)) := by
    intro h hh
    exact ⟨mul_nonneg hh.1 hlog2.le, by simpa using mul_le_mul_of_nonneg_right hh.2 hlog2.le⟩
  change ContinuousOn (fun h : ℝ => binaryEntropyInv (h * Real.log 2)) (Set.Icc 0 1)
  exact continuousOn_binaryEntropyInv.comp' (continuousOn_id.mul continuousOn_const) hmaps

end

end Decoupling.Probability
