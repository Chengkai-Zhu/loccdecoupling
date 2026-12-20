import Decoupling.Probability.SignedCLT
import Mathlib.MeasureTheory.Measure.OpenPos

open scoped NNReal ProbabilityTheory

open MeasureTheory ProbabilityTheory Set

namespace Decoupling.Probability

noncomputable section

/-- The cumulative distribution function of the centered real Gaussian with unit variance. -/
def standardNormalCDF (x : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Iic x)

lemma gaussianReal_map_div_sqrt (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal 0 v).map (fun x => x / √(v : ℝ)) = gaussianReal 0 1 := by
  have hvpos : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hroot : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hvpos
  rw [gaussianReal_map_div_const]
  simp only [zero_div]
  congr 1
  have hden : NNReal.mk ((√(v : ℝ)) ^ 2) (sq_nonneg _) = v := by
    ext
    exact Real.sq_sqrt hvpos.le
  rw [hden, div_self hv]

/-- Scaling a nondegenerate centered Gaussian by its standard deviation normalizes its upper tail. -/
theorem gaussianReal_real_Ioi_eq_one_sub_standardNormalCDF (u : ℝ) (v : ℝ≥0)
    (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Ioi u) =
      1 - standardNormalCDF (u / √(v : ℝ)) := by
  have hvpos : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hroot : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hvpos
  calc
    (gaussianReal 0 v).real (Set.Ioi u) =
        ((gaussianReal 0 v).map (fun x => x / √(v : ℝ))).real
          (Set.Ioi (u / √(v : ℝ))) := by
      rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi]
      congr 1
      ext x
      simp only [mem_Ioi, mem_preimage]
      exact (div_lt_div_iff_of_pos_right hroot).symm
    _ = (gaussianReal 0 1).real (Set.Ioi (u / √(v : ℝ))) := by
      rw [gaussianReal_map_div_sqrt v hv]
    _ = (gaussianReal 0 1).real (Set.Iic (u / √(v : ℝ)))ᶜ := by rw [compl_Iic]
    _ = 1 - standardNormalCDF (u / √(v : ℝ)) :=
      probReal_compl_eq_one_sub measurableSet_Iic

theorem gaussianReal_one_real_Ioi (u : ℝ) :
    (gaussianReal 0 1).real (Set.Ioi u) = 1 - standardNormalCDF u := by
  simpa using gaussianReal_real_Ioi_eq_one_sub_standardNormalCDF u 1 one_ne_zero

/-- Every upper tail of a nondegenerate Gaussian has strictly positive probability. -/
theorem gaussianReal_real_Ioi_pos (u : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    0 < (gaussianReal 0 v).real (Set.Ioi u) := by
  have hpos : 0 < (gaussianReal 0 v) (Set.Ioi u) := by
    rw [gaussianReal_apply 0 hv]
    rw [setLIntegral_pos_iff (measurable_gaussianPDF 0 v)]
    rw [support_gaussianPDF hv, Set.univ_inter]
    exact Measure.measure_Ioi_pos volume u
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top (gaussianReal 0 v) (Set.Ioi u))

/-- Symmetry and absence of atoms determine the standard normal CDF at zero. -/
theorem standardNormalCDF_zero : standardNormalCDF 0 = 1 / 2 := by
  let μ : Measure ℝ := gaussianReal 0 1
  let _ : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have hmap : μ.map (fun x : ℝ => -x) = μ := by
    simpa [μ] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hsymm : μ.real (Set.Iic 0) = μ.real (Set.Ici 0) := by
    calc
      μ.real (Set.Iic 0) = (μ.map (fun x : ℝ => -x)).real (Set.Iic 0) := by rw [hmap]
      _ = μ.real ((fun x : ℝ => -x) ⁻¹' Set.Iic 0) :=
        map_measureReal_apply (by fun_prop) measurableSet_Iic
      _ = μ.real (Set.Ici 0) := by
        congr 1
        ext x
        change -x ≤ 0 ↔ 0 ≤ x
        exact neg_nonpos
  have hclosed : μ.real (Set.Ici 0) = μ.real (Set.Ioi 0) :=
    measureReal_congr Ioi_ae_eq_Ici.symm
  have htail : μ.real (Set.Ioi 0) = 1 - standardNormalCDF 0 := by
    simpa [μ] using gaussianReal_one_real_Ioi 0
  have hcdf : μ.real (Set.Iic 0) = standardNormalCDF 0 := rfl
  rw [hcdf] at hsymm
  linarith

theorem signedVariance_coe (p : unitInterval) :
    (signedVariance p : ℝ) = 2 * (p : ℝ) * (1 - p) := by
  rw [signedVariance, Real.coe_toNNReal]
  exact mul_nonneg (mul_nonneg (by norm_num) p.2.1) (sub_nonneg.mpr p.2.2)

theorem signedGaussian_real_Ioi_eq_one_sub_standardNormalCDF (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (u : ℝ) :
    (gaussianReal 0 (signedVariance p)).real (Set.Ioi u) =
      1 - standardNormalCDF (u / √(2 * (p : ℝ) * (1 - p))) := by
  rw [← signedVariance_coe p]
  exact gaussianReal_real_Ioi_eq_one_sub_standardNormalCDF u _
    (signedVariance_ne_zero p hp0 hp1)

end

end Decoupling.Probability
