import Decoupling.LOCC.ReliabilityLift

/-! # From low-rank amplitudes to a normalized approximating state

A nonzero amplitude determines a ray. The closest point on that ray controls
the distance of the normalized vector to the target in pure-state trace distance.
-/
open QIT Decoupling.Information
namespace Decoupling.LOCC
noncomputable section

variable {a b X : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem trace_eq_ampNormSq (v : X → ℂ) :
    (rankOneMatrix v).trace = (ampNormSq v : ℂ) := by
  rw [rankOneMatrix_trace, dotProduct, ampNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  rfl

omit [DecidableEq X] in
private theorem ampNormSq_real_smul (t : ℝ) (v : X → ℂ) :
    ampNormSq ((t : ℂ) • v) = t ^ 2 * ampNormSq v := by
  simp [ampNormSq, Complex.normSq_mul, Finset.mul_sum, pow_two]

/-- Pure-state trace distance is bounded by the amplitude error before normalization. -/
theorem reliabilityLift_ray (Ψ Φ : PureVector X) (t : ℝ) :
    Ψ.state.normalizedTraceDistance Φ.state ≤ ampNorm (Φ.amp - (t : ℂ) • Ψ.amp) := by
  refine (Ψ.normalizedTraceDistance_le_sqrt_one_sub_overlapSq Φ).trans
    (Real.sqrt_le_sqrt ?_)
  have hn (V : PureVector X) : ampNormSq V.amp = 1 := by
    rw [ampNormSq_eq_rankOneMatrix_trace_re, V.trace_rankOne_eq_one, Complex.one_re]
  have hcross : (∑ i, Φ.amp i * star (((t : ℂ) • Ψ.amp) i)) =
      (t : ℂ) * Ψ.overlap Φ := by
    rw [PureVector.overlap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, star_mul, show star (t : ℂ) = (t : ℂ) by simp]
    ring
  simp only [ampNormSq, Pi.sub_apply, Complex.normSq_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum]
  change _ ≤ ampNormSq Φ.amp + ampNormSq ((t : ℂ) • Ψ.amp) -
    2 * (∑ i, Φ.amp i * star (((t : ℂ) • Ψ.amp) i)).re
  rw [hn, ampNormSq_real_smul, hn, hcross, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    PureVector.overlapSq_eq_normSq, Complex.normSq_apply]
  nlinarith [sq_nonneg (t - (Ψ.overlap Φ).re), sq_nonneg (Ψ.overlap Φ).im]

/-- Normalize the approximating ray and forget its reference register. -/
theorem reliabilityLiftNormalize_two {r : Type} [Fintype r] [DecidableEq r]
    (ρ : State (a × b)) (u v : r × (a × b) → ℂ) (K : ℕ) (ε : ℝ)
    (h : partialTraceA (rankOneMatrix u) = ρ.matrix) (hnorm : ampNorm u = 1)
    (herr : ampNorm (u-v) ≤ ε) (hε : ε < 1)
    (hrank : ∀ i, schmidtRank (fun x ↦ v (i,x)) ≤ K) :
    ∃ τ : State (a × b), schmidtNumber τ ≤ K ∧ traceNorm (τ.matrix - ρ.matrix) ≤ 2 * ε := by
  let t := ampNorm v
  have ht : 0 < t := by
    have htri := ampNorm_add_le (u-v) v
    rw [sub_add_cancel, hnorm] at htri
    unfold t
    linarith
  have hsq (w : r × (a × b) → ℂ) : ampNorm w ^ 2 = ampNormSq w :=
    Real.sq_sqrt (ampNormSq_nonneg w)
  let Φ : PureVector (r × (a × b)) := ⟨u, by
    rw [trace_eq_ampNormSq, ← hsq, hnorm]
    norm_num⟩
  let Ψ : PureVector (r × (a × b)) := ⟨((t⁻¹ : ℝ) : ℂ) • v, by
    rw [trace_eq_ampNormSq, ampNormSq_real_smul, ← hsq]
    change (((t⁻¹ ^ 2 * t ^ 2 : ℝ)) : ℂ) = 1
    rw [← mul_pow, inv_mul_cancel₀ ht.ne', one_pow, Complex.ofReal_one]⟩
  have hv : (t : ℂ) • Ψ.amp = v := by
    change (t : ℂ) • (((t⁻¹ : ℝ) : ℂ) • v) = _
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one, one_smul]
  refine ⟨Ψ.state.marginalB, schmidtNumber_le_iff.mpr ?_, ?_⟩
  · let e := Fintype.equivFin r
    refine ⟨Fintype.card r, fun _ ↦ (1 : ℝ), fun i x ↦ Ψ.amp (e.symm i,x),
      fun _ ↦ zero_le_one, ?_, ?_⟩
    · intro i
      change schmidtRank (fun x ↦ ((t⁻¹ : ℝ) : ℂ) * v (e.symm i,x)) ≤ K
      rw [schmidtRank_cmul_ne_zero (by exact_mod_cast (inv_ne_zero ht.ne'))]
      exact hrank _
    · ext x y
      rw [State.marginalB_matrix, PureVector.state_matrix, Matrix.sum_apply]
      unfold partialTraceA
      apply Fintype.sum_equiv e
      intro i
      simp [rankOneMatrix_apply]
  · have hd := reliabilityLift_ray Ψ Φ t
    rw [hv] at hd
    have hp : Ψ.state.normalizedTraceDistance Φ.state ≤ ε := hd.trans herr
    unfold State.normalizedTraceDistance QIT.normalizedTraceDistance QIT.traceNormDistance at hp
    rw [State.marginalB_matrix, ← h, ← partialTraceA_sub]
    refine (traceNorm_partialTraceA_le_matrix _).trans ?_
    change traceNorm (Ψ.state.matrix - Φ.state.matrix) ≤ _
    linarith

theorem reliabilityLiftNormalize {r : Type} [Fintype r] [DecidableEq r]
    (ρ : State (a × b)) (u v : r × (a × b) → ℂ) (K : ℕ) (ε : ℝ)
    (h : partialTraceA (rankOneMatrix u) = ρ.matrix) (hnorm : ampNorm u = 1)
    (herr : ampNorm (u-v) ≤ ε) (hε : ε < 1)
    (hrank : ∀ i, schmidtRank (fun x ↦ v (i,x)) ≤ K) :
    ∃ τ : State (a × b), schmidtNumber τ ≤ K ∧ traceNorm (τ.matrix - ρ.matrix) ≤ 6 * ε := by
  obtain ⟨τ, hτ, hd⟩ := reliabilityLiftNormalize_two ρ u v K ε h hnorm herr hε hrank
  exact ⟨τ, hτ, hd.trans (by linarith [ampNorm_nonneg (u-v)])⟩

end
end Decoupling.LOCC
