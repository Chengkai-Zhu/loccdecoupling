import Decoupling.LOCC.SchmidtNumber
import Decoupling.Information.PrescribedComponent
import QIT.States.Geometry.FuchsVdG

/-! # Lifting an approximate Schmidt-number bound to pure amplitudes

Pad the ensemble reference before applying Uhlmann. Orthogonally projecting
the new purification onto the old one preserves the branchwise rank bound.
-/

open QIT Decoupling.Information

namespace Decoupling.LOCC
noncomputable section
variable {a b X : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype X] [DecidableEq X]

private theorem scaled_rank_le (z : ℂ) (v : a × b → ℂ) {D : ℕ} (h : schmidtRank v ≤ D) :
    schmidtRank (fun x ↦ z * v x) ≤ D := by
  by_cases hz : z = 0
  · simp only [hz, zero_mul, schmidtRank_zero, Nat.zero_le]
  · rwa [schmidtRank_cmul_ne_zero hz]

/-- A purification with sufficiently many reference labels and low-rank slices,
allowing zero slices at unused labels. -/
theorem reliabilityLift_reference (σ : State (a × b)) {D : ℕ} (hD : schmidtNumber σ ≤ D) :
    ∃ (m : ℕ) (Ψ : PureVector (Fin m × (a × b))), Fintype.card (a × b) ≤ m ∧
      Ψ.Purifies σ ∧ ∀ i, schmidtRank (fun x ↦ Ψ.amp (i,x)) ≤ D := by
  obtain ⟨k, w, v, hw, hv, hd⟩ := schmidtNumber_le_iff.mp hD
  let l := Fintype.card (a × b)
  let f : Fin (k+l) → a × b → ℂ :=
    Fin.addCases (fun i x ↦ (Real.sqrt (w i) : ℂ) * v i x) (fun _ _ ↦ 0)
  let F : Fin (k+l) × (a × b) → ℂ := fun z ↦ f z.1 z.2
  have he : partialTraceA (rankOneMatrix F) = σ.matrix := by
    ext x y
    rw [hd, Matrix.sum_apply]
    change (∑ i, f i x * star (f i y)) = _
    rw [Fin.sum_univ_add]
    simp only [f, Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.smul_apply, rankOneMatrix_apply, Complex.real_smul, star_mul]
    have hs : (Real.sqrt (w i) : ℂ) * (Real.sqrt (w i) : ℂ) = (w i : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw i)]
    rw [show star (Real.sqrt (w i) : ℂ) = ↑(Real.sqrt (w i)) by simp, ← hs]
    ring
  have hn : (rankOneMatrix F).trace = 1 := by
    rw [← partialTraceA_trace, he, σ.trace_eq_one]
  refine ⟨k+l, ⟨F, hn⟩, Nat.le_add_left _ _, he, ?_⟩
  intro i
  change schmidtRank (f i) ≤ D
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [f, Fin.addCases_left]
    exact scaled_rank_le _ _ (hv j)
  · simp only [f, Fin.addCases_right, schmidtRank_zero, Nat.zero_le]

/-- Exact residual and projected norms in the amplitude convention. -/
theorem reliabilityLift_projection (Ψ Φ : PureVector X) :
    ampNormSq (Ψ.overlap Φ • Ψ.amp) = Ψ.overlapSq Φ ∧
    ampNormSq (Φ.amp - Ψ.overlap Φ • Ψ.amp) = 1 - Ψ.overlapSq Φ := by
  have hn (V : PureVector X) : ampNormSq V.amp = 1 := by
    rw [ampNormSq_eq_rankOneMatrix_trace_re, V.trace_rankOne_eq_one, Complex.one_re]
  have hproj : ampNormSq (Ψ.overlap Φ • Ψ.amp) = Ψ.overlapSq Φ := by
    simp only [ampNormSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum]
    rw [show ∑ i, Complex.normSq (Ψ.amp i) = 1 from hn Ψ, mul_one]
    rfl
  refine ⟨hproj, ?_⟩
  have hcross : (∑ i, Φ.amp i * star ((Ψ.overlap Φ • Ψ.amp) i)) =
      (Ψ.overlapSq Φ : ℂ) := by
    rw [PureVector.overlapSq_eq_normSq, Complex.normSq_eq_conj_mul_self]
    change _ = star (Ψ.overlap Φ) * (∑ i, star (Ψ.amp i) * Φ.amp i)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, star_mul]
    ring
  simp only [ampNormSq, Pi.sub_apply, Complex.normSq_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum]
  change ampNormSq Φ.amp + ampNormSq (Ψ.overlap Φ • Ψ.amp) -
    2 * (∑ i, Φ.amp i * star ((Ψ.overlap Φ • Ψ.amp) i)).re = _
  rw [hn, hproj, hcross, Complex.ofReal_re]
  ring

/-- A purification of the exact target is close in Euclidean norm to an
amplitude with Schmidt rank at most `D` in every branch. -/
theorem reliabilityLift (ρ σ : State (a × b)) (D : ℕ) (hD : schmidtNumber σ ≤ D) :
    ∃ (m : ℕ) (Φ : PureVector (Fin m × (a × b))) (B : Fin m × (a × b) → ℂ),
      Φ.Purifies ρ ∧ (∀ i, schmidtRank (fun x ↦ B (i,x)) ≤ D) ∧
      ampNorm B ≤ 1 ∧ ampNorm (Φ.amp - B) ≤ Real.sqrt (traceNorm (σ.matrix - ρ.matrix)) := by
  obtain ⟨m, Ψ, hm, hΨ, hrank⟩ := reliabilityLift_reference σ hD
  obtain ⟨Φ, hΦ, he⟩ := PureVector.exists_purification_with_overlapSq_eq_squaredFidelity
    (σ := ρ) hΨ (by simpa using hm)
  obtain ⟨hp, hd⟩ := reliabilityLift_projection Ψ Φ
  refine ⟨m, Φ, Ψ.overlap Φ • Ψ.amp, hΦ, fun i ↦ scaled_rank_le _ _ (hrank i), ?_, ?_⟩
  · rw [ampNorm, hp, he, Real.sqrt_le_one]
    exact σ.squaredFidelity_le_one ρ
  · rw [ampNorm, hd, he]
    apply Real.sqrt_le_sqrt
    have h := σ.one_sub_squaredFidelity_le_two_mul_normalizedTraceDistance ρ
    unfold State.normalizedTraceDistance QIT.normalizedTraceDistance QIT.traceNormDistance at h
    linarith

end
end Decoupling.LOCC
