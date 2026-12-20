import Decoupling.LOCC.SupportRepair

/-!
# Normalizing the supported component of a nearby state

Projection onto the target support followed by normalization cannot increase
the normalized trace distance to the target. This is a statement about the
conditional state. The operational repair takes that state as its input.
-/

open QIT Matrix
open scoped ComplexOrder MatrixOrder

namespace Decoupling.LOCC

noncomputable section

variable {X a b : Type} [Fintype X] [DecidableEq X]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Probability that μ lies in the support of σ. -/
def supportMass (σ μ : State X) : ℝ :=
  (repairSupport σ * μ.matrix * repairSupport σ).trace.re

theorem supportMass_bounds (σ μ : State X) :
    1 - μ.normalizedTraceDistance σ ≤ supportMass σ μ ∧ supportMass σ μ ≤ 1 := by
  have hm : supportMass σ μ = (μ.matrix * repairSupport σ).trace.re := by
    rw [supportMass, Matrix.trace_mul_cycle, repairSupport_idem, Matrix.trace_mul_comm]
  rw [hm]
  constructor
  · rw [State.normalizedTraceDistance_comm, State.normalizedTraceDistance_eq_posPart_trace]
    have ht := hermitian_trace_mul_effect_le_posPart_trace _ _
      (σ.pos.isHermitian.sub μ.pos.isHermitian) (repairSupport_pos σ) (repairSupport_le_one σ)
    rw [Matrix.sub_mul, (repairSupport_fixes σ).2, Matrix.trace_sub, σ.trace_eq_one,
      Complex.sub_re, Complex.one_re] at ht
    linarith
  · have ht := trace_mul_posSemidef_re_nonneg μ.pos (Matrix.le_iff.mp (repairSupport_le_one σ))
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, μ.trace_eq_one,
      Complex.sub_re, Complex.one_re] at ht
    exact sub_nonneg.mp ht

private theorem compress_effect (σ : State X) {Q : CMatrix X} (hQ : Q.PosSemidef) (hu : Q ≤ 1) :
    let S := repairSupport σ
    (S * Q * S).PosSemidef ∧ S * Q * S ≤ 1 := by
  have hp := hQ.mul_mul_conjTranspose_same (repairSupport σ)
  have he := (Matrix.le_iff.mp hu).mul_mul_conjTranspose_same (repairSupport σ)
  rw [(repairSupport_pos σ).isHermitian.eq] at hp he
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, repairSupport_idem] at he
  exact ⟨hp, (Matrix.le_iff.mpr he).trans (repairSupport_le_one σ)⟩

/-- Normalization improves the trace-distance bound for the target in this support. -/
theorem normalizedTraceDistance_support_le (σ μ ν : State X)
    (hν : supportMass σ μ • ν.matrix = repairSupport σ * μ.matrix * repairSupport σ) :
    ν.normalizedTraceDistance σ ≤ μ.normalizedTraceDistance σ := by
  let S := repairSupport σ
  let Q := positiveSpectralProjector _ (σ.pos.isHermitian.sub ν.pos.isHermitian)
  have hQ : Q.PosSemidef := positiveSpectralProjector_posSemidef _ _
  obtain ⟨hpos, hle⟩ := compress_effect σ hQ (positiveSpectralProjector_le_one _ _)
  have ht := hermitian_trace_mul_effect_le_posPart_trace _ _
    (σ.pos.isHermitian.sub μ.pos.isHermitian) hpos hle
  have hv : S * (σ.matrix - μ.matrix) * S = σ.matrix - supportMass σ μ • ν.matrix := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hν]
    unfold S
    rw [(repairSupport_fixes σ).1, (repairSupport_fixes σ).2]
  have he : ((σ.matrix - μ.matrix) * (S * Q * S)).trace =
      ((σ.matrix - supportMass σ μ • ν.matrix) * Q).trace := by
    rw [← hv, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  have hν' : supportMass σ μ • ν.matrix ≤ ν.matrix :=
    smul_le_of_le_one_left ν.pos.nonneg (supportMass_bounds σ μ).2
  have hmono := trace_mul_posSemidef_re_nonneg (Matrix.le_iff.mp
    (sub_le_sub_left hν' σ.matrix)) hQ
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hmono
  rw [he] at ht
  rw [State.normalizedTraceDistance_comm ν, State.normalizedTraceDistance_comm μ,
    State.normalizedTraceDistance_eq_posPart_trace, State.normalizedTraceDistance_eq_posPart_trace,
    ← positiveSpectralProjector_score_eq_posPart_trace _ (σ.pos.isHermitian.sub ν.pos.isHermitian)]
  exact (sub_nonneg.mp hmono).trans ht

private theorem support_domination (σ ν : State X)
    (hν : repairSupport σ * ν.matrix * repairSupport σ = ν.matrix)
    {r : ℝ} (hf : (r : ℂ) • repairSupport σ ≤ σ.matrix)
    (p : unitInterval) (hd : ν.normalizedTraceDistance σ ≤ (p:ℝ)*r) :
    ((1 - (p:ℝ) : ℝ) : ℂ) • ν.matrix ≤ σ.matrix := by
  have hc := (Matrix.le_iff.mp (mixedDifferenceBound ν σ hd)).mul_mul_conjTranspose_same
    (repairSupport σ)
  rw [(repairSupport_pos σ).isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, repairSupport_idem, Matrix.mul_sub, Matrix.sub_mul, hν,
    (repairSupport_fixes σ).1, (repairSupport_fixes σ).2] at hc
  have hle := Matrix.le_iff.mpr hc
  rw [← real_smul_cMatrix] at hf hle
  rw [← real_smul_cMatrix]
  have h1 := hle.trans (by
    rw [mul_smul]
    exact smul_le_smul_of_nonneg_left hf p.2.1 : _ ≤ (p:ℝ) • σ.matrix)
  have h2 := smul_le_smul_of_nonneg_left h1 (sub_nonneg.mpr p.2.2)
  have h3 := add_nonneg (sub_nonneg.mpr h2) (smul_nonneg (sq_nonneg (p:ℝ)) σ.pos.nonneg)
  apply sub_nonneg.mp
  convert h3 using 1
  module

/-- Fix the target and the mixing fraction first. The resulting neighborhood works
for every input, including those with coherence between the two support sectors. -/
theorem mixedRepair_support_fraction (σ : State (a × b)) (p : unitInterval) (hp : 0 < (p:ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : State (a × b), μ.normalizedTraceDistance σ < δ →
      ∃ ν : State (a × b), 0 < supportMass σ μ ∧
        (supportMass σ μ : ℂ) • ν.matrix = repairSupport σ * μ.matrix * repairSupport σ ∧
        ν.normalizedTraceDistance σ ≤ μ.normalizedTraceDistance σ ∧
        ((1 - (p:ℝ) : ℝ) : ℂ) • ν.matrix ≤ σ.matrix ∧
        MixedRepair ν σ ((p:ℝ) * repairTeleportationCost a b) := by
  obtain ⟨r, hr, hf⟩ := repairSupport_floor σ
  refine ⟨min 1 ((p:ℝ)*r), by positivity, fun μ hd => ?_⟩
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hd
  have ht := (sub_pos.mpr h1).trans_le (supportMass_bounds σ μ).1
  have hm := μ.pos.mul_mul_conjTranspose_same (repairSupport σ)
  rw [(repairSupport_pos σ).isHermitian.eq] at hm
  obtain ⟨ν, hν⟩ := supportRepair_normalize_positive hm ht
  change supportMass σ μ • ν.matrix = _ at hν
  have hv := normalizedTraceDistance_support_le σ μ ν hν
  have hfix : repairSupport σ * ν.matrix * repairSupport σ = ν.matrix := by
    apply smul_right_injective _ ht.ne'
    dsimp only
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hν, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      repairSupport_idem, Matrix.mul_assoc, repairSupport_idem]
  have hdom := support_domination σ ν hfix hf p (hv.trans h2.le)
  obtain ⟨τ, he⟩ := mixedResidual ν σ p hp hdom
  rw [real_smul_cMatrix] at hν
  exact ⟨ν, ht, hν, hv, hdom, he.symm ▸ mixedRepair_binary ν τ p⟩

theorem mixedRepair_support_near (σ : State (a × b)) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : State (a × b), μ.normalizedTraceDistance σ < δ →
      ∃ ν : State (a × b), 0 < supportMass σ μ ∧
        (supportMass σ μ : ℂ) • ν.matrix = repairSupport σ * μ.matrix * repairSupport σ ∧
        ∃ R : ℝ, R < η ∧ MixedRepair ν σ R := by
  obtain ⟨p, hp, hc⟩ := mixedSmallFraction (repairTeleportationCost a b) hη
  obtain ⟨δ, hd, h⟩ := mixedRepair_support_fraction σ p hp
  refine ⟨δ, hd, fun μ hμ => ?_⟩
  obtain ⟨ν, ht, he, _, _, hv⟩ := h μ hμ
  exact ⟨ν, ht, he, _, hc, hv⟩

end
end Decoupling.LOCC
