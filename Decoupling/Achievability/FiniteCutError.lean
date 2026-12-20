import Decoupling.Achievability.FiniteCut
import Decoupling.LOCC.GateSimulationTree
import QIT.OneShot.GentleMeasurement

/-!
# Trace norm error of cutting the control

Both unitaries agree on the retained subspace. Applying the gentle projector
bound once to each output gives the full trace norm cost for an arbitrary
mixed input and arbitrary reference, with no dependence on their dimensions.
-/

open scoped MatrixOrder ComplexOrder Matrix
open Decoupling.Representation QIT Decoupling.LOCC

namespace Decoupling.Achievability
noncomputable section

private theorem gentle_agreement {X : Type} [Fintype X] [DecidableEq X]
    (ρ : State X) (P U V : CMatrix X) (hp : P.PosSemidef) (hid : P * P = P)
    (hu : U ∈ Matrix.unitaryGroup X ℂ) (hv : V ∈ Matrix.unitaryGroup X ℂ)
    (he : U * P = V * P) :
    traceNorm (U * ρ.matrix * Uᴴ - V * ρ.matrix * Vᴴ) ≤
      4 * Real.sqrt (1 - (P * ρ.matrix).trace.re) := by
  let A := P * ρ.matrix * P
  let L := unitaryChannel U hu
  let T := unitaryChannel V hv
  have ha : L.map A = T.map A := by
    simp only [L, T, unitaryChannel_map]
    have ht : P * Uᴴ = P * Vᴴ := by
      simpa only [Matrix.conjTranspose_mul, hp.isHermitian.eq] using
        congrArg Matrix.conjTranspose he
    simp only [A, ← Matrix.mul_assoc, he]
    rw [Matrix.mul_assoc, ht, ← Matrix.mul_assoc]
  have hb := gentle_projector P hp hid ρ
  have hc : traceNorm (ρ.matrix - A) ≤ 2 * Real.sqrt (1 - (P * ρ.matrix).trace.re) := by
    rw [← traceNorm_neg, neg_sub]
    exact hb
  have h1 := (traceNorm_channel_map_le' L _).trans hc
  have h2 := (traceNorm_channel_map_le' T _).trans hb
  rw [map_sub, ha] at h1
  rw [map_sub] at h2
  rw [← unitaryChannel_map U hu, ← unitaryChannel_map V hv]
  rw [← sub_add_sub_cancel (L.map ρ.matrix) (T.map A) (T.map ρ.matrix)]
  exact (traceNorm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

namespace FiniteControl
variable {r n s : ℕ} {D : Mat r} {C : PolarControl r} {p : ℝ}
  {R : Type} [Fintype R] [DecidableEq R]

private def keep (F : FiniteControl r n s D C p) (h : ℕ) (R : Type) [DecidableEq R] :
    CMatrix ((Fin F.M × Word r s) × R) :=
  Matrix.diagonal (fun a ↦ if phaseDistance (F.x a.1.1 : Mat r) ≤ (h : ℝ) / n then 1 else 0)

private theorem keep_projection (F : FiniteControl r n s D C p) (h : ℕ) :
    (F.keep h R).PosSemidef ∧ F.keep h R * F.keep h R = F.keep h R := by
  constructor
  · exact Matrix.PosSemidef.diagonal fun _ ↦ ite_nonneg zero_le_one le_rfl
  · rw [keep, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp

private theorem keep_agreement (F : FiniteControl r n s D C p) (h : ℕ) :
    Matrix.kronecker (finiteGate s (cutControl n h F.x)) (1 : CMatrix R) * F.keep h R =
      Matrix.kronecker (finiteGate s F.x) (1 : CMatrix R) * F.keep h R := by
  ext ⟨⟨i, α⟩, u⟩ ⟨⟨j, β⟩, v⟩
  simp only [keep, Matrix.mul_diagonal, Matrix.kronecker, Matrix.kroneckerMap_apply,
    finiteGate, Matrix.of_apply]
  by_cases hij : i = j
  · subst j
    unfold cutControl
    split <;> simp_all
  · simp [hij]

private theorem keep_error (F : FiniteControl r n s D C p) (h : ℕ)
    (ω : State (Word r s × R)) :
    let ρ := (F.g.state.prod ω).reindex (Equiv.prodAssoc (Fin F.M) (Word r s) R).symm
    1 - (F.keep h R * ρ.matrix).trace.re = F.cutMass h := by
  intro ρ
  rw [← Complex.one_re, ← ρ.trace_eq_one, ← Complex.sub_re, ← Matrix.trace_sub]
  rw [Matrix.trace, Fintype.sum_prod_type, Fintype.sum_prod_type, Complex.re_sum, cutMass]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [keep, Matrix.diag_apply, Matrix.sub_apply, Matrix.diagonal_mul]
  by_cases hi : phaseDistance (F.x i : Mat r) ≤ (h : ℝ) / n
  · simp [hi]
  · simp only [hi, ↓reduceIte, zero_mul, sub_zero, ρ, State.reindex_matrix, State.prod,
      Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.prodAssoc_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
      ← Finset.mul_sum]
    have ht : ∑ α, ∑ u, ω.matrix (α, u) (α, u) = 1 := by
      simpa only [Matrix.trace, Fintype.sum_prod_type, Matrix.diag_apply] using ω.trace_eq_one
    rw [ht, mul_one, PureVector.state_matrix_apply, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The full trace norm error before decoding, uniformly over extensions. -/
theorem cut_error (F : FiniteControl r n s D C p) (h : ℕ) (ω : State (Word r s × R)) :
    traceNorm (finiteOutput (cutControl n h F.x) F.g ω - finiteOutput F.x F.g ω) ≤
      4 * Real.sqrt (F.cutMass h) := by
  let ρ := (F.g.state.prod ω).reindex (Equiv.prodAssoc (Fin F.M) (Word r s) R).symm
  have h1 : (1 : CMatrix R) ∈ Matrix.unitaryGroup R ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simp
  obtain ⟨hp, hid⟩ := F.keep_projection (R := R) h
  rw [← F.keep_error h ω]
  exact gentle_agreement ρ (F.keep h R) _ _ hp hid
    (Matrix.kronecker_mem_unitary (finiteGate_unitary _ _) h1)
    (Matrix.kronecker_mem_unitary (finiteGate_unitary _ _) h1) (F.keep_agreement h)

/-- The same error budget is valid after any trace-preserving decoder. -/
theorem decoded_cut_error {Y : Type} [Fintype Y] [DecidableEq Y]
    (F : FiniteControl r n s D C p) (h : ℕ) (ω : State (Word r s × R))
    (Φ : Channel ((Fin F.M × Word r s) × R) Y) :
    traceNorm (Φ.map (finiteOutput (cutControl n h F.x) F.g ω) -
      Φ.map (finiteOutput F.x F.g ω)) ≤ 4 * Real.sqrt (F.cutMass h) := by
  rw [← map_sub]
  exact (traceNorm_channel_map_le' Φ _).trans (F.cut_error h ω)

end FiniteControl
end
end Decoupling.Achievability
