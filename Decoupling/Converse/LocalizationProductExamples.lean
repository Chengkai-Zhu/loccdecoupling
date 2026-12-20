import Decoupling.Converse.LocalizationProduct

/-! Regression tests for single-site localization and the IID spectral gap. -/

open scoped MatrixOrder ComplexOrder
open QIT QIT.WireFam

namespace Decoupling.Converse

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ : State (a × b)) :
    localizationProj ρ (0 : Fin 1) = (localizationPurification ρ 1).state.matrix := by
  simpa [projectionIntersection] using projectionIntersection_localizationProj ρ 0

example (ρ : State (a × b)) (m : ℕ) (i : Fin (m + 1)) :
    matReindex (localizationSiteSplit a b i) (localizationProj ρ i) =
      Matrix.kronecker ρ.canonicalPurification.state.matrix
        (1 : CMatrix (LocalizationPair a b m × LocalizationPair a b m)) := by
  rw [localizationProj_eq_site]
  ext x y
  simp only [matReindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

example (ρ : State (a × b)) (m : ℕ) :
    let P := (localizationPurification ρ (m + 1)).state.matrix
    let A := projectionAverage (localizationProj (m := m) ρ)
    0 ≤ A - P ∧ A - P ≤ (1 - ((m + 1 : ℕ) : ℝ)⁻¹) • (1 - P) := by
  obtain ⟨_, _, _, _, _, h0, h1⟩ := projection_average_gap (Nat.succ_pos m)
    (localizationProj ρ) (localizationProj_isHermitian ρ) (localizationProj_idempotent ρ)
    (localizationProj_commute ρ)
  rw [projectionIntersection_localizationProj] at h0 h1
  exact ⟨h0, h1⟩

#print axioms LocalizationPair
#print axioms localizationSplit
#print axioms localizationPairSplit
#print axioms localizationSiteSplit
#print axioms localizationPurification
#print axioms localizationPurification_purifies
#print axioms localizationProj
#print axioms localizationProj_eq_site
#print axioms localizationProj_isHermitian
#print axioms localizationProj_idempotent
#print axioms localizationProj_commute
#print axioms projectionIntersection_localizationProj
#print axioms localizationProduct_exists

end Decoupling.Converse
