import Decoupling.Representation.WeylMultiplicity
import Decoupling.Representation.WeylTriangular
import Decoupling.Representation.WeylCount
import Decoupling.Representation.WeylHighest

/-!
# The Weyl dimension bound for tensor-power multiplicities

Evaluate at a polytabloid. Upper triangular matrices act by a character, so
polynomial density reduces the image to the lower unitriangular orbit span.
There are r(r-1)/2 free entries and each has degree at most n.
-/

open QIT QIT.TensorPower Matrix

namespace Decoupling.Representation
noncomputable section

variable {r n : ℕ} (p : DominantWeight r n)

private theorem eval_tensor_orbit (v : WordSpace r n) (φ : Module.Dual ℂ (WordSpace r n)) :
    ∃ f : MvPolynomial (Fin r × Fin r) ℂ, ∀ A : CMatrix (Fin r),
      MvPolynomial.eval (fun ij ↦ A ij.1 ij.2) f = φ (tensorPowMatrixPi A n *ᵥ v) := by
  refine ⟨∑ x : Fin n → Fin r, ∑ y : Fin n → Fin r,
    (∏ i, MvPolynomial.X (x i,y i)) * MvPolynomial.C (v y) *
      MvPolynomial.C (φ (wordBasisDelta r n x)), fun A ↦ ?_⟩
  have hd (w : WordSpace r n) : w = ∑ x, w x • wordBasisDelta r n x := by
    funext i
    simp [wordBasisDelta, Pi.single_apply]
  conv_rhs => rw [hd (tensorPowMatrixPi A n *ᵥ v)]
  simp only [map_sum, map_prod, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
    map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, tensorPowMatrixPi_apply, Finset.sum_mul]

/-- The span of a lower unitriangular orbit in tensor space. -/
def lowerOrbit (v : WordSpace r n) : Submodule ℂ (WordSpace r n) :=
  Submodule.span ℂ {w : WordSpace r n | ∃ L : CMatrix (Fin r),
    (∀ i j, i < j → L i j = 0) ∧ (∀ i, L i i = 1) ∧ w = tensorPowMatrixPi L n *ᵥ v}

/-- Triangular products suffice, without any invertibility assumption on A. -/
theorem tensor_polytabloid_mem_lowerOrbit (A : CMatrix (Fin r)) :
    tensorPowMatrixPi A n *ᵥ youngPolytabloid p ∈ lowerOrbit (youngPolytabloid p) := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  obtain ⟨f,hf⟩ := eval_tensor_orbit (youngPolytabloid p) φ
  rw [← hf]
  refine polynomial_zero_of_lower_upper f ?_ A
  intro L U hl hd hu
  obtain ⟨c,hc⟩ := upper_mulVec_polytabloid p U hu
  rw [hf, tensorPowMatrixPi_mul, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul,
    map_smul, (Submodule.mem_dualAnnihilator φ).mp hφ _
      (Submodule.subset_span ⟨L,hl,hd,rfl⟩), smul_zero]

theorem range_weylEvaluation :
    LinearMap.range (weylEvaluation p) = lowerOrbit (youngPolytabloid p) := by
  apply le_antisymm
  · rintro _ ⟨F,rfl⟩
    have hm := weyl_orbit_spans p _ (spechtInclusion_ne_zero p) F
    change F (spechtGenerator p) ∈ lowerOrbit (youngPolytabloid p)
    refine Submodule.span_induction
      (p := fun T _ ↦ T (spechtGenerator p) ∈ lowerOrbit (youngPolytabloid p))
      ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨U,rfl⟩
      exact tensor_polytabloid_mem_lowerOrbit p U.val
    · exact Submodule.zero_mem _
    · intro T S _ _ ht hs
      exact Submodule.add_mem _ ht hs
    · intro c T _ ht
      exact Submodule.smul_mem _ c ht
  · apply Submodule.span_le.mpr
    rintro _ ⟨L,_,_,rfl⟩
    let S := LinearMap.range (weylEvaluation p)
    refine Submodule.span_induction (p := fun A _ ↦ A *ᵥ youngPolytabloid p ∈ S)
      ?_ ?_ ?_ ?_ (tensorPowMatrixPi_mem_collectiveUnitarySpan n L)
    · rintro _ ⟨U,rfl⟩
      exact ⟨weylRepresentation p U (spechtInclusion p), rfl⟩
    · rw [Matrix.zero_mulVec]
      exact S.zero_mem
    · intro A B _ _ ha hb
      rw [Matrix.add_mulVec]
      exact S.add_mem ha hb
    · intro c A _ ha
      rw [Matrix.smul_mulVec]
      exact S.smul_mem _ ha

/-- The multiplicity of the Specht module of shape p satisfies the polynomial
dimension bound used in Eq. `sm:eq:shuffleinfo`. -/
theorem weyl_dimension_le :
    Module.finrank ℂ (WeylSpace p) ≤ (n + 1) ^ (r * (r - 1) / 2) := by
  rw [← LinearMap.finrank_range_of_inj (weylEvaluation_injective p), range_weylEvaluation]
  exact lower_orbit_finrank_le _

theorem weyl_dimension_pos : 0 < Module.finrank ℂ (WeylSpace p) := by
  have : Nontrivial (WeylSpace p) := ⟨spechtInclusion p, 0, spechtInclusion_ne_zero p⟩
  have : FiniteDimensional ℂ (WeylSpace p) :=
    FiniteDimensional.of_injective _ (weylEvaluation_injective p)
  exact Module.finrank_pos

end
end Decoupling.Representation
