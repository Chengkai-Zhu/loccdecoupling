import Decoupling.Representation.OccupiedDecoder

/-!
# Matrix coefficients and the maximal decoder

Right translation on the span of the target coefficients lifts to the orthogonal
complement of the kernel of the coefficient map. Thus each row of a matrix of
source coefficients in this span gives an amplified intertwiner. Maximality
then forces the decoder projection to fix that row.
-/

open scoped InnerProductSpace
open QIT Matrix Decoupling.Achievability

namespace Decoupling.Representation

noncomputable section

variable {G X Y : Type} [Group G] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable (L : G →* Matrix.unitaryGroup X ℂ) (U : G →* Matrix.unitaryGroup Y ℂ)

namespace CoefficientDecoder

private def amp : G →* Matrix.unitaryGroup (Y × Y) ℂ where
  toFun g := ⟨_, Matrix.kronecker_mem_unitary (U g).2
    (show (1 : CMatrix Y) ∈ Matrix.unitaryGroup Y ℂ from (1 : Matrix.unitaryGroup Y ℂ).2)⟩
  map_one' := by
    apply Subtype.ext
    change Matrix.kronecker (U 1).1 (1 : CMatrix Y) = 1
    rw [map_one]
    exact Matrix.one_kronecker_one
  map_mul' g h := by
    apply Subtype.ext
    change Matrix.kronecker (U (g * h)).1 (1 : CMatrix Y) =
      Matrix.kronecker (U g).1 (1 : CMatrix Y) * Matrix.kronecker (U h).1 (1 : CMatrix Y)
    unfold Matrix.kronecker
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, map_mul]
    rfl

private def coeff : EuclideanSpace ℂ (Y × Y) →ₗ[ℂ] (G → ℂ) where
  toFun x g := ∑ a, ((amp U g).1 *ᵥ x.ofLp) (a, a)
  map_add' x y := by
    funext g
    simp only [WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c x := by
    funext g
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, RingHom.id_apply,
      Finset.smul_sum]

private theorem exists_lift {f : G → ℂ}
    (hf : f ∈ Submodule.span ℂ
      (Set.range fun ab : Y × Y ↦ fun g ↦ (U g).1 ab.1 ab.2)) :
    ∃ x ∈ (LinearMap.ker (coeff U))ᗮ, coeff U x = f := by
  have hle : Submodule.span ℂ
      (Set.range fun ab : Y × Y ↦ fun g ↦ (U g).1 ab.1 ab.2) ≤
      LinearMap.range (coeff U) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩, rfl⟩
    refine ⟨WithLp.toLp 2 (Pi.single (b,a) 1), ?_⟩
    funext g
    change ∑ i, ((amp U g).1 *ᵥ Pi.single (b,a) 1) (i,i) = (U g).1 a b
    rw [Matrix.mulVec_single_one]
    simp [amp, Matrix.col_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  obtain ⟨x, hx⟩ := hle hf
  let K := LinearMap.ker (coeff U)
  refine ⟨x - K.starProjection x, K.sub_starProjection_mem_orthogonal x, ?_⟩
  have hz : coeff U (K.starProjection x) = 0 :=
    LinearMap.mem_ker.mp (K.orthogonalProjectionOnto x).2
  rw [map_sub, hz, sub_zero, hx]

private def act (g : G) (x : EuclideanSpace ℂ (Y × Y)) : EuclideanSpace ℂ (Y × Y) :=
  WithLp.toLp 2 ((amp U g).1 *ᵥ x.ofLp)

private theorem translate (g h : G) (x : EuclideanSpace ℂ (Y × Y)) :
    coeff U (act U g x) h = coeff U x (h * g) := by
  change ∑ a, ((amp U h).1 *ᵥ ((amp U g).1 *ᵥ x.ofLp)) (a,a) =
    ∑ a, ((amp U (h * g)).1 *ᵥ x.ofLp) (a,a)
  rw [Matrix.mulVec_mulVec, map_mul]
  rfl

private theorem act_mem (g : G) {x : EuclideanSpace ℂ (Y × Y)}
    (hx : x ∈ (LinearMap.ker (coeff U))ᗮ) :
    act U g x ∈ (LinearMap.ker (coeff U))ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  have h : act U g⁻¹ y ∈ LinearMap.ker (coeff U) := by
    apply LinearMap.mem_ker.mpr
    funext h
    rw [translate, LinearMap.mem_ker.mp hy]
    rfl
  have he := (Submodule.mem_orthogonal _ _).mp hx _ h
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, act,
    WithLp.ofLp_toLp, Matrix.star_mulVec, map_inv] at he
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, act,
    WithLp.ofLp_toLp, Matrix.dotProduct_mulVec]
  change star y.ofLp ᵥ* (amp U g).1ᴴᴴ ⬝ᵥ x.ofLp = 0 at he
  rwa [Matrix.conjTranspose_conjTranspose] at he

private theorem lift_intertwines (P : CMatrix X) (i : X)
    (t : X → EuclideanSpace ℂ (Y × Y))
    (ht : ∀ j, t j ∈ (LinearMap.ker (coeff U))ᗮ)
    (he : ∀ j, coeff U (t j) = fun g ↦ (P * (L g).1) i j) (g : G) (j : X) :
    act U g (t j) = ∑ k, (L g).1 k j • t k := by
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp (LinearMap.ker (coeff U)).isCompl_orthogonal.disjoint
  · apply LinearMap.mem_ker.mpr
    rw [map_sub, sub_eq_zero]
    funext h
    rw [translate, he, map_sum, Finset.sum_apply]
    simp only [map_smul, he, Pi.smul_apply, smul_eq_mul, map_mul]
    change (P * ((L h).1 * (L g).1)) i j = _
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Submodule.sub_mem _ (act_mem U g (ht j))
      (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (ht k))

private theorem row_fixed (P : CMatrix X) (i : X)
    (h : ∀ j, (fun g ↦ (P * (L g).1) i j) ∈ Submodule.span ℂ
      (Set.range fun ab : Y × Y ↦ fun g ↦ (U g).1 ab.1 ab.2)) :
    ∀ j, (P * decoderProjection L U) i j = P i j := by
  choose t ht he using fun j ↦ exists_lift U (h j)
  let T : Matrix (Y × Y) X ℂ := Matrix.of fun y j ↦ (t j).ofLp y
  have hT (g : G) : Matrix.kronecker (U g).1 (1 : CMatrix Y) * T = T * (L g).1 := by
    ext y j
    have e := congrArg (fun x : EuclideanSpace ℂ (Y × Y) ↦ x.ofLp y)
      (lift_intertwines L U P i t ht he g j)
    simp only [act, WithLp.ofLp_toLp, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at e
    change ((amp U g).1 *ᵥ (t j).ofLp) y = (T * (L g).1) y j
    rw [e, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hfix := amplified_intertwiner_fixes_decoderProjection L U T hT
  have hrow (j : X) : ∑ a, T (a,a) j = P i j := by
    have e := congrFun (he j) 1
    change ∑ a, ((amp U 1).1 *ᵥ (t j).ofLp) (a,a) = (P * (L 1).1) i j at e
    rw [map_one, map_one] at e
    change ∑ a, ((1 : CMatrix (Y × Y)) *ᵥ (t j).ofLp) (a,a) = (P * 1) i j at e
    rwa [Matrix.one_mulVec, Matrix.mul_one] at e
  intro j
  rw [Matrix.mul_apply, ← hrow j]
  simp only [← hrow, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact congrArg (fun M : Matrix (Y × Y) X ℂ ↦ ∑ a, M (a,a) j) hfix

end CoefficientDecoder

/-- Coefficient containment forces the whole matrix to factor through the maximal
decoder projection. The matrix need not commute with the source representation. -/
theorem mul_decoderProjection_eq_of_coefficients_mem (P : CMatrix X)
    (h : ∀ i j, (fun g ↦ (P * (L g).1) i j) ∈ Submodule.span ℂ
      (Set.range fun ab : Y × Y ↦ fun g ↦ (U g).1 ab.1 ab.2)) :
    P * decoderProjection L U = P :=
  Matrix.ext fun i ↦ CoefficientDecoder.row_fixed L U P i (h i)

/-- A nonzero matrix annihilating the maximal decoder has a coefficient outside
the target coefficient space. -/
theorem exists_coefficient_notMem (P : CMatrix X) (hne : P ≠ 0)
    (hz : P * decoderProjection L U = 0) :
    ∃ i j, (fun g ↦ (P * (L g).1) i j) ∉ Submodule.span ℂ
      (Set.range fun ab : Y × Y ↦ fun g ↦ (U g).1 ab.1 ab.2) := by
  by_contra! h
  exact hne ((mul_decoderProjection_eq_of_coefficients_mem L U P h).symm.trans hz)

/-- A nonzero occupied failure block has a coefficient outside the degree-`h`
collective unitary coefficient space. -/
theorem occupied_exists_coefficient_notMem {r : ℕ} (s h : ℕ) (D : Mat r) (C : PolarControl r)
    (P : CMatrix (EIndex r (s+h) s D C)) (hne : P ≠ 0)
    (hz : P * occupiedProjection s h D C = 0) :
    ∃ i j, (fun U ↦ (P * (occupiedShift s h D C U).1) i j) ∉ Submodule.span ℂ
      (Set.range fun ab : Word r h × Word r h ↦ fun U ↦ diagUnitaryMatrix r h U ab.1 ab.2) :=
  exists_coefficient_notMem (occupiedShift s h D C) (diagUnitaryGroupHom r h) P hne hz

end

end Decoupling.Representation
