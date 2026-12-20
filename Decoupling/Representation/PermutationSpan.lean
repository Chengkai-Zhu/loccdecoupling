import Decoupling.Representation.CollectiveSpan

/-!
# The collective-unitary commutant is spanned by permutations

For a finite group action on a finite-dimensional complex vector space, average
an arbitrary projection onto the span of the group matrices over the left action.
Every column-to-column block of the resulting projection is in the commutant.
Thus any element of the bicommutant acts through this projection by left
multiplication. Applying this to the identity matrix shows that the element
itself belongs to the span. No restrictions on the degree or dimension are
needed.
-/

open Matrix QIT

namespace Decoupling.Representation

noncomputable section

variable {a : Type} [Fintype a] [DecidableEq a]

private def columnBlock (P : CMatrix a →ₗ[ℂ] CMatrix a) (j l : a) : CMatrix a :=
  Matrix.of fun k i ↦ P (Matrix.single i j 1) k l

private theorem mul_single_sum (A : CMatrix a) (i j : a) :
    A * Matrix.single i j 1 = ∑ m, A m i • Matrix.single m j 1 := by
  ext k l
  by_cases h : l = j
  · subst l
    simp [Matrix.sum_apply, Matrix.single_apply]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h]
    simp [Matrix.sum_apply, Ne.symm h]

private theorem columnBlock_mul (P : CMatrix a →ₗ[ℂ] CMatrix a)
    (A : CMatrix a) (i j k l : a) :
    (columnBlock P j l * A) k i = P (A * Matrix.single i j 1) k l := by
  rw [mul_single_sum, map_sum, Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

private theorem columnBlock_commute (P : CMatrix a →ₗ[ℂ] CMatrix a)
    {A : CMatrix a} (h : ∀ Y, P (A * Y) = A * P Y) (j l : a) :
    A * columnBlock P j l = columnBlock P j l * A := by
  ext k i
  rw [columnBlock_mul, h]
  rfl

private theorem map_eq_mul_of_commute_columnBlock (P : CMatrix a →ₗ[ℂ] CMatrix a)
    {X : CMatrix a} (h : ∀ j l, columnBlock P j l * X = X * columnBlock P j l) :
    P X = X * P 1 := by
  have hsingle (i j : a) : P (X * Matrix.single i j 1) = X * P (Matrix.single i j 1) := by
    ext k l
    rw [← columnBlock_mul, h]
    rfl
  calc
    P X = P (X * 1) := by rw [Matrix.mul_one]
    _ = X * P 1 := by
      rw [← Matrix.sum_single_one]
      simp only [Matrix.mul_sum, map_sum, hsingle]

variable {G : Type} [Group G] [Fintype G]

private def leftAverage (U : G →* CMatrix a) (P : CMatrix a →ₗ[ℂ] CMatrix a) :
    CMatrix a →ₗ[ℂ] CMatrix a where
  toFun X := ∑ g : G, U g * P (U g⁻¹ * X)
  map_add' X Y := by simp only [Matrix.mul_add, map_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, map_smul, RingHom.id_apply, Finset.smul_sum]

private theorem leftAverage_equivariant (U : G →* CMatrix a)
    (P : CMatrix a →ₗ[ℂ] CMatrix a) (g : G) (X : CMatrix a) :
    leftAverage U P (U g * X) = U g * leftAverage U P X := by
  symm
  change U g * (∑ h : G, U h * P (U h⁻¹ * X)) =
    ∑ h : G, U h * P (U h⁻¹ * (U g * X))
  rw [Matrix.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
  intro h
  rw [show (Equiv.mulLeft g) h = g * h from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← map_mul, ← map_mul, _root_.mul_inv_rev, inv_mul_cancel_right]

/-- An elementary finite-group bicommutant argument, with no faithfulness
or irreducibility assumption on the representation. -/
theorem mem_span_range_of_commute_commutant (U : G →* CMatrix a) (X : CMatrix a)
    (hX : ∀ B : CMatrix a, (∀ g, U g * B = B * U g) → B * X = X * B) :
    X ∈ Submodule.span ℂ (Set.range U) := by
  let S := Submodule.span ℂ (Set.range U)
  obtain ⟨π, hπ⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let P := S.subtype.comp π
  have hfix (g : G) : P (U g) = U g := by
    let v : S := ⟨U g, Submodule.subset_span (Set.mem_range_self g)⟩
    exact congrArg S.subtype (LinearMap.congr_fun hπ v)
  have hmul (g : G) (Y : CMatrix a) (hY : Y ∈ S) : U g * Y ∈ S := by
    refine Submodule.span_induction (p := fun Z _ ↦ U g * Z ∈ S) ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨h, rfl⟩
      rw [← map_mul]
      exact Submodule.subset_span (Set.mem_range_self _)
    · rw [Matrix.mul_zero]
      exact S.zero_mem
    · intro A B _ _ hA hB
      rw [Matrix.mul_add]
      exact S.add_mem hA hB
    · intro c A _ hA
      rw [Matrix.mul_smul]
      exact S.smul_mem c hA
  have hmem : leftAverage U P X ∈ S := by
    exact S.sum_mem fun g _ ↦ hmul g _ (π (U g⁻¹ * X)).property
  have hleft : leftAverage U P X = X * leftAverage U P 1 :=
    map_eq_mul_of_commute_columnBlock _ fun j l ↦ hX _ fun g ↦
      columnBlock_commute _ (leftAverage_equivariant U P g) j l
  have hone : leftAverage U P 1 = (Fintype.card G : ℂ) • (1 : CMatrix a) := by
    change (∑ g : G, U g * P (U g⁻¹ * 1)) = _
    simp only [Matrix.mul_one, hfix, ← map_mul, mul_inv_cancel, map_one,
      Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [hleft, hone, Matrix.mul_smul, Matrix.mul_one] at hmem
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa only [inv_smul_smul₀ hc] using S.smul_mem (Fintype.card G : ℂ)⁻¹ hmem

/-- The second reverse inclusion of Schur–Weyl duality in all finite dimensions. -/
theorem unitaryCommutant_le_permutationSpan (r n : ℕ) :
    (unitaryCommutant r n).toSubmodule ≤ permutationSpan (Fin r) n := by
  intro X hX
  refine mem_span_range_of_commute_commutant (permMatrixHom (Fin r) n) X ?_
  intro B hB
  have hm := permutationCommutant_le_collectiveUnitarySpan r n
    ((mem_permutationCommutant_iff n).mpr hB)
  refine Submodule.span_induction (p := fun Z _ ↦ Z * X = X * Z) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨U, rfl⟩
    exact (mem_unitaryCommutant_iff r n).mp hX U
  · simp
  · intro A B _ _ hA hB
    rw [Matrix.add_mul, Matrix.mul_add, hA, hB]
  · intro c A _ hA
    rw [Matrix.smul_mul, Matrix.mul_smul, hA]

theorem permutationSpan_eq_unitaryCommutant (r n : ℕ) :
    permutationSpan (Fin r) n = (unitaryCommutant r n).toSubmodule :=
  le_antisymm (permutationSpan_le_unitaryCommutant r n)
    (unitaryCommutant_le_permutationSpan r n)

theorem permutationSubalgebra_eq_unitaryCommutant (r n : ℕ) :
    permutationSubalgebra (Fin r) n = unitaryCommutant r n :=
  le_antisymm (permutationSubalgebra_le_unitaryCommutant r n)
    fun _ h ↦ unitaryCommutant_le_permutationSpan r n h

end

end Decoupling.Representation
