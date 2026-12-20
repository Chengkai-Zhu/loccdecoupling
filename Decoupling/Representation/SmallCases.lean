import Decoupling.Representation.DoubleCentralizer
import Decoupling.Representation.SymmetricSector

/-!
# Explicit small cases (n = 0 and r = 1)

In the two degenerate regimes where the word index type is a subsingleton, all
operators are scalar multiples of the identity and the two centralizers
coincide with the full matrix algebra:

* `n = 0` (empty tensor power) for every local dimension `r`;
* `r = 1` (one-dimensional local space) for every tensor degree `n`.

These complement the one-copy and two-copy results in `DoubleCentralizer`.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

open QIT

namespace Decoupling.Representation

noncomputable section

universe u

/-- On a subsingleton index type every complex matrix is a scalar multiple of
the identity. -/
theorem matrix_eq_smul_one_of_subsingleton {ι : Type u} [Fintype ι] [DecidableEq ι]
    [Subsingleton ι] [Nonempty ι] (B : CMatrix ι) :
    B = B (Classical.arbitrary ι) (Classical.arbitrary ι) • (1 : CMatrix ι) := by
  ext x y
  have hx : x = Classical.arbitrary ι := Subsingleton.elim _ _
  have hy : y = Classical.arbitrary ι := Subsingleton.elim _ _
  subst hx
  subst hy
  simp

/-- Matrices indexed by a subsingleton type commute. -/
theorem matrix_mul_eq_mul_of_subsingleton {ι : Type u} [Fintype ι] [DecidableEq ι]
    [Subsingleton ι] [Nonempty ι] (M N : CMatrix ι) :
    M * N = N * M := by
  rw [matrix_eq_smul_one_of_subsingleton M, matrix_eq_smul_one_of_subsingleton N]
  simp [smul_smul, mul_comm]

private instance subsingleton_fin_zero_arrow (r : ℕ) : Subsingleton (Fin 0 → Fin r) :=
  ⟨fun _ _ => funext fun i => i.elim0⟩

private instance subsingleton_fin_arrow_fin_one (n : ℕ) : Subsingleton (Fin n → Fin 1) :=
  ⟨fun f g => funext fun i => Subsingleton.elim (f i) (g i)⟩

private instance nonempty_fin_zero_arrow (r : ℕ) : Nonempty (Fin 0 → Fin r) :=
  ⟨fun i => i.elim0⟩

private instance nonempty_fin_arrow_fin_one (n : ℕ) : Nonempty (Fin n → Fin 1) :=
  ⟨fun _ => 0⟩

/-! ## Empty tensor power (`n = 0`) -/

theorem diagUnitaryMatrix_zero (r : ℕ) (U : Matrix.unitaryGroup (Fin r) ℂ) :
    diagUnitaryMatrix r 0 U = 1 := by
  rw [← matReindex_unitaryTensorPowerMatrix_eq_diagUnitaryMatrix r 0 U,
    QIT.unitaryTensorPowerMatrix_zero]
  exact WireFam.matReindex_one _

theorem permutationCommutant_zero_eq_top (r : ℕ) :
    permutationCommutant (Fin r) 0 = ⊤ := by
  apply Subalgebra.ext
  intro B
  rw [mem_permutationCommutant_iff]
  simp only [Algebra.mem_top]
  constructor
  · intro _
    trivial
  · intro _ σ
    exact matrix_mul_eq_mul_of_subsingleton _ _

theorem unitaryCommutant_zero_eq_top (r : ℕ) :
    unitaryCommutant r 0 = ⊤ := by
  apply Subalgebra.ext
  intro B
  rw [mem_unitaryCommutant_iff]
  simp only [Algebra.mem_top]
  constructor
  · intro _
    trivial
  · intro _ U
    exact matrix_mul_eq_mul_of_subsingleton _ _

theorem collectiveUnitarySpan_zero_eq_top (r : ℕ) :
    collectiveUnitarySpan r 0 = ⊤ := by
  apply Submodule.ext
  intro B
  simp only [Submodule.mem_top, iff_true]
  rw [matrix_eq_smul_one_of_subsingleton B]
  refine Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span
    ⟨(1 : Matrix.unitaryGroup (Fin r) ℂ), diagUnitaryMatrix_zero r 1⟩

theorem permutationSpan_zero_eq_top (r : ℕ) :
    permutationSpan (Fin r) 0 = ⊤ := by
  apply Submodule.ext
  intro B
  simp only [Submodule.mem_top, iff_true]
  rw [matrix_eq_smul_one_of_subsingleton B]
  refine Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨1, permMatrix_one (α := Fin r) 0⟩

theorem collectiveUnitarySpan_zero_eq_permutationCommutant (r : ℕ) :
    collectiveUnitarySpan r 0 = (permutationCommutant (Fin r) 0).toSubmodule := by
  rw [collectiveUnitarySpan_zero_eq_top, permutationCommutant_zero_eq_top]
  ext x
  simp

theorem unitaryCommutant_zero_eq_permutationSubalgebra (r : ℕ) :
    unitaryCommutant r 0 = permutationSubalgebra (Fin r) 0 := by
  apply Subalgebra.ext
  intro B
  rw [mem_permutationSubalgebra_iff, unitaryCommutant_zero_eq_top,
    permutationSpan_zero_eq_top]
  simp

/-! ## One-dimensional local space (`r = 1`) -/

theorem unitaryCommutant_fin_one_eq_top (n : ℕ) :
    unitaryCommutant 1 n = ⊤ := by
  apply Subalgebra.ext
  intro B
  rw [mem_unitaryCommutant_iff]
  simp only [Algebra.mem_top]
  constructor
  · intro _
    trivial
  · intro _ U
    exact matrix_mul_eq_mul_of_subsingleton _ _

theorem permutationCommutant_fin_one_eq_top (n : ℕ) :
    permutationCommutant (Fin 1) n = ⊤ := by
  apply Subalgebra.ext
  intro B
  rw [mem_permutationCommutant_iff]
  simp only [Algebra.mem_top]
  constructor
  · intro _
    trivial
  · intro _ σ
    exact matrix_mul_eq_mul_of_subsingleton _ _

theorem collectiveUnitarySpan_fin_one_eq_top (n : ℕ) :
    collectiveUnitarySpan 1 n = ⊤ := by
  apply Submodule.ext
  intro B
  simp only [Submodule.mem_top, iff_true]
  rw [matrix_eq_smul_one_of_subsingleton B]
  refine Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span
    ⟨(1 : Matrix.unitaryGroup (Fin 1) ℂ), diagUnitaryMatrix_one 1 n⟩

theorem permutationSpan_fin_one_eq_top (n : ℕ) :
    permutationSpan (Fin 1) n = ⊤ := by
  apply Submodule.ext
  intro B
  simp only [Submodule.mem_top, iff_true]
  rw [matrix_eq_smul_one_of_subsingleton B]
  refine Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨1, permMatrix_one (α := Fin 1) n⟩

theorem collectiveUnitarySpan_fin_one_eq_permutationCommutant (n : ℕ) :
    collectiveUnitarySpan 1 n = (permutationCommutant (Fin 1) n).toSubmodule := by
  rw [collectiveUnitarySpan_fin_one_eq_top, permutationCommutant_fin_one_eq_top]
  ext x
  simp

theorem unitaryCommutant_fin_one_eq_permutationSubalgebra (n : ℕ) :
    unitaryCommutant 1 n = permutationSubalgebra (Fin 1) n := by
  apply Subalgebra.ext
  intro B
  rw [mem_permutationSubalgebra_iff, unitaryCommutant_fin_one_eq_top,
    permutationSpan_fin_one_eq_top]
  simp

end

end Decoupling.Representation
