import Decoupling.Representation.TensorPowerAction
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Double-centralizer interface for tensor-power actions

For the permutation action of `Equiv.Perm (Fin n)` and the collective unitary
action `V ↦ V^{⊗ n}` of `Matrix.unitaryGroup (Fin r) ℂ` on `(Fin n → Fin r) → ℂ`:

* `permutationSpan`, `permutationCommutant`, `collectiveUnitarySpan`,
  `collectiveUnitarySubalgebra` and `unitaryCommutant`;
* the basic double-centralizer inclusion
  `collectiveUnitarySpan ≤ permutationCommutant` and the opposite inclusion
  `permutationSpan ≤ unitaryCommutant`;
* the exact equality at one copy (`n = 1`), via `CStarAlgebra.span_unitary`;
* the two-copy unitary commutant equality
  `unitaryCommutant r 2 = permutationSpan r 2` (for nontrivial `Fin r`),
  deduced from QIT's two-copy Haar twirl decomposition;
* the two-copy isotypic decomposition into symmetric and antisymmetric
  Schur--Weyl sectors, the block-diagonal form of the permutation commutant,
  and invariance of the sectors under both actions.
-/

open scoped BigOperators ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

open QIT

namespace Decoupling.Representation

noncomputable section

universe u

/-! ## Commutants and linear spans -/

/-- The complex linear span of the tensor-factor permutation matrices. -/
def permutationSpan (α : Type u) [Fintype α] [DecidableEq α] (n : ℕ) :
    Submodule ℂ (CMatrix (Fin n → α)) :=
  Submodule.span ℂ (Set.range (permMatrix (α := α) n))

/-- The commutant of the tensor-factor permutation action. -/
def permutationCommutant (α : Type u) [Fintype α] [DecidableEq α] (n : ℕ) :
    Subalgebra ℂ (CMatrix (Fin n → α)) :=
  Subalgebra.centralizer ℂ (Set.range (permMatrix (α := α) n))

/-- The complex linear span of the collective unitaries `V^{⊗ n}`. -/
def collectiveUnitarySpan (r n : ℕ) : Submodule ℂ (CMatrix (Fin n → Fin r)) :=
  Submodule.span ℂ (Set.range (diagUnitaryMatrix r n))

/-- The commutant of the collective unitary action `V ↦ V^{⊗ n}`. -/
def unitaryCommutant (r n : ℕ) : Subalgebra ℂ (CMatrix (Fin n → Fin r)) :=
  Subalgebra.centralizer ℂ (Set.range (diagUnitaryMatrix r n))

@[simp]
theorem permMatrix_mem_permutationSpan {α : Type u} [Fintype α] [DecidableEq α]
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permMatrix (α := α) n σ ∈ permutationSpan α n :=
  Submodule.subset_span ⟨σ, rfl⟩

@[simp]
theorem diagUnitaryMatrix_mem_collectiveUnitarySpan (r n : ℕ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    diagUnitaryMatrix r n U ∈ collectiveUnitarySpan r n :=
  Submodule.subset_span ⟨U, rfl⟩

theorem mem_permutationCommutant_iff {α : Type u} [Fintype α] [DecidableEq α]
    (n : ℕ) {B : CMatrix (Fin n → α)} :
    B ∈ permutationCommutant α n ↔
      ∀ σ : Equiv.Perm (Fin n),
        permMatrix (α := α) n σ * B = B * permMatrix (α := α) n σ := by
  rw [permutationCommutant, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h σ
    exact h _ ⟨σ, rfl⟩
  · intro h g hg
    rcases hg with ⟨σ, rfl⟩
    exact h σ

theorem mem_unitaryCommutant_iff (r n : ℕ) {B : CMatrix (Fin n → Fin r)} :
    B ∈ unitaryCommutant r n ↔
      ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
        diagUnitaryMatrix r n U * B = B * diagUnitaryMatrix r n U := by
  rw [unitaryCommutant, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h U
    exact h _ ⟨U, rfl⟩
  · intro h g hg
    rcases hg with ⟨U, rfl⟩
    exact h U

/-- The linear span of the collective unitaries is closed under multiplication. -/
theorem mul_mem_collectiveUnitarySpan (r n : ℕ)
    {x y : CMatrix (Fin n → Fin r)}
    (hx : x ∈ collectiveUnitarySpan r n) (hy : y ∈ collectiveUnitarySpan r n) :
    x * y ∈ collectiveUnitarySpan r n := by
  refine Submodule.span_induction (p := fun z _ => z * y ∈ collectiveUnitarySpan r n)
    ?_ ?_ ?_ ?_ hx
  · intro a ha
    refine Submodule.span_induction (p := fun z _ => a * z ∈ collectiveUnitarySpan r n)
      ?_ ?_ ?_ ?_ hy
    · intro b hb
      rcases ha with ⟨U, rfl⟩
      rcases hb with ⟨V, rfl⟩
      rw [← diagUnitaryMatrix_mul]
      exact Submodule.subset_span ⟨U * V, rfl⟩
    · simp
    · intro b c _ _ hb hc
      rw [mul_add]
      exact Submodule.add_mem _ hb hc
    · intro c b _ hb
      rw [Matrix.mul_smul]
      exact Submodule.smul_mem _ c hb
  · simp
  · intro a b _ _ ha hb
    rw [add_mul]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [Matrix.smul_mul]
    exact Submodule.smul_mem _ c ha

/-- The collective-unitary span, regarded as a subalgebra of `End(H^{⊗ n})`. -/
def collectiveUnitarySubalgebra (r n : ℕ) :
    Subalgebra ℂ (CMatrix (Fin n → Fin r)) :=
  (collectiveUnitarySpan r n).toSubalgebra
    (by
      rw [collectiveUnitarySpan]
      exact Submodule.subset_span ⟨1, diagUnitaryMatrix_one r n⟩)
    (fun _ _ hx hy => mul_mem_collectiveUnitarySpan r n hx hy)

theorem mem_collectiveUnitarySubalgebra_iff (r n : ℕ)
    (x : CMatrix (Fin n → Fin r)) :
    x ∈ collectiveUnitarySubalgebra r n ↔ x ∈ collectiveUnitarySpan r n :=
  Iff.rfl

/-- The linear span of the permutation matrices is closed under multiplication. -/
theorem mul_mem_permutationSpan {α : Type u} [Fintype α] [DecidableEq α] (n : ℕ)
    {x y : CMatrix (Fin n → α)}
    (hx : x ∈ permutationSpan α n) (hy : y ∈ permutationSpan α n) :
    x * y ∈ permutationSpan α n := by
  refine Submodule.span_induction (p := fun z _ => z * y ∈ permutationSpan α n)
    ?_ ?_ ?_ ?_ hx
  · intro a ha
    refine Submodule.span_induction (p := fun z _ => a * z ∈ permutationSpan α n)
      ?_ ?_ ?_ ?_ hy
    · intro b hb
      rcases ha with ⟨σ, rfl⟩
      rcases hb with ⟨τ, rfl⟩
      rw [← permMatrix_mul]
      exact Submodule.subset_span ⟨σ * τ, rfl⟩
    · simp
    · intro b c _ _ hb hc
      rw [mul_add]
      exact Submodule.add_mem _ hb hc
    · intro c b _ hb
      rw [Matrix.mul_smul]
      exact Submodule.smul_mem _ c hb
  · simp
  · intro a b _ _ ha hb
    rw [add_mul]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [Matrix.smul_mul]
    exact Submodule.smul_mem _ c ha

/-- The permutation span, regarded as a subalgebra of `End(H^{⊗ n})`. -/
def permutationSubalgebra (α : Type u) [Fintype α] [DecidableEq α] (n : ℕ) :
    Subalgebra ℂ (CMatrix (Fin n → α)) :=
  (permutationSpan α n).toSubalgebra
    (by
      rw [permutationSpan]
      exact Submodule.subset_span ⟨1, permMatrix_one (α := α) n⟩)
    (fun _ _ hx hy => mul_mem_permutationSpan (α := α) n hx hy)

theorem mem_permutationSubalgebra_iff {α : Type u} [Fintype α] [DecidableEq α]
    (n : ℕ) (x : CMatrix (Fin n → α)) :
    x ∈ permutationSubalgebra α n ↔ x ∈ permutationSpan α n :=
  Iff.rfl

/-! ## The double-centralizer inclusions -/

/-- Every collective unitary `V^{⊗ n}` commutes with every tensor-factor
permutation, so the collective span lies in the permutation commutant. -/
theorem collectiveUnitarySpan_le_permutationCommutant (r n : ℕ) :
    collectiveUnitarySpan r n ≤ (permutationCommutant (Fin r) n).toSubmodule := by
  refine Submodule.span_le.mpr ?_
  intro y hy
  rcases hy with ⟨U, rfl⟩
  change diagUnitaryMatrix r n U ∈ permutationCommutant (Fin r) n
  rw [mem_permutationCommutant_iff]
  intro σ
  exact (diagUnitaryMatrix_commute_permMatrix r n U σ).symm

/-- Conversely, every permutation matrix commutes with every collective
unitary, so the permutation span lies in the unitary commutant. -/
theorem permutationSpan_le_unitaryCommutant (r n : ℕ) :
    permutationSpan (Fin r) n ≤ (unitaryCommutant r n).toSubmodule := by
  refine Submodule.span_le.mpr ?_
  intro y hy
  rcases hy with ⟨σ, rfl⟩
  change permMatrix (α := Fin r) n σ ∈ unitaryCommutant r n
  rw [mem_unitaryCommutant_iff]
  intro U
  exact diagUnitaryMatrix_commute_permMatrix r n U σ

theorem collectiveUnitarySubalgebra_le_permutationCommutant (r n : ℕ) :
    collectiveUnitarySubalgebra r n ≤ permutationCommutant (Fin r) n := by
  intro x hx
  exact collectiveUnitarySpan_le_permutationCommutant r n hx

theorem permutationSubalgebra_le_unitaryCommutant (r n : ℕ) :
    permutationSubalgebra (Fin r) n ≤ unitaryCommutant r n := by
  intro x hx
  exact permutationSpan_le_unitaryCommutant r n hx

/-! ## The one-copy equality -/

/-- At one copy the permutation group is trivial, so its commutant is all
matrices. -/
theorem permutationCommutant_one_eq_top (r : ℕ) :
    permutationCommutant (Fin r) 1 = ⊤ := by
  apply Subalgebra.ext
  intro B
  rw [mem_permutationCommutant_iff]
  simp only [Algebra.mem_top]
  constructor
  · intro _
    trivial
  · intro _ σ
    have hσ : σ = 1 := Subsingleton.elim σ 1
    subst hσ
    rw [permMatrix_one]
    simp

/-- `Fin 1 → Fin r` is equivalent to `Fin r` by evaluation at `0`. -/
def finOneWordEquiv (r : ℕ) : (Fin 1 → Fin r) ≃ Fin r where
  toFun x := x 0
  invFun a _ := a
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv a := rfl

@[simp]
theorem finOneWordEquiv_apply (r : ℕ) (x : Fin 1 → Fin r) :
    finOneWordEquiv r x = x 0 := rfl

@[simp]
theorem finOneWordEquiv_symm_apply (r : ℕ) (a : Fin r) (i : Fin 1) :
    (finOneWordEquiv r).symm a i = a := rfl

theorem mem_unitary_matrix_iff_mem_unitaryGroup {r : ℕ}
    {W : CMatrix (Fin 1 → Fin r)} :
    W ∈ unitary (CMatrix (Fin 1 → Fin r)) ↔
      W ∈ Matrix.unitaryGroup (Fin 1 → Fin r) ℂ :=
  Iff.rfl

/-- Every one-copy unitary matrix is a collective unitary `V^{⊗ 1}`. -/
theorem exists_diagUnitaryMatrix_one_eq_of_mem_unitaryGroup {r : ℕ}
    {W : CMatrix (Fin 1 → Fin r)} (hW : W ∈ Matrix.unitaryGroup (Fin 1 → Fin r) ℂ) :
    ∃ U : Matrix.unitaryGroup (Fin r) ℂ, diagUnitaryMatrix r 1 U = W := by
  let e : (Fin 1 → Fin r) ≃ Fin r := finOneWordEquiv r
  let Umat : CMatrix (Fin r) := WireFam.matReindex e W
  have hW' : star W * W = 1 := (Matrix.mem_unitaryGroup_iff'.mp hW)
  have hUmat_mem : Umat ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hstar : star Umat = WireFam.matReindex e (star W) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
        WireFam.matReindex_conjTranspose]
    calc
      star Umat * Umat
          = WireFam.matReindex e (star W) * WireFam.matReindex e W := by
              rw [hstar]
      _ = WireFam.matReindex e (star W * W) := by
              rw [← WireFam.matReindex_mul]
      _ = WireFam.matReindex e 1 := by rw [hW']
      _ = 1 := WireFam.matReindex_one e
  refine ⟨⟨Umat, hUmat_mem⟩, ?_⟩
  ext x y
  rw [diagUnitaryMatrix_apply]
  rw [Fin.prod_univ_one]
  change (WireFam.matReindex e W) (x 0) (y 0) = W x y
  rw [WireFam.matReindex_apply]
  have hx : e.symm (x 0) = x := by
    ext i
    fin_cases i
    rfl
  have hy : e.symm (y 0) = y := by
    ext i
    fin_cases i
    rfl
  rw [hx, hy]

/-- At one copy the range of `V ↦ V^{⊗ 1}` is the full unitary group. -/
theorem range_diagUnitaryMatrix_one_eq_unitary (r : ℕ) :
    Set.range (diagUnitaryMatrix r 1) =
      (unitary (CMatrix (Fin 1 → Fin r)) : Set (CMatrix (Fin 1 → Fin r))) := by
  ext W
  constructor
  · rintro ⟨U, rfl⟩
    exact mem_unitary_matrix_iff_mem_unitaryGroup.mpr
      (diagUnitaryMatrix_mem_unitaryGroup r 1 U)
  · intro hW
    exact exists_diagUnitaryMatrix_one_eq_of_mem_unitaryGroup
      (mem_unitary_matrix_iff_mem_unitaryGroup.mp hW)

/-- At one copy the collective unitaries span all matrices, by
`CStarAlgebra.span_unitary`. -/
theorem collectiveUnitarySpan_one_eq_top (r : ℕ) :
    collectiveUnitarySpan r 1 = ⊤ := by
  rw [collectiveUnitarySpan, range_diagUnitaryMatrix_one_eq_unitary]
  exact CStarAlgebra.span_unitary (A := CMatrix (Fin 1 → Fin r))

/-- The one-copy double-centralizer equality. -/
theorem collectiveUnitarySubalgebra_one_eq_permutationCommutant (r : ℕ) :
    collectiveUnitarySubalgebra r 1 = permutationCommutant (Fin r) 1 := by
  apply Subalgebra.ext
  intro x
  rw [mem_collectiveUnitarySubalgebra_iff, collectiveUnitarySpan_one_eq_top,
    permutationCommutant_one_eq_top]
  simp

theorem collectiveUnitarySpan_one_eq_permutationCommutant_toSubmodule (r : ℕ) :
    collectiveUnitarySpan r 1 = (permutationCommutant (Fin r) 1).toSubmodule := by
  apply Submodule.ext
  intro x
  rw [collectiveUnitarySpan_one_eq_top, permutationCommutant_one_eq_top]
  simp

/-! ## The two-copy unitary commutant -/

theorem matReindex_smul {ι κ : Type u} (e : ι ≃ κ) (c : ℂ) (M : CMatrix ι) :
    WireFam.matReindex e (c • M) = c • WireFam.matReindex e M := by
  ext x y
  simp [WireFam.matReindex_apply]

/-- The unitary Haar twirl fixes every unitarily invariant operator. -/
theorem unitaryTwirl_eq_self_of_invariant {a : Type u} [Fintype a] [DecidableEq a]
    [Nonempty a] (n : ℕ) (A : CMatrix (TensorPower a n))
    (hinv : ∀ U : Matrix.unitaryGroup a ℂ,
      (unitaryTensorPowerMatrix U n : CMatrix (TensorPower a n)) * A *
        star (unitaryTensorPowerMatrix U n : CMatrix (TensorPower a n)) = A) :
    unitaryTwirl n A = A := by
  unfold unitaryTwirl
  have hfun : (fun U : Matrix.unitaryGroup a ℂ =>
      unitaryTwirlIntegrand (a := a) n A U) = fun _ => A := by
    funext U
    unfold unitaryTwirlIntegrand
    exact hinv U
  rw [hfun, MeasureTheory.integral_const]
  simp

/-- On two copies, every operator commuting with all collective unitaries
lies in the span of the two permutation matrices. -/
theorem unitaryCommutant_tensorPower_two_le_permutationSpan {a : Type u}
    [Fintype a] [DecidableEq a] [Nontrivial a]
    {A : CMatrix (TensorPower a 2)}
    (hA : ∀ U : Matrix.unitaryGroup a ℂ,
      (unitaryTensorPowerMatrix U 2 : CMatrix (TensorPower a 2)) * A =
        A * (unitaryTensorPowerMatrix U 2 : CMatrix (TensorPower a 2))) :
    A ∈ Submodule.span ℂ (Set.range (permutationMatrix (a := a) 2)) := by
  let P : CMatrix (TensorPower a 2) := symmetricProjectionMatrix (a := a) 2
  let Q : CMatrix (TensorPower a 2) := antisymmetricProjectionMatrix_two (a := a)
  let S : CMatrix (TensorPower a 2) := tensorPowerSwapMatrix_two (a := a)
  have hinv : ∀ U : Matrix.unitaryGroup a ℂ,
      (unitaryTensorPowerMatrix U 2 : CMatrix (TensorPower a 2)) * A *
        star (unitaryTensorPowerMatrix U 2 : CMatrix (TensorPower a 2)) = A := by
    intro U
    have hstar : star (unitaryTensorPowerMatrix U 2 : CMatrix (TensorPower a 2)) =
        (unitaryTensorPowerMatrix U⁻¹ 2 : CMatrix (TensorPower a 2)) := by
      rw [Matrix.star_eq_conjTranspose, QIT.unitaryTensorPowerMatrix_conjTranspose]
    calc
      (unitaryTensorPowerMatrix U 2 : CMatrix (TensorPower a 2)) * A *
          star (unitaryTensorPowerMatrix U 2 : CMatrix (TensorPower a 2))
          = A * (unitaryTensorPowerMatrix U 2 : CMatrix (TensorPower a 2)) *
              (unitaryTensorPowerMatrix U⁻¹ 2 : CMatrix (TensorPower a 2)) := by
              rw [hstar, hA U]
      _ = A * ((unitaryTensorPowerMatrix U 2 : CMatrix (TensorPower a 2)) *
              (unitaryTensorPowerMatrix U⁻¹ 2 : CMatrix (TensorPower a 2))) := by
              rw [mul_assoc]
      _ = A * (unitaryTensorPowerMatrix (U * U⁻¹) 2 :
              CMatrix (TensorPower a 2)) := by
              have hmul :
                  (unitaryTensorPowerMatrix (U * U⁻¹) 2 : CMatrix (TensorPower a 2)) =
                    (unitaryTensorPowerMatrix U 2 : CMatrix (TensorPower a 2)) *
                      (unitaryTensorPowerMatrix U⁻¹ 2 : CMatrix (TensorPower a 2)) := by
                simp
              rw [hmul]
      _ = A := by
              rw [mul_inv_cancel, QIT.unitaryTensorPowerMatrix_one]
              simp
  have htwirl : unitaryTwirl 2 A = A :=
    unitaryTwirl_eq_self_of_invariant (a := a) 2 A hinv
  have hdecomp := QIT.unitaryTwirl_two_eq_symmetric_antisymmetric_trace_decomposition
    (a := a) A
  have hAform : A = (((P * A).trace) / P.trace) • P + (((Q * A).trace) / Q.trace) • Q := by
    conv_lhs => rw [← htwirl]
    exact hdecomp
  have hP : P = ((2 : ℂ)⁻¹) • (1 + S) :=
    QIT.symmetricProjectionMatrix_two_eq_half_one_add_swap (a := a)
  have hQ : Q = ((2 : ℂ)⁻¹) • (1 - S) :=
    QIT.antisymmetricProjectionMatrix_two_eq_half_one_sub_swap (a := a)
  have hform :
      (((P * A).trace) / P.trace) • P + (((Q * A).trace) / Q.trace) • Q =
        ((((P * A).trace) / P.trace + ((Q * A).trace) / Q.trace) * (2 : ℂ)⁻¹) •
            (1 : CMatrix (TensorPower a 2)) +
          ((((P * A).trace) / P.trace - ((Q * A).trace) / Q.trace) * (2 : ℂ)⁻¹) • S := by
    rw [hP, hQ]
    module
  rw [hAform, hform]
  apply Submodule.add_mem
  · apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨1, permutationMatrix_one 2⟩
  · apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨twoCopySwapPerm, rfl⟩

/-- On two copies, the unitary commutant is contained in the permutation span
on the word Hilbert space. -/
theorem unitaryCommutant_two_le_permutationSpan (r : ℕ) [Nontrivial (Fin r)] :
    (unitaryCommutant r 2).toSubmodule ≤ permutationSpan (Fin r) 2 := by
  classical
  intro B hB
  have hBcomm : ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      diagUnitaryMatrix r 2 U * B = B * diagUnitaryMatrix r 2 U :=
    (mem_unitaryCommutant_iff r 2).mp (show B ∈ unitaryCommutant r 2 from hB)
  let e : TensorPower (Fin r) 2 ≃ (Fin 2 → Fin r) := tensorPowerEquiv (a := Fin r) 2
  let A : CMatrix (TensorPower (Fin r) 2) := WireFam.matReindex e.symm B
  have hdiag_symm : ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      WireFam.matReindex e.symm (diagUnitaryMatrix r 2 U) =
        (unitaryTensorPowerMatrix (a := Fin r) U 2 :
          CMatrix (TensorPower (Fin r) 2)) := by
    intro U
    rw [← matReindex_unitaryTensorPowerMatrix_eq_diagUnitaryMatrix r 2 U]
    exact WireFam.matReindex_symm_matReindex e _
  have hA : ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      (unitaryTensorPowerMatrix (a := Fin r) U 2 :
          CMatrix (TensorPower (Fin r) 2)) * A =
        A * (unitaryTensorPowerMatrix (a := Fin r) U 2 :
          CMatrix (TensorPower (Fin r) 2)) := by
    intro U
    have h := congrArg (WireFam.matReindex e.symm) (hBcomm U)
    simp only [WireFam.matReindex_mul] at h
    simp only [hdiag_symm U] at h
    simpa [A] using h
  have hAspan : A ∈ Submodule.span ℂ
      (Set.range (permutationMatrix (a := Fin r) 2)) :=
    unitaryCommutant_tensorPower_two_le_permutationSpan (a := Fin r) hA
  have hmap : WireFam.matReindex e A ∈
      Submodule.span ℂ (Set.range (fun σ : Equiv.Perm (Fin 2) =>
        WireFam.matReindex e (permutationMatrix (a := Fin r) 2 σ))) := by
    refine Submodule.span_induction (p := fun x _ =>
      WireFam.matReindex e x ∈
        Submodule.span ℂ (Set.range (fun σ : Equiv.Perm (Fin 2) =>
          WireFam.matReindex e (permutationMatrix (a := Fin r) 2 σ))))
      ?_ ?_ ?_ ?_ hAspan
    · intro y hy
      rcases hy with ⟨σ, rfl⟩
      exact Submodule.subset_span ⟨σ, rfl⟩
    · have hzero : WireFam.matReindex e (0 : CMatrix (TensorPower (Fin r) 2)) = 0 := by
        ext x y
        simp [WireFam.matReindex_apply]
      rw [hzero]
      exact Submodule.zero_mem _
    · intro y z _ _ hy hz
      rw [WireFam.matReindex_add]
      exact Submodule.add_mem _ hy hz
    · intro c y _ hy
      rw [matReindex_smul]
      exact Submodule.smul_mem _ c hy
  have hrange : Set.range (fun σ : Equiv.Perm (Fin 2) =>
      WireFam.matReindex e (permutationMatrix (a := Fin r) 2 σ)) ⊆
      Set.range (permMatrix (α := Fin r) 2) := by
    rintro _ ⟨σ, rfl⟩
    change WireFam.matReindex (tensorPowerEquiv (a := Fin r) 2)
      (permutationMatrix (a := Fin r) 2 σ) ∈ Set.range (permMatrix (α := Fin r) 2)
    rw [matReindex_tensorPowerEquiv_permutationMatrix (α := Fin r) 2 σ]
    exact ⟨σ⁻¹, rfl⟩
  have hB_eq : B = WireFam.matReindex e A := by
    dsimp [A]
    exact (WireFam.matReindex_matReindex_symm e B).symm
  rw [hB_eq]
  exact Submodule.span_mono hrange hmap

theorem unitaryCommutant_two_toSubmodule_eq_permutationSpan (r : ℕ)
    [Nontrivial (Fin r)] :
    (unitaryCommutant r 2).toSubmodule = permutationSpan (Fin r) 2 := by
  apply le_antisymm
  · exact unitaryCommutant_two_le_permutationSpan r
  · exact permutationSpan_le_unitaryCommutant r 2

theorem unitaryCommutant_two_eq_permutationSubalgebra (r : ℕ) [Nontrivial (Fin r)] :
    unitaryCommutant r 2 = permutationSubalgebra (Fin r) 2 := by
  apply Subalgebra.ext
  intro B
  rw [mem_permutationSubalgebra_iff]
  constructor
  · intro hB
    exact unitaryCommutant_two_le_permutationSpan r (show B ∈ (unitaryCommutant r 2).toSubmodule from hB)
  · intro hB
    exact permutationSpan_le_unitaryCommutant r 2 hB

/-! ## Two-copy isotypic decomposition -/

theorem matReindex_neg {ι κ : Type u} (e : ι ≃ κ) (M : CMatrix ι) :
    WireFam.matReindex e (-M) = - WireFam.matReindex e M := by
  ext x y
  simp [WireFam.matReindex_apply]

/-- The tensor-factor swap matrix on two words. -/
def wordSwapMatrix (r : ℕ) : CMatrix (Fin 2 → Fin r) :=
  permMatrix (α := Fin r) 2 twoCopySwapPerm

/-- The symmetric-sector projector `(1 + swap)/2` on two words. -/
def symProjector (r : ℕ) : CMatrix (Fin 2 → Fin r) :=
  ((2 : ℂ)⁻¹) • (1 + wordSwapMatrix r)

/-- The antisymmetric-sector projector `1 - P_sym` on two words. -/
def altProjector (r : ℕ) : CMatrix (Fin 2 → Fin r) :=
  1 - symProjector r

theorem wordSwapMatrix_sq (r : ℕ) :
    wordSwapMatrix r * wordSwapMatrix r = 1 := by
  rw [wordSwapMatrix, ← permMatrix_mul]
  have h : twoCopySwapPerm * twoCopySwapPerm = 1 := by
    ext i
    fin_cases i <;> simp [twoCopySwapPerm]
  rw [h, permMatrix_one]

theorem wordSwapMatrix_conjTranspose (r : ℕ) :
    (wordSwapMatrix r).conjTranspose = wordSwapMatrix r := by
  rw [wordSwapMatrix, permMatrix_conjTranspose]
  congr 1

theorem matReindex_tensorPowerEquiv_tensorPowerSwapMatrix_two (r : ℕ) :
    WireFam.matReindex (tensorPowerEquiv (a := Fin r) 2)
        (tensorPowerSwapMatrix_two (a := Fin r)) = wordSwapMatrix r := by
  change WireFam.matReindex (tensorPowerEquiv (a := Fin r) 2)
      (permutationMatrix (a := Fin r) 2 twoCopySwapPerm) =
    permMatrix (α := Fin r) 2 twoCopySwapPerm
  rw [matReindex_tensorPowerEquiv_permutationMatrix (α := Fin r) 2 twoCopySwapPerm]
  congr 1

theorem matReindex_tensorPowerEquiv_symmetricProjectionMatrix_two (r : ℕ) :
    WireFam.matReindex (tensorPowerEquiv (a := Fin r) 2)
        (symmetricProjectionMatrix (a := Fin r) 2) = symProjector r := by
  rw [QIT.symmetricProjectionMatrix_two_eq_half_one_add_swap, symProjector,
    matReindex_smul, WireFam.matReindex_add, WireFam.matReindex_one,
    matReindex_tensorPowerEquiv_tensorPowerSwapMatrix_two]

theorem matReindex_tensorPowerEquiv_antisymmetricProjectionMatrix_two (r : ℕ) :
    WireFam.matReindex (tensorPowerEquiv (a := Fin r) 2)
        (antisymmetricProjectionMatrix_two (a := Fin r)) = altProjector r := by
  rw [QIT.antisymmetricProjectionMatrix_two, altProjector,
    WireFam.matReindex_sub, WireFam.matReindex_one,
    matReindex_tensorPowerEquiv_symmetricProjectionMatrix_two]

theorem symProjector_idempotent (r : ℕ) :
    symProjector r * symProjector r = symProjector r := by
  rw [← matReindex_tensorPowerEquiv_symmetricProjectionMatrix_two r,
    ← WireFam.matReindex_mul, QIT.symmetricProjectionMatrix_idempotent,
    matReindex_tensorPowerEquiv_symmetricProjectionMatrix_two]

theorem altProjector_idempotent (r : ℕ) :
    altProjector r * altProjector r = altProjector r := by
  rw [altProjector, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, symProjector_idempotent]
  simp

theorem symProjector_conjTranspose (r : ℕ) :
    (symProjector r).conjTranspose = symProjector r := by
  rw [← matReindex_tensorPowerEquiv_symmetricProjectionMatrix_two r,
    ← WireFam.matReindex_conjTranspose, QIT.symmetricProjectionMatrix_conjTranspose,
    matReindex_tensorPowerEquiv_symmetricProjectionMatrix_two]

theorem altProjector_conjTranspose (r : ℕ) :
    (altProjector r).conjTranspose = altProjector r := by
  rw [altProjector, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    symProjector_conjTranspose]

theorem symProjector_add_altProjector (r : ℕ) :
    symProjector r + altProjector r = 1 := by
  rw [altProjector]
  abel

theorem symProjector_mul_altProjector (r : ℕ) :
    symProjector r * altProjector r = 0 := by
  rw [altProjector, Matrix.mul_sub, Matrix.mul_one, symProjector_idempotent, sub_self]

theorem altProjector_mul_symProjector (r : ℕ) :
    altProjector r * symProjector r = 0 := by
  rw [altProjector, Matrix.sub_mul, Matrix.one_mul, symProjector_idempotent, sub_self]

theorem symProjector_eq_half_one_add_swap (r : ℕ) :
    symProjector r = ((2 : ℂ)⁻¹) • (1 + wordSwapMatrix r) := rfl

theorem symProjector_trace (r : ℕ) :
    (symProjector r).trace = ((r : ℂ) * ((r : ℂ) + 1)) / 2 := by
  rw [← matReindex_tensorPowerEquiv_symmetricProjectionMatrix_two r,
    WireFam.matReindex_trace, QIT.symmetricProjectionMatrix_two_trace]
  simp

theorem altProjector_trace (r : ℕ) :
    (altProjector r).trace = ((r : ℂ) * ((r : ℂ) - 1)) / 2 := by
  rw [← matReindex_tensorPowerEquiv_antisymmetricProjectionMatrix_two r,
    WireFam.matReindex_trace, QIT.antisymmetricProjectionMatrix_two_trace]
  simp

theorem altProjector_eq_half_one_sub_swap (r : ℕ) :
    altProjector r = ((2 : ℂ)⁻¹) • (1 - wordSwapMatrix r) := by
  have h := QIT.antisymmetricProjectionMatrix_two_eq_half_one_sub_swap (a := Fin r)
  calc
    altProjector r
        = WireFam.matReindex (tensorPowerEquiv (a := Fin r) 2)
            (antisymmetricProjectionMatrix_two (a := Fin r)) := by
            rw [matReindex_tensorPowerEquiv_antisymmetricProjectionMatrix_two]
    _ = WireFam.matReindex (tensorPowerEquiv (a := Fin r) 2)
          (((2 : ℂ)⁻¹) • (1 - tensorPowerSwapMatrix_two (a := Fin r))) := by
            rw [h]
    _ = ((2 : ℂ)⁻¹) • WireFam.matReindex (tensorPowerEquiv (a := Fin r) 2)
          (1 - tensorPowerSwapMatrix_two (a := Fin r)) := by
            rw [matReindex_smul]
    _ = ((2 : ℂ)⁻¹) • (1 - wordSwapMatrix r) := by
            rw [WireFam.matReindex_sub, WireFam.matReindex_one,
              matReindex_tensorPowerEquiv_tensorPowerSwapMatrix_two]

theorem wordSwapMatrix_mul_symProjector (r : ℕ) :
    wordSwapMatrix r * symProjector r = symProjector r := by
  rw [← matReindex_tensorPowerEquiv_tensorPowerSwapMatrix_two r,
    ← matReindex_tensorPowerEquiv_symmetricProjectionMatrix_two r,
    ← WireFam.matReindex_mul,
    QIT.tensorPowerSwapMatrix_two_mul_symmetricProjectionMatrix_two,
    matReindex_tensorPowerEquiv_symmetricProjectionMatrix_two]

theorem symProjector_mul_wordSwapMatrix (r : ℕ) :
    symProjector r * wordSwapMatrix r = symProjector r := by
  rw [← matReindex_tensorPowerEquiv_tensorPowerSwapMatrix_two r,
    ← matReindex_tensorPowerEquiv_symmetricProjectionMatrix_two r,
    ← WireFam.matReindex_mul,
    QIT.symmetricProjectionMatrix_two_mul_tensorPowerSwapMatrix_two,
    matReindex_tensorPowerEquiv_symmetricProjectionMatrix_two]

theorem wordSwapMatrix_mul_altProjector (r : ℕ) :
    wordSwapMatrix r * altProjector r = - altProjector r := by
  rw [← matReindex_tensorPowerEquiv_tensorPowerSwapMatrix_two r,
    ← matReindex_tensorPowerEquiv_antisymmetricProjectionMatrix_two r,
    ← WireFam.matReindex_mul,
    QIT.tensorPowerSwapMatrix_two_mul_antisymmetricProjectionMatrix_two,
    matReindex_neg, matReindex_tensorPowerEquiv_antisymmetricProjectionMatrix_two]

theorem altProjector_mul_wordSwapMatrix (r : ℕ) :
    altProjector r * wordSwapMatrix r = - altProjector r := by
  rw [← matReindex_tensorPowerEquiv_tensorPowerSwapMatrix_two r,
    ← matReindex_tensorPowerEquiv_antisymmetricProjectionMatrix_two r,
    ← WireFam.matReindex_mul,
    QIT.antisymmetricProjectionMatrix_two_mul_tensorPowerSwapMatrix_two,
    matReindex_neg, matReindex_tensorPowerEquiv_antisymmetricProjectionMatrix_two]

/-- The symmetric Schur--Weyl sector of the two-copy word Hilbert space. -/
def symmetricSector (r : ℕ) : Submodule ℂ (WordSpace r 2) :=
  LinearMap.range (symProjector r).mulVecLin

/-- The antisymmetric Schur--Weyl sector of the two-copy word Hilbert space. -/
def antisymmetricSector (r : ℕ) : Submodule ℂ (WordSpace r 2) :=
  LinearMap.range (altProjector r).mulVecLin

theorem finiteDimensional_symmetricSector (r : ℕ) :
    FiniteDimensional ℂ (symmetricSector r) :=
  Submodule.finiteDimensional_of_le (le_top)

theorem finiteDimensional_antisymmetricSector (r : ℕ) :
    FiniteDimensional ℂ (antisymmetricSector r) :=
  Submodule.finiteDimensional_of_le (le_top)

theorem mem_symmetricSector_iff {r : ℕ} {f : WordSpace r 2} :
    f ∈ symmetricSector r ↔ (symProjector r).mulVec f = f := by
  constructor
  · rintro ⟨g, rfl⟩
    simp only [Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, symProjector_idempotent]
  · intro h
    refine ⟨f, ?_⟩
    simpa [Matrix.mulVecLin_apply] using h

theorem mem_antisymmetricSector_iff {r : ℕ} {f : WordSpace r 2} :
    f ∈ antisymmetricSector r ↔ (altProjector r).mulVec f = f := by
  constructor
  · rintro ⟨g, rfl⟩
    simp only [Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, altProjector_idempotent]
  · intro h
    refine ⟨f, ?_⟩
    simpa [Matrix.mulVecLin_apply] using h

theorem symmetricSector_inf_antisymmetricSector_eq_bot (r : ℕ) :
    symmetricSector r ⊓ antisymmetricSector r = ⊥ := by
  apply Submodule.ext
  intro f
  rw [Submodule.mem_bot]
  constructor
  · intro hf
    rw [Submodule.mem_inf] at hf
    obtain ⟨hs, ha⟩ := hf
    rw [mem_symmetricSector_iff] at hs
    rw [mem_antisymmetricSector_iff] at ha
    calc
      f = (symProjector r).mulVec f := hs.symm
      _ = (symProjector r).mulVec ((altProjector r).mulVec f) := by rw [ha]
      _ = ((symProjector r) * (altProjector r)).mulVec f := by rw [Matrix.mulVec_mulVec]
      _ = (0 : CMatrix (Fin 2 → Fin r)).mulVec f := by rw [symProjector_mul_altProjector]
      _ = 0 := Matrix.zero_mulVec f
  · intro hf
    rw [hf]
    simp

theorem symmetricSector_sup_antisymmetricSector_eq_top (r : ℕ) :
    symmetricSector r ⊔ antisymmetricSector r = ⊤ := by
  apply Submodule.ext
  intro f
  constructor
  · intro _
    trivial
  · intro _
    have hs : (symProjector r).mulVec f ∈ symmetricSector r :=
      ⟨f, by simp⟩
    have ha : (altProjector r).mulVec f ∈ antisymmetricSector r :=
      ⟨f, by simp⟩
    have hsum : (symProjector r).mulVec f + (altProjector r).mulVec f = f := by
      rw [← Matrix.add_mulVec, symProjector_add_altProjector, Matrix.one_mulVec]
    rw [← hsum]
    exact Submodule.add_mem_sup hs ha

/-- The two-copy word Hilbert space decomposes as the direct sum of the
symmetric and antisymmetric Schur--Weyl sectors. -/
theorem isCompl_symmetricSector_antisymmetricSector (r : ℕ) :
    IsCompl (symmetricSector r) (antisymmetricSector r) :=
  IsCompl.of_eq (symmetricSector_inf_antisymmetricSector_eq_bot r)
    (symmetricSector_sup_antisymmetricSector_eq_top r)

theorem wordSwapMatrix_mulVec_of_mem_symmetricSector {r : ℕ} {f : WordSpace r 2}
    (hf : f ∈ symmetricSector r) :
    (wordSwapMatrix r).mulVec f = f := by
  rw [mem_symmetricSector_iff] at hf
  calc
    (wordSwapMatrix r).mulVec f
        = (wordSwapMatrix r).mulVec ((symProjector r).mulVec f) := by rw [hf]
    _ = ((wordSwapMatrix r) * (symProjector r)).mulVec f := by
          rw [Matrix.mulVec_mulVec]
    _ = (symProjector r).mulVec f := by rw [wordSwapMatrix_mul_symProjector]
    _ = f := hf

theorem wordSwapMatrix_mulVec_of_mem_antisymmetricSector {r : ℕ} {f : WordSpace r 2}
    (hf : f ∈ antisymmetricSector r) :
    (wordSwapMatrix r).mulVec f = -f := by
  rw [mem_antisymmetricSector_iff] at hf
  calc
    (wordSwapMatrix r).mulVec f
        = (wordSwapMatrix r).mulVec ((altProjector r).mulVec f) := by rw [hf]
    _ = ((wordSwapMatrix r) * (altProjector r)).mulVec f := by
          rw [Matrix.mulVec_mulVec]
    _ = (- altProjector r).mulVec f := by rw [wordSwapMatrix_mul_altProjector]
    _ = - (altProjector r).mulVec f := by rw [Matrix.neg_mulVec]
    _ = -f := by rw [hf]

/-- The collective unitary action commutes with the two-copy swap. -/
theorem diagUnitaryMatrix_commute_wordSwapMatrix (r : ℕ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    diagUnitaryMatrix r 2 U * wordSwapMatrix r =
      wordSwapMatrix r * diagUnitaryMatrix r 2 U := by
  simpa [wordSwapMatrix] using
    diagUnitaryMatrix_commute_permMatrix r 2 U twoCopySwapPerm

theorem diagUnitaryMatrix_commute_symProjector (r : ℕ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    diagUnitaryMatrix r 2 U * symProjector r =
      symProjector r * diagUnitaryMatrix r 2 U := by
  have hS := diagUnitaryMatrix_commute_wordSwapMatrix r U
  have h1 : (1 + wordSwapMatrix r) * diagUnitaryMatrix r 2 U =
      diagUnitaryMatrix r 2 U * (1 + wordSwapMatrix r) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hS]
  rw [symProjector, Matrix.mul_smul, Matrix.smul_mul,
    show diagUnitaryMatrix r 2 U * (1 + wordSwapMatrix r) =
      (1 + wordSwapMatrix r) * diagUnitaryMatrix r 2 U from h1.symm]

theorem diagUnitaryMatrix_commute_altProjector (r : ℕ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    diagUnitaryMatrix r 2 U * altProjector r =
      altProjector r * diagUnitaryMatrix r 2 U := by
  have hP := diagUnitaryMatrix_commute_symProjector r U
  rw [altProjector, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hP]

theorem diagUnitaryMatrix_mulVec_mem_symmetricSector (r : ℕ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) {f : WordSpace r 2}
    (hf : f ∈ symmetricSector r) :
    (diagUnitaryMatrix r 2 U).mulVec f ∈ symmetricSector r := by
  rw [mem_symmetricSector_iff] at hf ⊢
  calc
    (symProjector r).mulVec ((diagUnitaryMatrix r 2 U).mulVec f)
        = ((symProjector r) * (diagUnitaryMatrix r 2 U)).mulVec f := by
          rw [Matrix.mulVec_mulVec]
    _ = ((diagUnitaryMatrix r 2 U) * (symProjector r)).mulVec f := by
          rw [← diagUnitaryMatrix_commute_symProjector r U]
    _ = (diagUnitaryMatrix r 2 U).mulVec ((symProjector r).mulVec f) := by
          rw [← Matrix.mulVec_mulVec]
    _ = (diagUnitaryMatrix r 2 U).mulVec f := by rw [hf]

theorem diagUnitaryMatrix_mulVec_mem_antisymmetricSector (r : ℕ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) {f : WordSpace r 2}
    (hf : f ∈ antisymmetricSector r) :
    (diagUnitaryMatrix r 2 U).mulVec f ∈ antisymmetricSector r := by
  rw [mem_antisymmetricSector_iff] at hf ⊢
  calc
    (altProjector r).mulVec ((diagUnitaryMatrix r 2 U).mulVec f)
        = ((altProjector r) * (diagUnitaryMatrix r 2 U)).mulVec f := by
          rw [Matrix.mulVec_mulVec]
    _ = ((diagUnitaryMatrix r 2 U) * (altProjector r)).mulVec f := by
          rw [← diagUnitaryMatrix_commute_altProjector r U]
    _ = (diagUnitaryMatrix r 2 U).mulVec ((altProjector r).mulVec f) := by
          rw [← Matrix.mulVec_mulVec]
    _ = (diagUnitaryMatrix r 2 U).mulVec f := by rw [hf]

/-- An operator commuting with the swap commutes with both sector projectors. -/
theorem symProjector_commute_of_wordSwapMatrix_commute {r : ℕ}
    {B : CMatrix (Fin 2 → Fin r)}
    (hB : wordSwapMatrix r * B = B * wordSwapMatrix r) :
    symProjector r * B = B * symProjector r ∧
      altProjector r * B = B * altProjector r := by
  have hsym : symProjector r * B = B * symProjector r := by
    have h1 : (1 + wordSwapMatrix r) * B = B * (1 + wordSwapMatrix r) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hB]
    rw [symProjector, Matrix.smul_mul, Matrix.mul_smul, h1]
  have halt : altProjector r * B = B * altProjector r := by
    rw [altProjector, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsym]
  exact ⟨hsym, halt⟩

/-- An operator commuting with the swap is block diagonal with respect to the
symmetric/antisymmetric decomposition. -/
theorem permutationCommutant_two_block_diagonal {r : ℕ}
    {B : CMatrix (Fin 2 → Fin r)}
    (hB : wordSwapMatrix r * B = B * wordSwapMatrix r) :
    B = symProjector r * B * symProjector r +
        altProjector r * B * altProjector r ∧
      symProjector r * B * altProjector r = 0 ∧
      altProjector r * B * symProjector r = 0 := by
  obtain ⟨hsym, halt⟩ := symProjector_commute_of_wordSwapMatrix_commute hB
  have hPBP : symProjector r * B * symProjector r = B * symProjector r := by
    rw [show symProjector r * B = B * symProjector r from hsym, mul_assoc,
      symProjector_idempotent]
  have hQBQ : altProjector r * B * altProjector r = B * altProjector r := by
    rw [show altProjector r * B = B * altProjector r from halt, mul_assoc,
      altProjector_idempotent]
  have hbdiag :
      B = symProjector r * B * symProjector r +
        altProjector r * B * altProjector r := by
    calc
      B = B * 1 := by rw [Matrix.mul_one]
      _ = B * (symProjector r + altProjector r) := by rw [symProjector_add_altProjector]
      _ = B * symProjector r + B * altProjector r := by rw [Matrix.mul_add]
      _ = symProjector r * B * symProjector r + B * altProjector r := by rw [← hPBP]
      _ = symProjector r * B * symProjector r +
            altProjector r * B * altProjector r := by rw [← hQBQ]
  have hzeroSA : symProjector r * B * altProjector r = 0 := by
    rw [show symProjector r * B = B * symProjector r from hsym, mul_assoc,
      symProjector_mul_altProjector, Matrix.mul_zero]
  have hzeroAS : altProjector r * B * symProjector r = 0 := by
    rw [show altProjector r * B = B * altProjector r from halt, mul_assoc,
      altProjector_mul_symProjector, Matrix.mul_zero]
  exact ⟨hbdiag, hzeroSA, hzeroAS⟩

/-- Any operator in the two-copy permutation commutant commutes with the
sector projectors. -/
theorem permutationCommutant_two_commute_projectors (r : ℕ)
    {B : CMatrix (Fin 2 → Fin r)} (hB : B ∈ permutationCommutant (Fin r) 2) :
    symProjector r * B = B * symProjector r ∧
      altProjector r * B = B * altProjector r := by
  have hcomm := (mem_permutationCommutant_iff 2).mp hB twoCopySwapPerm
  exact symProjector_commute_of_wordSwapMatrix_commute
    (show wordSwapMatrix r * B = B * wordSwapMatrix r from hcomm)

/-- Any operator in the two-copy permutation commutant is block diagonal with
respect to the symmetric/antisymmetric Schur--Weyl sectors. -/
theorem permutationCommutant_two_block_diagonal_of_mem (r : ℕ)
    {B : CMatrix (Fin 2 → Fin r)} (hB : B ∈ permutationCommutant (Fin r) 2) :
    B = symProjector r * B * symProjector r +
        altProjector r * B * altProjector r ∧
      symProjector r * B * altProjector r = 0 ∧
      altProjector r * B * symProjector r = 0 := by
  have hcomm := (mem_permutationCommutant_iff 2).mp hB twoCopySwapPerm
  exact permutationCommutant_two_block_diagonal
    (show wordSwapMatrix r * B = B * wordSwapMatrix r from hcomm)

end

end Decoupling.Representation
