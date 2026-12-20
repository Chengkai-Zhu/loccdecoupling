/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Converse.FixedTolerances
import QIT.Util.Wires

/-!
# Subnormalized separability (issue #21, task T3)

`SubSeparable X` says that `X : CMatrix (Prod a b)` is a nonnegative real
multiple of the matrix of a separable state.  This module proves the closure
properties of the design's interface: nonnegative scalars, finite sums, the
local Kraus sandwich, relabelling of the two registers, tensor products and
discarding one register from each side of the cut, together with the
invariance of `IsSeparable` under relabelling.

## Proof route

The closure lemmas go through a private finite-cone predicate `SepCone` (finite
sums of Kronecker products of positive semidefinite matrices).  The cone is
closed under every operation above by a direct entrywise computation, and
`subSeparable_of_sepCone` converts a cone element `X` into `Tr(X).re • σ`
with `σ` separable: the positive factors are normalized (zero-trace factors
receive a dummy state and weight `0`), and the weights `tr Aᵢ · tr Bᵢ` sum to
the trace of `X`.  This normalization step is proved here from the public
`QIT.IsSeparable` API; the private cone API of
`Decoupling/LOCC/SeparablePreservation.lean` is neither imported nor used.

## Deviations from the interface of the design

* `subSeparable_partialTraceB` and `subSeparable_partialTraceA` as printed in
  the design are false (`not_forall_subSeparable_partialTraceB`,
  `not_forall_subSeparable_partialTraceA`): a state separable across
  `(A B) : (C D)` can have an entangled marginal on `A : B`.  The true
  statement, used by Piani's conditioning step, is that discarding one
  register from each side of the cut preserves `SubSeparable`
  (`subSeparable_discardFirstPair`, `subSeparable_discardSecondPair`).
* `subSeparable_kron_sandwich` needs `[Nonempty c] [Nonempty d]` and
  `subSeparable_sum` needs `[Nonempty a] [Nonempty b]`; as printed they are
  false for an empty register (the zero matrix is then not a multiple of any
  state matrix), see `not_forall_subSeparable_kron_sandwich` and
  `not_forall_subSeparable_sum`.
* `subSeparable_kron` as printed states separability of `X ⊗ Y` across the
  outer cut `(A B) : (C D)`.  The interleaved cut `(A C) : (B D)`, which is
  what the separable-side estimate needs, is the additional lemma
  `subSeparable_kron_pair`.
-/

open scoped BigOperators ComplexOrder MatrixOrder NNReal

open QIT Matrix

namespace Decoupling.Converse

noncomputable section

/-- A matrix is subnormalized separable when it is a nonnegative real multiple
of the matrix of a separable state. -/
def SubSeparable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) : Prop :=
  ∃ (c : ℝ≥0) (σ : State (Prod a b)), IsSeparable σ ∧ X = (c : ℝ) • σ.matrix

/-- Regroup `((A,B),(C,D))` as `((A,C),(B,D))`.  Reindexing along this
equivalence moves a matrix from the cut `(A B) : (C D)` to the cut
`(A C) : (B D)`; it does not in general preserve `SubSeparable`. -/
def pairProdEquiv (a b c d : Type) :
    Prod (Prod a b) (Prod c d) ≃ Prod (Prod a c) (Prod b d) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### The private finite separable cone -/

/-- The finite separable cone: finite sums of Kronecker products of positive
semidefinite matrices.  Unlike `IsSeparable`, this covers zero and
subnormalized matrices. -/
private def SepCone {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) : Prop :=
  ∃ n : ℕ, ∃ A : Fin n → CMatrix a, ∃ B : Fin n → CMatrix b,
    (∀ i, (A i).PosSemidef) ∧ (∀ i, (B i).PosSemidef) ∧
      X = ∑ i, Matrix.kronecker (A i) (B i)

/-- An arbitrary basis state, used only as a dummy witness of weight zero. -/
private def basisState (a : Type) [Fintype a] [DecidableEq a] [Nonempty a] : State a where
  matrix := Matrix.single (Classical.arbitrary a) (Classical.arbitrary a) 1
  pos := posSemidef_single _
  trace_eq_one := by simp

private lemma sepCone_zero {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    SepCone (0 : CMatrix (Prod a b)) := by
  refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · simp

private lemma sepCone_product {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {A : CMatrix a} {B : CMatrix b} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    SepCone (Matrix.kronecker A B) := by
  refine ⟨1, fun _ => A, fun _ => B, fun _ => hA, fun _ => hB, ?_⟩
  simp

private lemma sepCone_add {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {X Y : CMatrix (Prod a b)} (hX : SepCone X) (hY : SepCone Y) :
    SepCone (X + Y) := by
  rcases hX with ⟨n, A, B, hA, hB, rfl⟩
  rcases hY with ⟨m, C, D, hC, hD, rfl⟩
  refine ⟨n + m, Fin.addCases A C, Fin.addCases B D, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using hA j
    · intro j
      simpa using hC j
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using hB j
    · intro j
      simpa using hD j
  · simp [Fin.sum_univ_add]

private lemma sepCone_sum {a b : Type} {ι : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype ι] (X : ι → CMatrix (Prod a b)) (hX : ∀ i, SepCone (X i)) :
    SepCone (∑ i, X i) := by
  classical
  have h : ∀ s : Finset ι, SepCone (∑ i ∈ s, X i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (sepCone_zero (a := a) (b := b))
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact sepCone_add (hX i) ih
  simpa using h Finset.univ

private lemma kronecker_real_smul_left {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (r : ℝ) (A : CMatrix a) (B : CMatrix b) :
    Matrix.kronecker (r • A) B = r • Matrix.kronecker A B := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Complex.real_smul, mul_assoc]

private lemma sepCone_smul {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (r : ℝ≥0) {X : CMatrix (Prod a b)} (hX : SepCone X) : SepCone ((r : ℝ) • X) := by
  rcases hX with ⟨n, A, B, hA, hB, rfl⟩
  refine ⟨n, fun i => (r : ℝ) • A i, B, fun i => (hA i).smul (NNReal.coe_nonneg r), hB, ?_⟩
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (kronecker_real_smul_left (r : ℝ) (A i) (B i)).symm

private lemma sepCone_of_isSeparable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} (hρ : IsSeparable ρ) : SepCone ρ.matrix := by
  induction hρ with
  | product ρ σ => exact sepCone_product ρ.pos σ.pos
  | averageState E hE ih =>
      change SepCone (∑ i, E.probs i • (E.states i).matrix)
      exact sepCone_sum _ fun i => sepCone_smul (E.probs i) (ih i)

private lemma sepCone_of_subSeparable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {X : CMatrix (Prod a b)} (hX : SubSeparable X) : SepCone X := by
  rcases hX with ⟨c, σ, hσ, rfl⟩
  exact sepCone_smul c (sepCone_of_isSeparable hσ)

/-! ### Normalization: from the cone to a multiple of a separable state -/

/-- Normalize a nonzero-trace positive matrix; a zero-trace positive matrix is
assigned an arbitrary dummy state and will receive zero ensemble weight. -/
private def stateOfPSD {a : Type} [Fintype a] [DecidableEq a] [Nonempty a]
    (A : CMatrix a) (hA : A.PosSemidef) : State a :=
  if h : A.trace.re = 0 then basisState a else State.normalizePSD A hA h

private lemma matrix_eq_zero_of_trace_re_eq_zero {a : Type} [Fintype a] [DecidableEq a]
    {A : CMatrix a} (hA : A.PosSemidef) (htr : A.trace.re = 0) : A = 0 := by
  apply (Matrix.PosSemidef.trace_eq_zero_iff hA).mp
  apply Complex.ext
  · exact htr
  · exact (Matrix.PosSemidef.trace_nonneg hA).2.symm

private lemma weighted_stateOfPSD_prod {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b]
    (A : CMatrix a) (B : CMatrix b) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (⟨A.trace.re * B.trace.re,
        mul_nonneg (Matrix.PosSemidef.trace_nonneg hA).1
          (Matrix.PosSemidef.trace_nonneg hB).1⟩ : ℝ≥0) •
        ((stateOfPSD A hA).prod (stateOfPSD B hB)).matrix =
      Matrix.kronecker A B := by
  by_cases hA0 : A.trace.re = 0
  · have hAzero : A = 0 := matrix_eq_zero_of_trace_re_eq_zero hA hA0
    subst A
    simp [stateOfPSD, Matrix.kronecker]
  by_cases hB0 : B.trace.re = 0
  · have hBzero : B = 0 := matrix_eq_zero_of_trace_re_eq_zero hB hB0
    subst B
    simp [stateOfPSD, Matrix.kronecker]
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [stateOfPSD, hA0, hB0, State.prod, State.normalizePSD,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Complex.real_smul]
  field_simp

/-- Every finite sum of Kronecker products of positive semidefinite matrices is
a nonnegative real multiple of the matrix of a separable state. -/
private lemma subSeparable_of_sum_kronecker {a b : Type} {ι : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype ι] [Nonempty a] [Nonempty b]
    (A : ι → CMatrix a) (B : ι → CMatrix b) (hA : ∀ i, (A i).PosSemidef)
    (hB : ∀ i, (B i).PosSemidef) :
    SubSeparable (∑ i, Matrix.kronecker (A i) (B i)) := by
  set S : CMatrix (Prod a b) := ∑ i, Matrix.kronecker (A i) (B i)
  have hpos : S.PosSemidef := Matrix.posSemidef_sum _ fun i _ => (hA i).kronecker (hB i)
  by_cases ht : S.trace.re = 0
  · have hzero : S = 0 := by
      apply (Matrix.PosSemidef.trace_eq_zero_iff hpos).mp
      apply Complex.ext
      · exact ht
      · exact (Matrix.PosSemidef.trace_nonneg hpos).2.symm
    exact ⟨0, (basisState a).prod (basisState b), IsSeparable.product _ _,
      by rw [hzero]; simp⟩
  · let t : ℝ := S.trace.re
    have htpos : 0 < t := lt_of_le_of_ne (Matrix.PosSemidef.trace_nonneg hpos).1 (Ne.symm ht)
    let p : ι → ℝ≥0 := fun i => ⟨(A i).trace.re * (B i).trace.re,
      mul_nonneg (Matrix.PosSemidef.trace_nonneg (hA i)).1
        (Matrix.PosSemidef.trace_nonneg (hB i)).1⟩
    let q : ι → ℝ≥0 := fun i => ⟨(p i : ℝ) / t, div_nonneg (NNReal.coe_nonneg _) htpos.le⟩
    have hpcoe : ∀ i, (p i : ℝ) = (A i).trace.re * (B i).trace.re := fun _ => rfl
    have hqcoe : ∀ i, (q i : ℝ) = (p i : ℝ) / t := fun _ => rfl
    have htraceC : (∑ i, (A i).trace * (B i).trace) = S.trace := by
      simp only [S, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun i _ => (Matrix.trace_kronecker (A i) (B i)).symm
    have hAim : ∀ i, (A i).trace.im = 0 := fun i =>
      (Matrix.PosSemidef.trace_nonneg (hA i)).2.symm
    have hBim : ∀ i, (B i).trace.im = 0 := fun i =>
      (Matrix.PosSemidef.trace_nonneg (hB i)).2.symm
    have hsum : (∑ i, (p i : ℝ)) = t := by
      calc
        (∑ i, (p i : ℝ)) = ∑ i, ((A i).trace * (B i).trace).re := by
          apply Finset.sum_congr rfl
          intro i _
          simp [hpcoe i, Complex.mul_re, hAim i, hBim i]
        _ = (∑ i, (A i).trace * (B i).trace).re := by
          rw [Complex.re_sum]
        _ = t := by
          rw [htraceC]
    have hq : (∑ i, q i) = 1 := by
      apply NNReal.eq
      rw [NNReal.coe_sum, NNReal.coe_one]
      simp_rw [hqcoe]
      rw [← Finset.sum_div, hsum, div_self htpos.ne']
    let E : Ensemble ι (Prod a b) :=
      { probs := q
        weights_sum := hq
        states := fun i => (stateOfPSD (A i) (hA i)).prod (stateOfPSD (B i) (hB i)) }
    have hE : E.averageState.matrix = t⁻¹ • S := by
      change (∑ i, (q i : ℝ) • ((stateOfPSD (A i) (hA i)).prod
        (stateOfPSD (B i) (hB i))).matrix) = t⁻¹ • S
      simp_rw [hqcoe]
      calc
        (∑ i, ((p i : ℝ) / t) • ((stateOfPSD (A i) (hA i)).prod
            (stateOfPSD (B i) (hB i))).matrix) =
            ∑ i, t⁻¹ • ((p i : ℝ) • ((stateOfPSD (A i) (hA i)).prod
              (stateOfPSD (B i) (hB i))).matrix) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [div_eq_inv_mul, mul_smul]
        _ = t⁻¹ • ∑ i, (p i : ℝ) • ((stateOfPSD (A i) (hA i)).prod
              (stateOfPSD (B i) (hB i))).matrix := by
          rw [Finset.smul_sum]
        _ = t⁻¹ • ∑ i, Matrix.kronecker (A i) (B i) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          exact weighted_stateOfPSD_prod (A i) (B i) (hA i) (hB i)
        _ = t⁻¹ • S := rfl
    have hsep : IsSeparable E.averageState :=
      IsSeparable.averageState E fun i => IsSeparable.product _ _
    have hσ : IsSeparable (State.normalizePSD S hpos ht) := by
      have hEq : State.normalizePSD S hpos ht = E.averageState :=
        State.ext (by simpa [State.normalizePSD_matrix, t] using hE.symm)
      rw [hEq]
      exact hsep
    refine ⟨⟨t, htpos.le⟩, State.normalizePSD S hpos ht, hσ, ?_⟩
    rw [State.normalizePSD_matrix]
    change S = t • (t⁻¹ • S)
    rw [smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]

private lemma subSeparable_of_sepCone {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Nonempty a] [Nonempty b] {X : CMatrix (Prod a b)} (hX : SepCone X) :
    SubSeparable X := by
  rcases hX with ⟨n, A, B, hA, hB, rfl⟩
  exact subSeparable_of_sum_kronecker A B hA hB

/-! ### Closure of the cone under the operations of the interface -/

private lemma sepCone_kron_sandwich {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (A : Matrix c a ℂ) (B : Matrix d b ℂ) {X : CMatrix (Prod a b)} (hX : SepCone X) :
    SepCone (Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ) := by
  rcases hX with ⟨n, P, Q, hP, hQ, rfl⟩
  refine ⟨n, fun i => A * P i * Aᴴ, fun i => B * Q i * Bᴴ,
    fun i => (hP i).mul_mul_conjTranspose_same A,
    fun i => (hQ i).mul_mul_conjTranspose_same B, ?_⟩
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.kronecker]
  rw [← mul_kronecker_mul, conjTranspose_kronecker, ← mul_kronecker_mul]

private lemma matReindex_sum {ι κ τ : Type} [Fintype τ] (e : ι ≃ κ) (M : τ → CMatrix ι) :
    WireFam.matReindex e (∑ i, M i) = ∑ i, WireFam.matReindex e (M i) := by
  ext x y
  simp [Matrix.sum_apply]

private lemma sepCone_reindex {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (e₁ : a ≃ c) (e₂ : b ≃ d) {X : CMatrix (Prod a b)} (hX : SepCone X) :
    SepCone (WireFam.matReindex (e₁.prodCongr e₂) X) := by
  rcases hX with ⟨n, P, Q, hP, hQ, rfl⟩
  refine ⟨n, fun i => WireFam.matReindex e₁ (P i), fun i => WireFam.matReindex e₂ (Q i),
    fun i => WireFam.matReindex_posSemidef e₁ (hP i),
    fun i => WireFam.matReindex_posSemidef e₂ (hQ i), ?_⟩
  rw [matReindex_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact WireFam.matReindex_kronecker_prodCongr e₁ e₂ (P i) (Q i)

private lemma partialTraceA_sum {a b : Type} {ι : Type} [Fintype a] [Fintype ι]
    (M : ι → CMatrix (Prod a b)) :
    QIT.partialTraceA (∑ i, M i) = ∑ i, QIT.partialTraceA (M i) := by
  ext x y
  simp only [QIT.partialTraceA, Matrix.sum_apply]
  exact Finset.sum_comm

private lemma partialTraceB_sum {a b : Type} {ι : Type} [Fintype b] [Fintype ι]
    (M : ι → CMatrix (Prod a b)) :
    QIT.partialTraceB (∑ i, M i) = ∑ i, QIT.partialTraceB (M i) := by
  ext x y
  simp only [QIT.partialTraceB, Matrix.sum_apply]
  exact Finset.sum_comm

/-- Regrouping a Kronecker product as `(A C) : (B D)` and then discarding the
first register of each side traces out the first factor of each Kronecker
factor. -/
private lemma partialTraceA_matReindex_pairProdEquiv_kronecker {a b c d : Type} [Fintype a]
    [Fintype b] (P : CMatrix (Prod a c)) (Q : CMatrix (Prod b d)) :
    QIT.partialTraceA (WireFam.matReindex (pairProdEquiv a c b d) (Matrix.kronecker P Q)) =
      Matrix.kronecker (QIT.partialTraceA P) (QIT.partialTraceA Q) := by
  ext ⟨c₁, d₁⟩ ⟨c₂, d₂⟩
  simp only [QIT.partialTraceA, WireFam.matReindex_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  change (∑ x : a, ∑ y : b, P (x, c₁) (x, c₂) * Q (y, d₁) (y, d₂)) =
    (∑ x : a, P (x, c₁) (x, c₂)) * (∑ y : b, Q (y, d₁) (y, d₂))
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]

/-- Regrouping a Kronecker product as `(A C) : (B D)` and then discarding the
second register of each side traces out the second factor of each Kronecker
factor. -/
private lemma partialTraceB_matReindex_pairProdEquiv_kronecker {a b c d : Type} [Fintype c]
    [Fintype d] (P : CMatrix (Prod a c)) (Q : CMatrix (Prod b d)) :
    QIT.partialTraceB (WireFam.matReindex (pairProdEquiv a c b d) (Matrix.kronecker P Q)) =
      Matrix.kronecker (QIT.partialTraceB P) (QIT.partialTraceB Q) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [QIT.partialTraceB, WireFam.matReindex_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  change (∑ x : c, ∑ y : d, P (a₁, x) (a₂, x) * Q (b₁, y) (b₂, y)) =
    (∑ x : c, P (a₁, x) (a₂, x)) * (∑ y : d, Q (b₁, y) (b₂, y))
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]

private lemma sepCone_discardFirstPair {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {X : CMatrix (Prod (Prod a c) (Prod b d))} (hX : SepCone X) :
    SepCone (QIT.partialTraceA (WireFam.matReindex (pairProdEquiv a c b d) X)) := by
  rcases hX with ⟨n, P, Q, hP, hQ, rfl⟩
  refine ⟨n, fun i => QIT.partialTraceA (P i), fun i => QIT.partialTraceA (Q i),
    fun i => QIT.partialTraceA_posSemidef (hP i), fun i => QIT.partialTraceA_posSemidef (hQ i), ?_⟩
  rw [matReindex_sum, partialTraceA_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact partialTraceA_matReindex_pairProdEquiv_kronecker (P i) (Q i)

private lemma sepCone_discardSecondPair {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {X : CMatrix (Prod (Prod a c) (Prod b d))} (hX : SepCone X) :
    SepCone (QIT.partialTraceB (WireFam.matReindex (pairProdEquiv a c b d) X)) := by
  rcases hX with ⟨n, P, Q, hP, hQ, rfl⟩
  refine ⟨n, fun i => QIT.partialTraceB (P i), fun i => QIT.partialTraceB (Q i),
    fun i => QIT.partialTraceB_posSemidef (hP i), fun i => QIT.partialTraceB_posSemidef (hQ i), ?_⟩
  rw [matReindex_sum, partialTraceB_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact partialTraceB_matReindex_pairProdEquiv_kronecker (P i) (Q i)

private lemma sepCone_kron_pair {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {X : CMatrix (Prod a b)} {Y : CMatrix (Prod c d)} (hX : SepCone X) (hY : SepCone Y) :
    SepCone (WireFam.matReindex (pairProdEquiv a b c d) (Matrix.kronecker X Y)) := by
  rcases hX with ⟨n, P, Q, hP, hQ, rfl⟩
  rcases hY with ⟨m, R, S, hR, hS, rfl⟩
  have hEq : WireFam.matReindex (pairProdEquiv a b c d)
      (Matrix.kronecker (∑ i, Matrix.kronecker (P i) (Q i))
        (∑ j, Matrix.kronecker (R j) (S j))) =
      ∑ p : Fin n × Fin m, Matrix.kronecker (Matrix.kronecker (P p.1) (R p.2))
        (Matrix.kronecker (Q p.1) (S p.2)) := by
    ext ⟨⟨x₁, x₂⟩, ⟨x₃, x₄⟩⟩ ⟨⟨y₁, y₂⟩, ⟨y₃, y₄⟩⟩
    simp only [WireFam.matReindex_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
      Matrix.sum_apply, Fintype.sum_prod_type]
    change ((∑ i, P i x₁ y₁ * Q i x₃ y₃) * (∑ j, R j x₂ y₂ * S j x₄ y₄)) =
      ∑ i, ∑ j, (P i x₁ y₁ * R j x₂ y₂) * (Q i x₃ y₃ * S j x₄ y₄)
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hEq]
  exact sepCone_sum _ fun p =>
    sepCone_product ((hP p.1).kronecker (hR p.2)) ((hQ p.1).kronecker (hS p.2))

/-! ### The exported closure lemmas -/

/-- Every separable state is subnormalized separable. -/
theorem subSeparable_of_isSeparable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {σ : State (Prod a b)} (hσ : IsSeparable σ) :
    SubSeparable σ.matrix :=
  ⟨1, σ, hσ, by simp⟩

/-- The zero matrix is subnormalized separable. -/
theorem subSeparable_zero {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] : SubSeparable (0 : CMatrix (Prod a b)) :=
  ⟨0, (basisState a).prod (basisState b), IsSeparable.product _ _, by simp⟩

/-- Nonnegative real scalars preserve subnormalized separability. -/
theorem subSeparable_smul {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (c : ℝ≥0) {X : CMatrix (Prod a b)} (hX : SubSeparable X) :
    SubSeparable ((c : ℝ) • X) := by
  rcases hX with ⟨c', σ, hσ, rfl⟩
  exact ⟨c * c', σ, hσ, by rw [smul_smul, NNReal.coe_mul]⟩

/-- Sums preserve subnormalized separability. -/
theorem subSeparable_add {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {X Y : CMatrix (Prod a b)} (hX : SubSeparable X) (hY : SubSeparable Y) :
    SubSeparable (X + Y) := by
  have hXC := sepCone_of_subSeparable hX
  have hYC := sepCone_of_subSeparable hY
  rcases hX with ⟨r, σ, _, rfl⟩
  have : Nonempty a := σ.nonempty.map Prod.fst
  have : Nonempty b := σ.nonempty.map Prod.snd
  exact subSeparable_of_sepCone (sepCone_add hXC hYC)

/-- Finite sums preserve subnormalized separability.  The two `Nonempty`
instances are needed for the empty sum. -/
theorem subSeparable_sum {a b : Type} {ι : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype ι] [Nonempty a] [Nonempty b] (X : ι → CMatrix (Prod a b))
    (hX : ∀ i, SubSeparable (X i)) :
    SubSeparable (∑ i, X i) :=
  subSeparable_of_sepCone (sepCone_sum X fun i => sepCone_of_subSeparable (hX i))

/-- A subnormalized separable matrix is positive semidefinite. -/
theorem subSeparable_posSemidef {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {X : CMatrix (Prod a b)} (hX : SubSeparable X) : X.PosSemidef := by
  rcases hX with ⟨c, σ, _, rfl⟩
  exact σ.pos.smul (NNReal.coe_nonneg c)

/-- A subnormalized separable matrix has nonnegative trace. -/
theorem subSeparable_trace_nonneg {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {X : CMatrix (Prod a b)} (hX : SubSeparable X) : 0 ≤ X.trace.re :=
  (Matrix.PosSemidef.trace_nonneg (subSeparable_posSemidef hX)).1

/-- The local Kraus sandwich `X ↦ (A ⊗ B) X (A ⊗ B)ᴴ` preserves subnormalized
separability, for arbitrary rectangular `A` and `B`.  The two `Nonempty`
instances on the output registers are needed when the sandwich is zero. -/
theorem subSeparable_kron_sandwich {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Nonempty c] [Nonempty d] (A : Matrix c a ℂ) (B : Matrix d b ℂ)
    {X : CMatrix (Prod a b)} (hX : SubSeparable X) :
    SubSeparable (Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ) :=
  subSeparable_of_sepCone (sepCone_kron_sandwich A B (sepCone_of_subSeparable hX))

/-- Relabelling the two registers preserves subnormalized separability. -/
theorem subSeparable_reindex {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (e₁ : a ≃ c) (e₂ : b ≃ d) {X : CMatrix (Prod a b)} (hX : SubSeparable X) :
    SubSeparable (WireFam.matReindex (e₁.prodCongr e₂) X) := by
  have hXC := sepCone_of_subSeparable hX
  rcases hX with ⟨r, σ, _, rfl⟩
  have ha : Nonempty a := σ.nonempty.map Prod.fst
  have hb : Nonempty b := σ.nonempty.map Prod.snd
  have : Nonempty c := ha.map e₁
  have : Nonempty d := hb.map e₂
  exact subSeparable_of_sepCone (sepCone_reindex e₁ e₂ hXC)

/-- The Kronecker product of two subnormalized separable matrices is
subnormalized separable across the outer cut `(A B) : (C D)`: the two factors
are then the two sides of that cut. -/
theorem subSeparable_kron {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {X : CMatrix (Prod a b)} {Y : CMatrix (Prod c d)} (hX : SubSeparable X)
    (hY : SubSeparable Y) :
    SubSeparable (Matrix.kronecker X Y) := by
  rcases hX with ⟨c₁, σ₁, hσ₁, rfl⟩
  rcases hY with ⟨c₂, σ₂, hσ₂, rfl⟩
  refine ⟨c₁ * c₂, σ₁.prod σ₂, IsSeparable.product σ₁ σ₂, ?_⟩
  change Matrix.kronecker ((c₁ : ℝ) • σ₁.matrix) ((c₂ : ℝ) • σ₂.matrix) =
    ((c₁ * c₂ : ℝ≥0) : ℝ) • Matrix.kronecker σ₁.matrix σ₂.matrix
  simp only [Matrix.kronecker]
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, NNReal.coe_mul]

/-- The Kronecker product of two subnormalized separable matrices, regrouped
as `((A,C),(B,D))`, is subnormalized separable across the interleaved cut
`(A C) : (B D)`. -/
theorem subSeparable_kron_pair {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {X : CMatrix (Prod a b)} {Y : CMatrix (Prod c d)} (hX : SubSeparable X)
    (hY : SubSeparable Y) :
    SubSeparable (WireFam.matReindex (pairProdEquiv a b c d) (Matrix.kronecker X Y)) := by
  have hXC := sepCone_of_subSeparable hX
  have hYC := sepCone_of_subSeparable hY
  rcases hX with ⟨c₁, σ₁, _, rfl⟩
  rcases hY with ⟨c₂, σ₂, _, rfl⟩
  have : Nonempty a := σ₁.nonempty.map Prod.fst
  have : Nonempty b := σ₁.nonempty.map Prod.snd
  have : Nonempty c := σ₂.nonempty.map Prod.fst
  have : Nonempty d := σ₂.nonempty.map Prod.snd
  exact subSeparable_of_sepCone (sepCone_kron_pair hXC hYC)

/-- Discarding the first register of each side of the cut preserves
subnormalized separability: `X` is on `(A C) : (B D)`, the result is on
`C : D`.  This is the partial-trace step of Piani's conditioning. -/
theorem subSeparable_discardFirstPair {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {X : CMatrix (Prod (Prod a c) (Prod b d))} (hX : SubSeparable X) :
    SubSeparable (QIT.partialTraceA (WireFam.matReindex (pairProdEquiv a c b d) X)) := by
  have hXC := sepCone_of_subSeparable hX
  rcases hX with ⟨r, σ, _, rfl⟩
  have : Nonempty c := (σ.nonempty.map Prod.fst).map Prod.snd
  have : Nonempty d := (σ.nonempty.map Prod.snd).map Prod.snd
  exact subSeparable_of_sepCone (sepCone_discardFirstPair hXC)

/-- Discarding the second register of each side of the cut preserves
subnormalized separability: `X` is on `(A C) : (B D)`, the result is on
`A : B`. -/
theorem subSeparable_discardSecondPair {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {X : CMatrix (Prod (Prod a c) (Prod b d))} (hX : SubSeparable X) :
    SubSeparable (QIT.partialTraceB (WireFam.matReindex (pairProdEquiv a c b d) X)) := by
  have hXC := sepCone_of_subSeparable hX
  rcases hX with ⟨r, σ, _, rfl⟩
  have : Nonempty a := (σ.nonempty.map Prod.fst).map Prod.fst
  have : Nonempty b := (σ.nonempty.map Prod.snd).map Prod.fst
  exact subSeparable_of_sepCone (sepCone_discardSecondPair hXC)

/-! ### The two partial-trace statements of the interface are false -/

/-- The interface statement of `subSeparable_partialTraceB` is false: if it
held, every state would be separable.  Indeed `X = ρ ⊗ σ` is subnormalized
separable across `(A B) : (C D)` for every `ρ` and `σ`, and its `partialTraceB`
is `ρ`. -/
theorem not_forall_subSeparable_partialTraceB {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Nonempty c] [Nonempty d] {ρ : State (Prod a b)} (hρ : ¬ IsSeparable ρ) :
    ¬ (∀ X : CMatrix (Prod (Prod a b) (Prod c d)), SubSeparable X →
        SubSeparable (QIT.partialTraceB X)) := by
  intro h
  let σ : State (Prod c d) := (basisState c).prod (basisState d)
  have hX : SubSeparable (ρ.prod σ).matrix :=
    subSeparable_of_isSeparable (IsSeparable.product ρ σ)
  rcases h (ρ.prod σ).matrix hX with ⟨r, τ, hτ, hEq⟩
  rw [State.partialTraceB_prod] at hEq
  have hr : r = 1 := by
    have htr := congrArg Matrix.trace hEq
    rw [ρ.trace_eq_one, Matrix.trace_smul, τ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simp [Complex.real_smul] at hre
    exact_mod_cast hre.symm
  have hτρ : τ = ρ := by
    apply State.ext
    rw [hEq, hr]
    simp
  rw [hτρ] at hτ
  exact hρ hτ

/-- The interface statement of `subSeparable_partialTraceA` is false: if it
held, every state would be separable.  Indeed `X = ρ ⊗ σ` is subnormalized
separable across `(A B) : (C D)` for every `ρ` and `σ`, and its `partialTraceA`
is `σ`. -/
theorem not_forall_subSeparable_partialTraceA {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Nonempty a] [Nonempty b] {σ : State (Prod c d)} (hσ : ¬ IsSeparable σ) :
    ¬ (∀ X : CMatrix (Prod (Prod a b) (Prod c d)), SubSeparable X →
        SubSeparable (QIT.partialTraceA X)) := by
  intro h
  let ρ : State (Prod a b) := (basisState a).prod (basisState b)
  have hX : SubSeparable (ρ.prod σ).matrix :=
    subSeparable_of_isSeparable (IsSeparable.product ρ σ)
  rcases h (ρ.prod σ).matrix hX with ⟨r, τ, hτ, hEq⟩
  rw [State.partialTraceA_prod] at hEq
  have hr : r = 1 := by
    have htr := congrArg Matrix.trace hEq
    rw [σ.trace_eq_one, Matrix.trace_smul, τ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simp [Complex.real_smul] at hre
    exact_mod_cast hre.symm
  have hτσ : τ = σ := by
    apply State.ext
    rw [hEq, hr]
    simp
  rw [hτσ] at hτ
  exact hσ hτ

/-- The interface statement of `subSeparable_sum` (without the `Nonempty`
instances) is false: for an empty index type the sum is the zero matrix, which
is not a multiple of a state matrix when a register is empty. -/
theorem not_forall_subSeparable_sum :
    ¬ (∀ (a b ι : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype ι]
        (X : ι → CMatrix (Prod a b)), (∀ i, SubSeparable (X i)) → SubSeparable (∑ i, X i)) := by
  intro h
  have h0 := h (a := Empty) (b := Unit) (ι := Empty) (fun i => i.elim) (fun i => i.elim)
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
  rcases h0 with ⟨r, σ, _, _⟩
  rcases σ.nonempty.map Prod.fst with ⟨e⟩
  exact e.elim

/-- The interface statement of `subSeparable_kron_sandwich` (without the
`Nonempty` instances on the output registers) is false: for an empty output
register every matrix is zero, and the zero matrix is not a multiple of a
state matrix. -/
theorem not_forall_subSeparable_kron_sandwich :
    ¬ (∀ (a b c d : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c]
        [DecidableEq c] [Fintype d] [DecidableEq d] (A : Matrix c a ℂ) (B : Matrix d b ℂ)
        (X : CMatrix (Prod a b)), SubSeparable X →
          SubSeparable (Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ)) := by
  intro h
  have hX : SubSeparable ((basisState Unit).prod (basisState Unit)).matrix :=
    subSeparable_of_isSeparable (IsSeparable.product _ _)
  have h0 := h (a := Unit) (b := Unit) (c := Empty) (d := Unit) 0 0 _ hX
  rcases h0 with ⟨r, σ, _, _⟩
  rcases σ.nonempty.map Prod.fst with ⟨e⟩
  exact e.elim

/-! ### Relabelling and separability -/

private lemma reindex_prodCongr_prod {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (ρ : State a) (σ : State b) (e : a ≃ c) (f : b ≃ d) :
    (ρ.prod σ).reindex (e.prodCongr f) = (ρ.reindex e).prod (σ.reindex f) := by
  apply State.ext
  ext x y
  rfl

private lemma reindex_trans {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] (ρ : State a) (e : a ≃ b) (f : b ≃ c) :
    (ρ.reindex e).reindex f = ρ.reindex (e.trans f) := by
  apply State.ext
  ext x y
  rfl

/-- Entanglement is invariant under relabelling the two registers. -/
theorem isSeparable_reindex_prodCongr' {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {ρ : State (Prod a b)} (hρ : IsSeparable ρ) (e₁ : a ≃ c) (e₂ : b ≃ d) :
    IsSeparable (ρ.reindex (e₁.prodCongr e₂)) := by
  induction hρ with
  | product ρA ρB =>
      rw [reindex_prodCongr_prod]
      exact IsSeparable.product _ _
  | averageState E hE ih =>
      let E' : Ensemble _ (Prod c d) :=
        { probs := E.probs
          weights_sum := E.weights_sum
          states := fun i => (E.states i).reindex (e₁.prodCongr e₂) }
      have havg : E'.averageState = E.averageState.reindex (e₁.prodCongr e₂) := by
        apply State.ext
        ext x y
        simp [E', Ensemble.averageState_matrix, State.reindex_matrix,
          Matrix.sum_apply, Matrix.smul_apply]
      rw [← havg]
      exact IsSeparable.averageState E' (fun i => ih i)

/-- Separability is invariant under relabelling the two registers. -/
theorem isSeparable_reindex_iff_prodCongr {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {ρ : State (Prod a b)} (e₁ : a ≃ c) (e₂ : b ≃ d) :
    IsSeparable (ρ.reindex (e₁.prodCongr e₂)) ↔ IsSeparable ρ := by
  constructor
  · intro h
    have h' := isSeparable_reindex_prodCongr' h e₁.symm e₂.symm
    have he : (e₁.prodCongr e₂).trans (e₁.symm.prodCongr e₂.symm) = Equiv.refl (Prod a b) := by
      apply Equiv.ext
      rintro ⟨x, y⟩
      simp
    rw [reindex_trans ρ (e₁.prodCongr e₂) (e₁.symm.prodCongr e₂.symm), he,
      State.reindex_refl] at h'
    exact h'
  · intro h
    exact isSeparable_reindex_prodCongr' h e₁ e₂

end

end Decoupling.Converse

/-!
## Addendum (revision 2 of the design)

Three declarations that the later tasks of issue #21 need and that the
integrated module does not export:

* `exists_state_of_posSemidef_trace_pos` and
  `matrix_eq_zero_of_posSemidef_trace_re_eq_zero`, the normalization bridge
  as public lemmas (the integrated module proves it only inside the private
  `subSeparable_of_sum_kronecker`);
* `isSeparable_prod_pairs'`, the state-level statement that the product of
  separable states on `(A,B)` and `(C,D)` is separable on the interleaved cut
  `(A×C, B×D)`, with Mathlib's `Equiv.prodProdProdComm` as the regrouping.
-/

namespace Decoupling.Converse

noncomputable section

/-- Normalization bridge, positive-trace half: a positive semidefinite matrix
with positive trace is a nonnegative multiple of a state. -/
theorem exists_state_of_posSemidef_trace_pos {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {X : CMatrix (Prod a b)} (hX : X.PosSemidef)
    (ht : 0 < X.trace.re) :
    ∃ (c : ℝ≥0) (σ : State (Prod a b)), X = (c : ℝ) • σ.matrix := by
  refine ⟨⟨X.trace.re, ht.le⟩, State.normalizePSD X hX ht.ne', ?_⟩
  rw [State.normalizePSD_matrix]
  change X = X.trace.re • ((X.trace.re)⁻¹ • X)
  rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

/-- Normalization bridge, zero-trace half: a positive semidefinite matrix with
trace zero is the zero matrix. -/
theorem matrix_eq_zero_of_posSemidef_trace_re_eq_zero {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {X : CMatrix (Prod a b)} (hX : X.PosSemidef)
    (ht : X.trace.re = 0) : X = 0 := by
  apply (Matrix.PosSemidef.trace_eq_zero_iff hX).mp
  apply Complex.ext
  · exact ht
  · exact (Matrix.PosSemidef.trace_nonneg hX).2.symm

/-- Tensor products of pairs of separable states on *different* systems are
separable: the product of a separable state on `(A,B)` and a separable state
on `(C,D)`, regrouped as `((A,C),(B,D))`, is separable across the interleaved
cut `(A C) : (B D)`.  Public copy of the private `isSeparable_prod_pairs` of
`FixedTolerances.lean` (with its private `pairProdEquiv` replaced by
Mathlib's `Equiv.prodProdProdComm`). -/
theorem isSeparable_prod_pairs' {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {ρ : State (Prod a b)} (hρ : IsSeparable ρ) {σ : State (Prod c d)} (hσ : IsSeparable σ) :
    IsSeparable ((ρ.prod σ).reindex (Equiv.prodProdProdComm a b c d)) := by
  induction hρ generalizing σ with
  | product ρA ρB =>
      induction hσ with
      | product σC σD =>
          have hre : ((ρA.prod ρB).prod (σC.prod σD)).reindex
              (Equiv.prodProdProdComm a b c d) = (ρA.prod σC).prod (ρB.prod σD) := by
            apply State.ext
            ext x y
            simp [State.reindex_matrix, State.prod, Matrix.kronecker, Matrix.kroneckerMap_apply,
              Equiv.prodProdProdComm]
            ring
          rw [hre]
          exact IsSeparable.product _ _
      | averageState F hF ih =>
          let F' : Ensemble _ (Prod (Prod a c) (Prod b d)) :=
            { probs := F.probs
              weights_sum := F.weights_sum
              states := fun i => ((ρA.prod ρB).prod (F.states i)).reindex
                (Equiv.prodProdProdComm a b c d) }
          have havg : F'.averageState =
              ((ρA.prod ρB).prod F.averageState).reindex (Equiv.prodProdProdComm a b c d) := by
            apply State.ext
            ext x y
            simp [F', Ensemble.averageState_matrix, State.reindex_matrix, State.prod,
              Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
              Equiv.prodProdProdComm, Finset.mul_sum]
          rw [← havg]
          exact IsSeparable.averageState F' (fun i => ih i)
  | averageState E hE ih =>
      let E' : Ensemble _ (Prod (Prod a c) (Prod b d)) :=
        { probs := E.probs
          weights_sum := E.weights_sum
          states := fun i => ((E.states i).prod σ).reindex (Equiv.prodProdProdComm a b c d) }
      have havg : E'.averageState =
          (E.averageState.prod σ).reindex (Equiv.prodProdProdComm a b c d) := by
        apply State.ext
        ext x y
        simp [E', Ensemble.averageState_matrix, State.reindex_matrix, State.prod,
          Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
          Equiv.prodProdProdComm, Finset.sum_mul]
      rw [← havg]
      exact IsSeparable.averageState E' (fun i => ih i hσ)

end

end Decoupling.Converse
