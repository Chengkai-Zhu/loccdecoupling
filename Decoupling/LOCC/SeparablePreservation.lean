import Decoupling.LOCC.Core
import QIT.Entanglement.Separable

/-!
# Adaptive LOCC preserves separability (issue #21 component)

Every finite adaptive two-party LOCC tree `P : MultiRoundLOCC a b c d` sends a
separable input state to a separable output state:

`QIT.IsSeparable ρ → QIT.IsSeparable (P.realization.applyState ρ)`.

The proof inducts over the actual `MultiRoundLOCC` tree (terminal local
channels, Alice and Bob instrument branches, outcome-dependent continuation
protocols).  The work is done in the subnormalized *separable cone* (finite
sums of `PosSemidef ⊗ PosSemidef`), which is closed under zero, positive
real scalars, finite sums, and tensor products `MatrixMap.kron F G` of
completely positive maps, so every instrument branch is handled uniformly:
zero-probability branches simply contribute `0`, and no branch is normalized
until the final conversion into a native `QIT.IsSeparable` ensemble, where
zero-trace factors receive the dummy weight `0`.

This is the "the output of an LOCC channel applied to a separable input is
separable" step of Lemma `sm:lem:gain`. The separating local measurement, the
sequential test, Piani conditioning, the composite effect and the
additional-copies inequality are not proved here; issue #21 remains open.
-/

open scoped BigOperators ComplexOrder MatrixOrder NNReal

open QIT

namespace Decoupling.LOCC

universe u v w x y z

noncomputable section

/-- A finite sum of tensor products of positive semidefinite matrices.  Unlike
`QIT.IsSeparable`, this predicate also covers zero and subnormalized matrices. -/
private def SeparableCone
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (X : CMatrix (Prod a b)) : Prop :=
  ∃ n : ℕ, ∃ A : Fin n → CMatrix a, ∃ B : Fin n → CMatrix b,
    (∀ i, (A i).PosSemidef) ∧ (∀ i, (B i).PosSemidef) ∧
      X = ∑ i, Matrix.kronecker (A i) (B i)

private lemma separableCone_zero
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] :
    SeparableCone (0 : CMatrix (Prod a b)) := by
  refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · simp

private lemma separableCone_product
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {A : CMatrix a} {B : CMatrix b}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    SeparableCone (Matrix.kronecker A B) := by
  refine ⟨1, fun _ => A, fun _ => B, fun _ => hA, fun _ => hB, ?_⟩
  simp

private lemma separableCone_add
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {X Y : CMatrix (Prod a b)}
    (hX : SeparableCone X) (hY : SeparableCone Y) :
    SeparableCone (X + Y) := by
  rcases hX with ⟨m, A, B, hA, hB, rfl⟩
  rcases hY with ⟨n, C, D, hC, hD, rfl⟩
  refine ⟨m + n, Fin.addCases A C, Fin.addCases B D, ?_, ?_, ?_⟩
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

private lemma separableCone_sum
    {a : Type u} {b : Type v} {ι : Type w}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype ι] (X : ι → CMatrix (Prod a b))
    (hX : ∀ i, SeparableCone (X i)) :
    SeparableCone (∑ i, X i) := by
  classical
  have h : ∀ s : Finset ι, SeparableCone (∑ i ∈ s, X i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (separableCone_zero (a := a) (b := b))
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact separableCone_add (hX i) ih
  simpa using h Finset.univ

private lemma kronecker_real_smul_left
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (r : ℝ) (A : CMatrix a) (B : CMatrix b) :
    Matrix.kronecker (r • A) B = r • Matrix.kronecker A B := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Complex.real_smul, mul_assoc]

private lemma separableCone_smul
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (r : ℝ≥0) {X : CMatrix (Prod a b)}
    (hX : SeparableCone X) : SeparableCone (r • X) := by
  change SeparableCone ((r : ℝ) • X)
  rcases hX with ⟨n, A, B, hA, hB, rfl⟩
  refine ⟨n, fun i => (r : ℝ) • A i, B, ?_, hB, ?_⟩
  · intro i
    exact (hA i).smul (NNReal.coe_nonneg r)
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (kronecker_real_smul_left (r : ℝ) (A i) (B i)).symm

/-- Every native separable state (at any ensemble-index universe `w`) lies in
the subnormalized cone. -/
private lemma separableCone_of_isSeparable
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)}
    (hρ : QIT.IsSeparable.{u, v, w} ρ) : SeparableCone ρ.matrix := by
  induction hρ with
  | product ρ σ => exact separableCone_product ρ.pos σ.pos
  | averageState E hE ih =>
      change SeparableCone (∑ i, E.probs i • (E.states i).matrix)
      exact separableCone_sum _ fun i => separableCone_smul (E.probs i) (ih i)

private lemma separableCone_map_kron
    {a : Type u} {b : Type v} {c : Type w} {d : Type x}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (F : MatrixMap a c) (G : MatrixMap b d)
    (hF : MatrixMap.IsCompletelyPositive F)
    (hG : MatrixMap.IsCompletelyPositive G)
    {X : CMatrix (Prod a b)} (hX : SeparableCone X) :
    SeparableCone (MatrixMap.kron F G X) := by
  rcases hX with ⟨n, A, B, hA, hB, rfl⟩
  refine ⟨n, fun i => F (A i), fun i => G (B i), ?_, ?_, ?_⟩
  · intro i
    exact MatrixMap.isCompletelyPositive_mapsPositive F hF (A i) (hA i)
  · intro i
    exact MatrixMap.isCompletelyPositive_mapsPositive G hG (B i) (hB i)
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact MatrixMap.kron_apply_kronecker F G (A i) (B i)

private def basisState (a : Type u) [Fintype a] [DecidableEq a] [Nonempty a] : State a where
  matrix := Matrix.single (Classical.arbitrary a) (Classical.arbitrary a) 1
  pos := posSemidef_single _
  trace_eq_one := by simp

/-- Normalize a nonzero-trace positive matrix; a zero-trace positive matrix is
assigned an arbitrary dummy state and will receive zero ensemble weight. -/
private def stateOfPSD {a : Type u} [Fintype a] [DecidableEq a] [Nonempty a]
    (A : CMatrix a) (hA : A.PosSemidef) : State a :=
  if h : A.trace.re = 0 then basisState a else State.normalizePSD A hA h

private lemma matrix_eq_zero_of_trace_re_eq_zero
    {a : Type u} [Fintype a] [DecidableEq a] {A : CMatrix a}
    (hA : A.PosSemidef) (htr : A.trace.re = 0) : A = 0 := by
  apply (Matrix.PosSemidef.trace_eq_zero_iff hA).mp
  apply Complex.ext
  · exact htr
  · exact (Matrix.PosSemidef.trace_nonneg hA).2.symm

private lemma weighted_stateOfPSD_prod
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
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

/-- The core induction: the realization of every adaptive tree maps the
subnormalized cone into itself. -/
private lemma separableCone_realization
    {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (P : MultiRoundLOCC a b c d) {X : CMatrix (Prod a b)}
    (hX : SeparableCone X) : SeparableCone (P.realization.map X) := by
  induction P with
  | terminal F G =>
      exact separableCone_map_kron F.map G.map F.completelyPositive G.completelyPositive hX
  | alice M _cost next ih =>
      change SeparableCone ((instrumentChannel (M.prodIdRight (R := _))
        (fun result => (next result).realization)).map X)
      simp only [instrumentChannel, LinearMap.sum_apply, LinearMap.comp_apply]
      apply separableCone_sum
      intro result
      apply ih result
      exact separableCone_map_kron (M.branch result) (Channel.idChannel _).map
        (M.branch_completelyPositive result) (Channel.idChannel _).completelyPositive hX
  | bob M _cost next ih =>
      change SeparableCone ((instrumentChannel (prodIdLeft M (a := _))
        (fun result => (next result).realization)).map X)
      simp only [instrumentChannel, LinearMap.sum_apply, LinearMap.comp_apply]
      apply separableCone_sum
      intro result
      apply ih result
      exact separableCone_map_kron (Channel.idChannel _).map (M.branch result)
        (Channel.idChannel _).completelyPositive (M.branch_completelyPositive result) hX

/-- A normalized element of the cone is a native separable state: the
positive factors are normalized (zero-trace factors get a dummy state and
weight `0`), and the weights `tr Aᵢ · tr Bᵢ` sum to one. -/
private lemma isSeparable_of_separableCone
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b))
    (hρ : SeparableCone ρ.matrix) : QIT.IsSeparable.{u, v, 0} ρ := by
  have : Nonempty a := ρ.nonempty.map Prod.fst
  have : Nonempty b := ρ.nonempty.map Prod.snd
  rcases hρ with ⟨n, A, B, hA, hB, hX⟩
  have htraceC : (∑ i, (A i).trace * (B i).trace) = 1 := by
    calc
      (∑ i, (A i).trace * (B i).trace) =
          ∑ i, (Matrix.kronecker (A i) (B i)).trace := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Matrix.trace_kronecker (A i) (B i)).symm
      _ = (∑ i, Matrix.kronecker (A i) (B i)).trace := by
        rw [Matrix.trace_sum]
      _ = ρ.matrix.trace := congrArg Matrix.trace hX.symm
      _ = 1 := ρ.trace_eq_one
  have hAim : ∀ i, (A i).trace.im = 0 := fun i =>
    (Matrix.PosSemidef.trace_nonneg (hA i)).2.symm
  have hBim : ∀ i, (B i).trace.im = 0 := fun i =>
    (Matrix.PosSemidef.trace_nonneg (hB i)).2.symm
  have htraceR : (∑ i, (A i).trace.re * (B i).trace.re) = 1 := by
    simpa [Complex.mul_re, hAim, hBim] using congrArg Complex.re htraceC
  have hp : ∀ i, (0 : ℝ) ≤ (A i).trace.re * (B i).trace.re := fun i =>
    mul_nonneg (Matrix.PosSemidef.trace_nonneg (hA i)).1
      (Matrix.PosSemidef.trace_nonneg (hB i)).1
  let p : Fin n → ℝ≥0 := fun i => ⟨(A i).trace.re * (B i).trace.re, hp i⟩
  have hpcoe : ∀ i, (p i : ℝ) = (A i).trace.re * (B i).trace.re := fun i => rfl
  let E : Ensemble (Fin n) (Prod a b) :=
    { probs := p
      weights_sum := by
        apply Subtype.ext
        show ((∑ i, p i : ℝ≥0) : ℝ) = ((1 : ℝ≥0) : ℝ)
        rw [NNReal.coe_sum]
        simp only [hpcoe]
        exact htraceR
      states := fun i => (stateOfPSD (A i) (hA i)).prod (stateOfPSD (B i) (hB i)) }
  have hE : E.averageState = ρ := by
    apply State.ext
    change (∑ i, p i • ((stateOfPSD (A i) (hA i)).prod
      (stateOfPSD (B i) (hB i))).matrix) = ρ.matrix
    calc
      (∑ i, p i • ((stateOfPSD (A i) (hA i)).prod
          (stateOfPSD (B i) (hB i))).matrix) =
          ∑ i, Matrix.kronecker (A i) (B i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact weighted_stateOfPSD_prod (A i) (B i) (hA i) (hB i)
      _ = ρ.matrix := hX.symm
  rw [← hE]
  apply QIT.IsSeparable.averageState E
  intro i
  exact QIT.IsSeparable.product (stateOfPSD (A i) (hA i)) (stateOfPSD (B i) (hB i))

/-- On normalized states the subnormalized cone predicate is exactly native
separability (at the pinned ensemble universe `0`). -/
private lemma separableCone_iff_isSeparable
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) :
    SeparableCone ρ.matrix ↔ QIT.IsSeparable.{u, v, 0} ρ :=
  ⟨isSeparable_of_separableCone ρ, separableCone_of_isSeparable⟩

namespace MultiRoundLOCC

/-- An arbitrary finite adaptive two-party LOCC protocol preserves native
separability.  All instrument outcomes are summed, with no postselection.

Universe note: `MultiRoundLOCC` lives in `Type 0`, so the two system universes
are `0`.  The hypothesis accepts `QIT.IsSeparable` at any ensemble-index
universe `w`; the conclusion is delivered at the `QIT.IsSeparable.{0, 0, 0}`
instantiation that `Decoupling/Converse/FixedTolerances.lean` pins as the
repository convention.  A transfer of the conclusion to another
ensemble-index universe is not provided in this module. -/
theorem isSeparable_realization_applyState
    {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (P : MultiRoundLOCC a b c d) (ρ : State (Prod a b))
    (hρ : QIT.IsSeparable.{0, 0, w} ρ) :
    QIT.IsSeparable.{0, 0, 0} (P.realization.applyState ρ) := by
  apply isSeparable_of_separableCone
  exact separableCone_realization P (separableCone_of_isSeparable hρ)

end MultiRoundLOCC

end

end Decoupling.LOCC
