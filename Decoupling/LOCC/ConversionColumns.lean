import Decoupling.LOCC.ConversionRates
import Decoupling.LOCC.ProductOptimality

/-!
# Spectator lifting of adaptive LOCC trees and the column lemma

This module proves the register-bookkeeping infrastructure for Lemma
`sm:lem:columns`: an adaptive multi-round LOCC protocol can be run on one
column of registers while every other register is left untouched.  The
lift is constructed on the protocol tree by tensoring each local instrument
with the identity of its spectator and proved to have the expected
realization channel after the explicit register regrouping
`spectatorEquiv`.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology

open Filter QIT

namespace Decoupling.LOCC

noncomputable section

universe u v w x y z

/-! ## Regrouping a bipartite system with two spectators -/

/-- Group the two spectators with their respective parties:
`((a, b), (sA, sB)) ↦ ((a, sA), (b, sB))`. -/
def spectatorEquiv (a b sA sB : Type) :
    Prod (Prod a b) (Prod sA sB) ≃ Prod (Prod a sA) (Prod b sB) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
  left_inv := by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

/-! ## Basic channel and matrix lemmas -/

private lemma channel_ext_map_conversion
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {R S : Channel a b} (h : R.map = S.map) : R = S := by
  cases R
  cases S
  cases h
  rfl

private lemma channel_reindex_map_conversion
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : A ≃ B) (X : CMatrix A) :
    (Channel.reindex e).map X = X.submatrix e.symm e.symm := by
  ext i j
  have hmap : ((Channel.reindex e).map X) i j =
      ((ReferenceIsometry.ofEquiv e).matrix * X *
        Matrix.conjTranspose (ReferenceIsometry.ofEquiv e).matrix) i j :=
    congrFun (congrFun (MatrixMap.ofReferenceIsometry_apply
      (ReferenceIsometry.ofEquiv e) X) i) j
  refine hmap.trans ?_
  show (∑ y : A, (∑ x : A, (if i = e x then (1 : ℂ) else 0) * X x y) *
      (starRingEnd ℂ) (if j = e y then 1 else 0)) =
    X (e.symm i) (e.symm j)
  rw [Finset.sum_eq_single (e.symm j)]
  · rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro x _ hx
      have hne : i ≠ e x := by
        intro hi
        apply hx
        simp [hi]
      simp [hne]
    · simp
  · intro x _ hx
    have hne : j ≠ e x := by
      intro hj
      apply hx
      simp [hj]
    simp [hne]
  · simp

private lemma channel_reindex_map_single_conversion
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : A ≃ B) (i j : A) :
    (Channel.reindex e).map (Matrix.single i j (1 : Complex)) =
      Matrix.single (e i) (e j) (1 : Complex) := by
  rw [channel_reindex_map_conversion]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.single_apply]
  have hx : i = e.symm x ↔ e i = x := by
    constructor
    · intro h
      rw [h, e.apply_symm_apply]
    · intro h
      apply e.injective
      rw [e.apply_symm_apply, h]
  have hy : j = e.symm y ↔ e j = y := by
    constructor
    · intro h
      rw [h, e.apply_symm_apply]
    · intro h
      apply e.injective
      rw [e.apply_symm_apply, h]
  simp only [hx, hy]

private lemma idChannel_map_apply
    {a : Type} [Fintype a] [DecidableEq a] (X : CMatrix a) :
    (Channel.idChannel a).map X = X := by
  ext i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private lemma idChannel_map_single
    {a : Type} [Fintype a] [DecidableEq a] (i j : a) :
    (Channel.idChannel a).map (Matrix.single i j (1 : Complex)) =
      Matrix.single i j (1 : Complex) :=
  idChannel_map_apply _

private lemma idChannel_prod_map_eq_kron
    {sA sB : Type} [Fintype sA] [DecidableEq sA] [Fintype sB] [DecidableEq sB] :
    (Channel.idChannel (Prod sA sB)).map =
      MatrixMap.kron (Channel.idChannel sA).map (Channel.idChannel sB).map := by
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single (Channel.idChannel (Prod sA sB)).map X]
  rw [MatrixMap.map_eq_sum_single
    (MatrixMap.kron (Channel.idChannel sA).map (Channel.idChannel sB).map) X]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [idChannel_map_single]
  rw [single_prod_eq_kronecker_single i.1 j.1 i.2 j.2]
  rw [MatrixMap.kron_apply_kronecker, idChannel_map_single, idChannel_map_single]

private lemma kron_add_left_conversion
    {A A' C C' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
    (Phi Gamma : MatrixMap A A') (Psi : MatrixMap C C') :
    MatrixMap.kron (Phi + Gamma) Psi =
      MatrixMap.kron Phi Psi + MatrixMap.kron Gamma Psi := by
  apply LinearMap.ext
  intro X
  ext i j
  simp only [MatrixMap.kron]
  show (∑ jc : C, ∑ jc' : C, ∑ ia : A, ∑ ia' : A,
      X (ia, jc) (ia', jc') * (Phi (Matrix.single ia ia' 1) i.1 j.1 +
        Gamma (Matrix.single ia ia' 1) i.1 j.1) *
        Psi (Matrix.single jc jc' 1) i.2 j.2) =
    ((∑ jc : C, ∑ jc' : C, ∑ ia : A, ∑ ia' : A,
        X (ia, jc) (ia', jc') * Phi (Matrix.single ia ia' 1) i.1 j.1 *
          Psi (Matrix.single jc jc' 1) i.2 j.2) +
    (∑ jc : C, ∑ jc' : C, ∑ ia : A, ∑ ia' : A,
        X (ia, jc) (ia', jc') * Gamma (Matrix.single ia ia' 1) i.1 j.1 *
          Psi (Matrix.single jc jc' 1) i.2 j.2))
  simp only [mul_add, add_mul, Finset.sum_add_distrib]

private lemma kron_sum_left_conversion
    {A A' C C' : Type} {I : Type}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] [Fintype I]
    (Phi : I → MatrixMap A A') (Psi : MatrixMap C C') :
    MatrixMap.kron (∑ i, Phi i) Psi = ∑ i, MatrixMap.kron (Phi i) Psi := by
  classical
  have hsum : ∀ s : Finset I,
      MatrixMap.kron (∑ i ∈ s, Phi i) Psi = ∑ i ∈ s, MatrixMap.kron (Phi i) Psi := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        apply LinearMap.ext
        intro X
        ext i j
        simp [MatrixMap.kron]
        rfl
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        rw [kron_add_left_conversion, ih]
  simpa using hsum Finset.univ

/-! ## The four-factor regrouping identity -/

private lemma spectator_regroup_apply_single
    {a a' b b' sA sB : Type}
    [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    [Fintype b] [DecidableEq b] [Fintype b'] [DecidableEq b']
    [Fintype sA] [DecidableEq sA] [Fintype sB] [DecidableEq sB]
    (PhiA : MatrixMap a a') (PhiB : MatrixMap b b')
    (i j : Prod (Prod a sA) (Prod b sB)) :
    (Channel.reindex (spectatorEquiv a' b' sA sB)).map
        (MatrixMap.kron (MatrixMap.kron PhiA PhiB)
          (Channel.idChannel (Prod sA sB)).map
          ((Channel.reindex (spectatorEquiv a b sA sB).symm).map
            (Matrix.single i j (1 : Complex)))) =
      MatrixMap.kron (MatrixMap.kron PhiA (Channel.idChannel sA).map)
        (MatrixMap.kron PhiB (Channel.idChannel sB).map)
        (Matrix.single i j (1 : Complex)) := by
  rw [channel_reindex_map_single_conversion]
  rw [show Matrix.single
      ((spectatorEquiv a b sA sB).symm i)
      ((spectatorEquiv a b sA sB).symm j) (1 : Complex) =
        Matrix.kronecker
          (Matrix.single (i.1.1, i.2.1) (j.1.1, j.2.1) (1 : Complex))
          (Matrix.single (i.1.2, i.2.2) (j.1.2, j.2.2) (1 : Complex)) by
      simpa [spectatorEquiv] using
        (single_prod_eq_kronecker_single
          (i.1.1, i.2.1) (j.1.1, j.2.1) (i.1.2, i.2.2) (j.1.2, j.2.2))]
  rw [idChannel_prod_map_eq_kron]
  rw [MatrixMap.kron_apply_kronecker]
  rw [show Matrix.single (i.1.1, i.2.1) (j.1.1, j.2.1) (1 : Complex) =
        Matrix.kronecker
          (Matrix.single i.1.1 j.1.1 (1 : Complex))
          (Matrix.single i.2.1 j.2.1 (1 : Complex)) by
      exact single_prod_eq_kronecker_single _ _ _ _]
  rw [show Matrix.single (i.1.2, i.2.2) (j.1.2, j.2.2) (1 : Complex) =
        Matrix.kronecker
          (Matrix.single i.1.2 j.1.2 (1 : Complex))
          (Matrix.single i.2.2 j.2.2 (1 : Complex)) by
      exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker]
  rw [MatrixMap.kron_apply_kronecker]
  rw [show Matrix.single i j (1 : Complex) =
        Matrix.kronecker
          (Matrix.single i.1 j.1 (1 : Complex))
          (Matrix.single i.2 j.2 (1 : Complex)) by
      exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker]
  rw [show Matrix.single i.1 j.1 (1 : Complex) =
        Matrix.kronecker
          (Matrix.single i.1.1 j.1.1 (1 : Complex))
          (Matrix.single i.1.2 j.1.2 (1 : Complex)) by
      exact single_prod_eq_kronecker_single _ _ _ _]
  rw [show Matrix.single i.2 j.2 (1 : Complex) =
        Matrix.kronecker
          (Matrix.single i.2.1 j.2.1 (1 : Complex))
          (Matrix.single i.2.2 j.2.2 (1 : Complex)) by
      exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker]
  rw [MatrixMap.kron_apply_kronecker]
  rw [channel_reindex_map_conversion]
  ext k l
  simp [spectatorEquiv, Matrix.kronecker, mul_assoc, mul_left_comm]

private lemma spectator_regroup_kron_id
    {a a' b b' sA sB : Type}
    [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    [Fintype b] [DecidableEq b] [Fintype b'] [DecidableEq b']
    [Fintype sA] [DecidableEq sA] [Fintype sB] [DecidableEq sB]
    (PhiA : MatrixMap a a') (PhiB : MatrixMap b b') :
    (Channel.reindex (spectatorEquiv a' b' sA sB)).map.comp
        ((MatrixMap.kron (MatrixMap.kron PhiA PhiB)
          (Channel.idChannel (Prod sA sB)).map).comp
          (Channel.reindex (spectatorEquiv a b sA sB).symm).map) =
      MatrixMap.kron (MatrixMap.kron PhiA (Channel.idChannel sA).map)
        (MatrixMap.kron PhiB (Channel.idChannel sB).map) := by
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single
    ((Channel.reindex (spectatorEquiv a' b' sA sB)).map.comp
      ((MatrixMap.kron (MatrixMap.kron PhiA PhiB)
        (Channel.idChannel (Prod sA sB)).map).comp
        (Channel.reindex (spectatorEquiv a b sA sB).symm).map)) X]
  rw [MatrixMap.map_eq_sum_single
    (MatrixMap.kron (MatrixMap.kron PhiA (Channel.idChannel sA).map)
      (MatrixMap.kron PhiB (Channel.idChannel sB).map)) X]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simpa [LinearMap.comp_apply] using spectator_regroup_apply_single PhiA PhiB i j

private lemma spectator_regroup_sum_kron_id
    {a a' b b' sA sB : Type} {I : Type}
    [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    [Fintype b] [DecidableEq b] [Fintype b'] [DecidableEq b']
    [Fintype sA] [DecidableEq sA] [Fintype sB] [DecidableEq sB] [Fintype I]
    (PhiA : I → MatrixMap a a') (PhiB : I → MatrixMap b b') :
    (Channel.reindex (spectatorEquiv a' b' sA sB)).map.comp
        ((MatrixMap.kron (∑ i, MatrixMap.kron (PhiA i) (PhiB i))
          (Channel.idChannel (Prod sA sB)).map).comp
          (Channel.reindex (spectatorEquiv a b sA sB).symm).map) =
      ∑ i, MatrixMap.kron (MatrixMap.kron (PhiA i) (Channel.idChannel sA).map)
        (MatrixMap.kron (PhiB i) (Channel.idChannel sB).map) := by
  rw [kron_sum_left_conversion]
  apply LinearMap.ext
  intro X
  simp only [LinearMap.comp_apply]
  let input := (Channel.reindex (spectatorEquiv a b sA sB).symm).map X
  let leftMap : I → MatrixMap
      (Prod (Prod a b) (Prod sA sB))
      (Prod (Prod a' b') (Prod sA sB)) :=
    fun i => MatrixMap.kron (MatrixMap.kron (PhiA i) (PhiB i))
      (Channel.idChannel (Prod sA sB)).map
  let rightMap : I → MatrixMap
      (Prod (Prod a sA) (Prod b sB))
      (Prod (Prod a' sA) (Prod b' sB)) :=
    fun i => MatrixMap.kron (MatrixMap.kron (PhiA i) (Channel.idChannel sA).map)
      (MatrixMap.kron (PhiB i) (Channel.idChannel sB).map)
  change
    (Channel.reindex (spectatorEquiv a' b' sA sB)).map
        ((∑ i, leftMap i) input) = (∑ i, rightMap i) X
  rw [show (∑ i, leftMap i) input = ∑ i, leftMap i input from by simp]
  rw [map_sum]
  rw [show (∑ i, rightMap i) X = ∑ i, rightMap i X from by simp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa [input, leftMap, rightMap, LinearMap.comp_apply] using
    LinearMap.congr_fun (spectator_regroup_kron_id (PhiA i) (PhiB i)) X

/-! ## Spectator lift of an adaptive LOCC tree -/

/-- The channel obtained by tensoring a channel with the identity on two
spectators after explicit regrouping. -/
def spectatorChannel
    {a b c d sA sB : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype sA] [DecidableEq sA] [Fintype sB] [DecidableEq sB]
    (Φ : Channel (Prod a b) (Prod c d)) :
    Channel (Prod (Prod a sA) (Prod b sB)) (Prod (Prod c sA) (Prod d sB)) :=
  (Channel.reindex (spectatorEquiv c d sA sB)).comp
    ((Φ.prod (Channel.idChannel (Prod sA sB))).comp
      (Channel.reindex (spectatorEquiv a b sA sB).symm))

/-- Run an adaptive LOCC tree on a column while both spectators are left
untouched. -/
def MultiRoundLOCC.liftSpectator
    {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (sA sB : Type) [Fintype sA] [DecidableEq sA] [Fintype sB] [DecidableEq sB] :
    MultiRoundLOCC a b c d →
    MultiRoundLOCC (Prod a sA) (Prod b sB) (Prod c sA) (Prod d sB)
  | .terminal A B =>
      .terminal (A.prod (Channel.idChannel sA)) (B.prod (Channel.idChannel sB))
  | @MultiRoundLOCC.alice _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M cost next =>
      .alice (M.prodIdRight (R := sA)) cost
        (fun o => (next o).liftSpectator sA sB)
  | @MultiRoundLOCC.bob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M cost next =>
      .bob (M.prodIdRight (R := sB)) cost
        (fun o => (next o).liftSpectator sA sB)

private lemma channel_prod_comp_conversion
    {a₁ b₁ c₁ a₂ b₂ c₂ : Type}
    [Fintype a₁] [DecidableEq a₁] [Fintype b₁] [DecidableEq b₁] [Fintype c₁] [DecidableEq c₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂] [Fintype c₂] [DecidableEq c₂]
    (Φ₁ : Channel b₁ c₁) (Φ₂ : Channel b₂ c₂)
    (F₁ : Channel a₁ b₁) (F₂ : Channel a₂ b₂) :
    (Φ₁.prod Φ₂).comp (F₁.prod F₂) = (Φ₁.comp F₁).prod (Φ₂.comp F₂) := by
  apply channel_ext_map_conversion
  apply LinearMap.ext
  intro X
  exact MatrixMap.kron_comp_apply_general Φ₁.map Φ₂.map F₁.map F₂.map X

private lemma idChannel_map_comp_self
    {a : Type} [Fintype a] [DecidableEq a] :
    (Channel.idChannel a).map.comp (Channel.idChannel a).map =
      (Channel.idChannel a).map := by
  apply LinearMap.ext
  intro X
  ext i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private lemma reindex_comp_reindex_conversion
    {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (Channel.reindex e₂).comp (Channel.reindex e₁) = Channel.reindex (e₁.trans e₂) := by
  apply channel_ext_map_conversion
  apply LinearMap.ext
  intro X
  ext i j
  simp [channel_reindex_map_conversion, Channel.comp, LinearMap.comp_apply,
    Matrix.submatrix_apply]

private lemma reindex_symm_comp_reindex_conversion
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) :
    (Channel.reindex e.symm).comp (Channel.reindex e) = Channel.idChannel α := by
  rw [reindex_comp_reindex_conversion]
  have h : e.trans e.symm = Equiv.refl α := by
    apply Equiv.ext
    intro x
    simp
  rw [h]
  apply channel_ext_map_conversion
  apply LinearMap.ext
  intro X
  ext i j
  simp [channel_reindex_map_conversion, Channel.idChannel,
    MatrixMap.ofKraus, Matrix.submatrix_apply]

private lemma reindex_comp_symm_reindex_conversion
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) :
    (Channel.reindex e).comp (Channel.reindex e.symm) = Channel.idChannel β := by
  rw [reindex_comp_reindex_conversion]
  have h : e.symm.trans e = Equiv.refl β := by
    apply Equiv.ext
    intro x
    simp
  rw [h]
  apply channel_ext_map_conversion
  apply LinearMap.ext
  intro X
  ext i j
  simp [channel_reindex_map_conversion, Channel.idChannel,
    MatrixMap.ofKraus, Matrix.submatrix_apply]

/-- Map-level spectator lift of an arbitrary matrix map. -/
def specLiftMap
    {a b c d sA sB : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype sA] [DecidableEq sA] [Fintype sB] [DecidableEq sB]
    (ΦM : MatrixMap (Prod a b) (Prod c d)) :
    MatrixMap (Prod (Prod a sA) (Prod b sB)) (Prod (Prod c sA) (Prod d sB)) :=
  (Channel.reindex (spectatorEquiv c d sA sB)).map.comp
    ((MatrixMap.kron ΦM (Channel.idChannel (Prod sA sB)).map).comp
      (Channel.reindex (spectatorEquiv a b sA sB).symm).map)

private lemma specLiftMap_add
    {a b c d sA sB : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype sA] [DecidableEq sA] [Fintype sB] [DecidableEq sB]
    (ΦM ΨM : MatrixMap (Prod a b) (Prod c d)) :
    specLiftMap (sA := sA) (sB := sB) (ΦM + ΨM) =
      specLiftMap (sA := sA) (sB := sB) ΦM +
        specLiftMap (sA := sA) (sB := sB) ΨM := by
  apply LinearMap.ext
  intro X
  simp only [specLiftMap, LinearMap.comp_apply]
  rw [kron_add_left_conversion]
  simp

private lemma specLiftMap_sum
    {a b c d sA sB : Type} {I : Type} [Fintype I]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype sA] [DecidableEq sA] [Fintype sB] [DecidableEq sB]
    (Φ : I → MatrixMap (Prod a b) (Prod c d)) :
    specLiftMap (sA := sA) (sB := sB) (∑ i, Φ i) =
      ∑ i, specLiftMap (sA := sA) (sB := sB) (Φ i) := by
  apply LinearMap.ext
  intro X
  simp only [specLiftMap, LinearMap.comp_apply, LinearMap.sum_apply]
  rw [kron_sum_left_conversion]
  simp only [LinearMap.sum_apply, map_sum]

private lemma reindex_symm_apply_reindex_apply
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : CMatrix α) :
    (Channel.reindex e.symm).map ((Channel.reindex e).map M) = M := by
  rw [channel_reindex_map_conversion, channel_reindex_map_conversion]
  ext i j
  simp [Matrix.submatrix_apply]

private lemma specLiftMap_comp_branch
    {a a' b b' c d sA sB : Type}
    [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    [Fintype b] [DecidableEq b] [Fintype b'] [DecidableEq b']
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype sA] [DecidableEq sA] [Fintype sB] [DecidableEq sB]
    (ΦM : MatrixMap (Prod a' b') (Prod c d))
    (ΨA : MatrixMap a a') (ΨB : MatrixMap b b') :
    (specLiftMap (sA := sA) (sB := sB) ΦM).comp
      (MatrixMap.kron (MatrixMap.kron ΨA (Channel.idChannel sA).map)
        (MatrixMap.kron ΨB (Channel.idChannel sB).map)) =
    specLiftMap (sA := sA) (sB := sB) (ΦM.comp (MatrixMap.kron ΨA ΨB)) := by
  apply LinearMap.ext
  intro X
  simp only [specLiftMap, LinearMap.comp_apply]
  have hreg := LinearMap.congr_fun
    (spectator_regroup_kron_id (sA := sA) (sB := sB) ΨA ΨB) X
  rw [← hreg]
  simp only [LinearMap.comp_apply]
  rw [reindex_symm_apply_reindex_apply
    (spectatorEquiv a' b' sA sB)]
  rw [MatrixMap.kron_comp_apply_general]
  rw [idChannel_map_comp_self]

private lemma spectatorChannel_map
    {a b c d sA sB : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype sA] [DecidableEq sA] [Fintype sB] [DecidableEq sB]
    (Φ : Channel (Prod a b) (Prod c d)) :
    (spectatorChannel (sA := sA) (sB := sB) Φ).map =
      specLiftMap (sA := sA) (sB := sB) Φ.map := rfl

private lemma realization_alice_map
    {a b c d a' outcome : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype a'] [DecidableEq a'] [Fintype outcome]
    (M : FiniteInstrument a a' outcome) (cost : outcome → ℕ)
    (next : outcome → MultiRoundLOCC a' b c d) :
    (MultiRoundLOCC.alice M cost next).realization.map =
      ∑ o, (next o).realization.map.comp
        (MatrixMap.kron (M.branch o) (Channel.idChannel b).map) := by
  simp only [MultiRoundLOCC.realization, instrumentChannel,
    FiniteInstrument.prodIdRight_branch]

private lemma realization_bob_map
    {a b c d b' outcome : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype b'] [DecidableEq b'] [Fintype outcome]
    (M : FiniteInstrument b b' outcome) (cost : outcome → ℕ)
    (next : outcome → MultiRoundLOCC a b' c d) :
    (MultiRoundLOCC.bob M cost next).realization.map =
      ∑ o, (next o).realization.map.comp
        (MatrixMap.kron (Channel.idChannel a).map (M.branch o)) := by
  simp only [MultiRoundLOCC.realization, instrumentChannel,
    prodIdLeft_branch]

private lemma liftSpectator_terminal
    {a b c d sA sB : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype sA] [DecidableEq sA] [Fintype sB] [DecidableEq sB]
    (A : Channel a c) (B : Channel b d) :
    (MultiRoundLOCC.terminal A B).liftSpectator sA sB =
      MultiRoundLOCC.terminal (A.prod (Channel.idChannel sA))
        (B.prod (Channel.idChannel sB)) := rfl

private lemma liftSpectator_alice
    {a b c d a' outcome sA sB : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype a'] [DecidableEq a'] [Fintype outcome]
    [Fintype sA] [DecidableEq sA] [Fintype sB] [DecidableEq sB]
    (M : FiniteInstrument a a' outcome) (cost : outcome → ℕ)
    (next : outcome → MultiRoundLOCC a' b c d) :
    (MultiRoundLOCC.alice M cost next).liftSpectator sA sB =
      MultiRoundLOCC.alice (M.prodIdRight (R := sA)) cost
        (fun o => (next o).liftSpectator sA sB) := rfl

private lemma liftSpectator_bob
    {a b c d b' outcome sA sB : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype b'] [DecidableEq b'] [Fintype outcome]
    [Fintype sA] [DecidableEq sA] [Fintype sB] [DecidableEq sB]
    (M : FiniteInstrument b b' outcome) (cost : outcome → ℕ)
    (next : outcome → MultiRoundLOCC a b' c d) :
    (MultiRoundLOCC.bob M cost next).liftSpectator sA sB =
      MultiRoundLOCC.bob (M.prodIdRight (R := sB)) cost
        (fun o => (next o).liftSpectator sA sB) := rfl

/-- The lifted tree realizes the original channel tensored with the identity
on the two spectators. -/
theorem liftSpectator_realization_map
    {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (sA sB : Type) [Fintype sA] [DecidableEq sA] [Fintype sB] [DecidableEq sB]
    (P : MultiRoundLOCC a b c d) :
    (P.liftSpectator sA sB).realization = spectatorChannel P.realization := by
  induction P with
  | terminal A B =>
      apply channel_ext_map_conversion
      rw [liftSpectator_terminal,
        show (MultiRoundLOCC.terminal (A.prod (Channel.idChannel sA))
            (B.prod (Channel.idChannel sB))).realization.map =
            MatrixMap.kron (MatrixMap.kron A.map (Channel.idChannel sA).map)
              (MatrixMap.kron B.map (Channel.idChannel sB).map) from rfl,
        spectatorChannel_map,
        show (MultiRoundLOCC.terminal A B).realization.map =
            MatrixMap.kron A.map B.map from rfl]
      exact (spectator_regroup_kron_id A.map B.map).symm
  | alice M cost next ih =>
      apply channel_ext_map_conversion
      rw [liftSpectator_alice, realization_alice_map, spectatorChannel_map,
        realization_alice_map, specLiftMap_sum]
      apply Finset.sum_congr rfl
      intro o _
      rw [ih o]
      rw [spectatorChannel_map]
      rw [idChannel_prod_map_eq_kron]
      rw [FiniteInstrument.prodIdRight_branch]
      exact specLiftMap_comp_branch (next o).realization.map (M.branch o) _
  | bob M cost next ih =>
      apply channel_ext_map_conversion
      rw [liftSpectator_bob, realization_bob_map, spectatorChannel_map,
        realization_bob_map, specLiftMap_sum]
      apply Finset.sum_congr rfl
      intro o _
      rw [ih o]
      rw [spectatorChannel_map]
      rw [idChannel_prod_map_eq_kron]
      rw [FiniteInstrument.prodIdRight_branch]
      exact specLiftMap_comp_branch (next o).realization.map _ (M.branch o)

/-! ## Trivial catalyst and the inequality `R ≤ R_c` -/

/-- The unique state on the one-dimensional bipartite system `Fin 1 × Fin 1`. -/
def trivialFin1PairState : State (Prod (Fin 1) (Fin 1)) where
  matrix := fun _ _ => (1 : ℂ)
  pos := by
    have h : (fun _ _ : Prod (Fin 1) (Fin 1) => (1 : ℂ)) =
        (1 : CMatrix (Prod (Fin 1) (Fin 1))) := by
      ext i j
      rw [Matrix.one_apply]
      simp [Subsingleton.elim i j]
    rw [h]
    exact Matrix.PosSemidef.one
  trace_eq_one := by
    simp [Matrix.trace, Matrix.diag]

private lemma spectatorEquiv_eq_catalystInputEquiv (a b sA sB : Type) :
    spectatorEquiv a b sA sB = catalystInputEquiv a b sA sB := by
  apply Equiv.ext
  intro x
  rfl

private lemma state_reindex_reindex_symm_conversion
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : State α) (e : α ≃ β) :
    (ρ.reindex e).reindex e.symm = ρ := by
  apply State.ext
  ext x y
  simp [State.reindex]

private lemma state_marginalA_prod_conversion
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : State α) (σ : State β) :
    (ρ.prod σ).marginalA = ρ := by
  apply State.ext
  ext i j
  change (partialTraceB (a := α) (b := β) (ρ.prod σ).matrix) i j = ρ.matrix i j
  have h := State.partialTraceB_prod ρ σ
  exact congrFun (congrFun h i) j

private lemma state_marginalB_prod_conversion
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : State α) (σ : State β) :
    (ρ.prod σ).marginalB = σ := by
  apply State.ext
  ext i j
  change (partialTraceA (a := α) (b := β) (ρ.prod σ).matrix) i j = σ.matrix i j
  have h := State.partialTraceA_prod ρ σ
  exact congrFun (congrFun h i) j

/-- Lifting an ordinary conversion protocol with the unique catalyst state on
`Fin 1 × Fin 1` preserves the joint output state. -/
private lemma liftSpectator_catalyticOutputs_eq
    {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (α : State (Prod a b)) {m q : ℕ}
    (P : MultiRoundLOCC
      (Prod (TensorPower a m) (BellHalf 0))
      (Prod (TensorPower b m) (BellHalf 0))
      (TensorPower c q) (TensorPower d q)) :
    catalyticOutputs
        (((P.liftSpectator (Fin 1) (Fin 1)).realization.applyState
          (catalyticInput α trivialFin1PairState (m := m)))) =
      (protocolEffectiveChannel 0 P).applyState (α.tensorPowerBipartite m) := by
  unfold catalyticOutputs
  rw [liftSpectator_realization_map, spectatorChannel]
  simp only [spectatorEquiv_eq_catalystInputEquiv]
  rw [Channel.applyState_comp, Channel.applyState_comp]
  rw [Channel.reindex_applyState, Channel.reindex_applyState]
  unfold catalyticInput
  rw [state_reindex_reindex_symm_conversion
    (((appendBellResource (a := TensorPower a m) (b := TensorPower b m) 0).applyState
      (α.tensorPowerBipartite m)).prod trivialFin1PairState)]
  rw [Channel.applyState_prod, State.idChannel_applyState]
  rw [state_reindex_reindex_symm_conversion]
  rw [state_marginalA_prod_conversion]
  unfold protocolEffectiveChannel
  rw [Channel.applyState_comp]

/-- Lifting an ordinary conversion protocol with the unique catalyst state
returns the catalyst exactly. -/
private lemma liftSpectator_catalyticCatalyst_eq
    {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (α : State (Prod a b)) {m q : ℕ}
    (P : MultiRoundLOCC
      (Prod (TensorPower a m) (BellHalf 0))
      (Prod (TensorPower b m) (BellHalf 0))
      (TensorPower c q) (TensorPower d q)) :
    catalyticCatalyst
        (((P.liftSpectator (Fin 1) (Fin 1)).realization.applyState
          (catalyticInput α trivialFin1PairState (m := m)))) =
      trivialFin1PairState := by
  unfold catalyticCatalyst
  rw [liftSpectator_realization_map, spectatorChannel]
  simp only [spectatorEquiv_eq_catalystInputEquiv]
  rw [Channel.applyState_comp, Channel.applyState_comp]
  rw [Channel.reindex_applyState, Channel.reindex_applyState]
  unfold catalyticInput
  rw [state_reindex_reindex_symm_conversion
    (((appendBellResource (a := TensorPower a m) (b := TensorPower b m) 0).applyState
      (α.tensorPowerBipartite m)).prod trivialFin1PairState)]
  rw [Channel.applyState_prod, State.idChannel_applyState]
  rw [state_reindex_reindex_symm_conversion]
  rw [state_marginalB_prod_conversion]

/-- `R ≤ R_c`: every ordinary conversion rate is achievable with a trivial
catalyst that is returned exactly. -/
theorem conversionRate_le_conversionRateCatalytic
    {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (α : State (Prod a b)) (σ : State (Prod c d)) :
    conversionRate α σ ≤ conversionRateCatalytic α σ := by
  unfold conversionRate conversionRateCatalytic
  apply sSup_le
  rintro r ⟨m, q, P, hm, herr, hrate⟩
  apply le_sSup
  refine ⟨m, q, fun _ => 1, fun _ => 1, fun _ => trivialFin1PairState,
    fun n => (P n).liftSpectator (Fin 1) (Fin 1), hm, ?_, ?_, hrate⟩
  · have hfun : (fun n => jointError σ (catalyticOutputs
        (((P n).liftSpectator (Fin 1) (Fin 1)).realization.applyState
          (catalyticInput α trivialFin1PairState (m := m n))))) =
        (fun n => conversionJointError α σ (P n) (m := m n) (q := q n)) := by
      funext n
      rw [liftSpectator_catalyticOutputs_eq α (P n)]
      rfl
    rw [hfun]
    exact herr
  · intro n
    exact liftSpectator_catalyticCatalyst_eq α (P n)

/-- The equality of all four conversion rates follows from just the two
remaining one-sided inequalities `R_m ≤ R` and `R_mc ≤ R_m`, together with the
proved inequalities `R ≤ R_m` and `R ≤ R_c ≤ R_mc`. -/
theorem conversionRates_eq_of_main_inequalities
    {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (α : State (Prod a b)) (σ : State (Prod c d))
    (hRm : conversionRateMarginal α σ ≤ conversionRate α σ)
    (hRmc : conversionRateCatalyticMarginal α σ ≤ conversionRateMarginal α σ) :
    ConversionTheoremConclusion α σ := by
  have hR_le_Rm : conversionRate α σ ≤ conversionRateMarginal α σ :=
    conversionRate_le_conversionRateMarginal α σ
  have hR_le_Rc : conversionRate α σ ≤ conversionRateCatalytic α σ :=
    conversionRate_le_conversionRateCatalytic α σ
  have hRc_le_Rmc : conversionRateCatalytic α σ ≤
      conversionRateCatalyticMarginal α σ :=
    conversionRateCatalytic_le_conversionRateCatalyticMarginal α σ
  have hR_eq_Rm : conversionRate α σ = conversionRateMarginal α σ :=
    le_antisymm hR_le_Rm hRm
  have hR_eq_Rc : conversionRate α σ = conversionRateCatalytic α σ :=
    le_antisymm hR_le_Rc (le_trans hRc_le_Rmc (le_trans hRmc hRm))
  have hR_eq_Rmc : conversionRate α σ =
      conversionRateCatalyticMarginal α σ :=
    le_antisymm (le_trans hR_le_Rc hRc_le_Rmc) (le_trans hRmc hRm)
  exact ⟨hR_eq_Rm, hR_eq_Rc, hR_eq_Rmc⟩

/-! ## Extension error bound and the hybrid telescoping lemma -/

/-- The worst-case extension error of a decoupling protocol `P` from
Eq. `eq:free`: on any extension `τ` of `μ` across the reference `r`, the
effective channel of `P` stays within the canonical-purification error of `P`. -/
theorem extensionError_protocolEffectiveChannel_le
    {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype r] [DecidableEq r] (μ : State (Prod a b)) (B : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf B)) (Prod b (BellHalf B)) a b)
    (τ : State (Prod r (Prod a b))) (hτ : τ.marginalB = μ) :
    extensionError (protocolEffectiveChannel B P) μ τ ≤ protocolError B P μ := by
  change extensionError (protocolEffectiveChannel B P) μ τ ≤
    canonicalPurificationError (protocolEffectiveChannel B P) μ
  have hch : protocolEffectiveChannel B P = effectiveChannel B P := rfl
  rw [hch]
  exact extensionError_le_canonicalPurificationError (effectiveChannel B P) μ τ hτ

/-- Consequence of Eq. `eq:free` on an arbitrary reference extension of
`μ^{⊗n}`. -/
theorem eqFree_extensionError_le
    {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype r] [DecidableEq r] (μ : State (Prod a b))
    (hfree : eqFree μ) {n h : ℕ} (hh : 1 ≤ h) (hn : h ≤ n)
    (τ : State (Prod r (Prod (TensorPower a n) (TensorPower b n))))
    (hτ : τ.marginalB = μ.tensorPowerBipartite n) :
    ∃ (K : ℕ) (C c : ℝ)
      (P : MultiRoundLOCC
        (Prod (TensorPower a n) (BellHalf (K * h)))
        (Prod (TensorPower b n) (BellHalf (K * h)))
        (TensorPower a n) (TensorPower b n)),
      0 < C ∧ 0 < c ∧
      extensionError (protocolEffectiveChannel (K * h) P)
          (μ.tensorPowerBipartite n) τ ≤
        C * Real.exp (-c * (h : ℝ) ^ 2 / (n : ℝ)) := by
  rcases hfree with ⟨K, C, c, hC, hc, hP⟩
  rcases hP n h hh hn with ⟨P, hPbound⟩
  refine ⟨K, C, c, P, hC, hc, ?_⟩
  exact (extensionError_protocolEffectiveChannel_le
    (μ.tensorPowerBipartite n) (K * h) P τ hτ).trans hPbound

/-- Trace-norm distance is a triangle inequality on states. -/
private lemma state_traceNormDistance_triangle_columns
    {α : Type} [Fintype α] [DecidableEq α]
    (ρ σ τ : State α) :
    ρ.traceNormDistance τ ≤ ρ.traceNormDistance σ + σ.traceNormDistance τ := by
  have h := traceNorm_add_le (ρ.matrix - σ.matrix) (σ.matrix - τ.matrix)
  have heq : ρ.matrix - τ.matrix =
      (ρ.matrix - σ.matrix) + (σ.matrix - τ.matrix) := by
    abel
  change traceNorm (ρ.matrix - τ.matrix) ≤
    traceNorm (ρ.matrix - σ.matrix) + traceNorm (σ.matrix - τ.matrix)
  rw [heq]
  exact h

/-- A channel contracts the trace-norm distance of states. -/
private lemma state_traceNormDistance_channel_le_columns
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Φ : Channel α β) (ρ σ : State α) :
    (Φ.applyState ρ).traceNormDistance (Φ.applyState σ) ≤ ρ.traceNormDistance σ := by
  have h := Channel.normalizedTraceDistance_applyState_le Φ ρ σ
  have h1 : (Φ.applyState ρ).normalizedTraceDistance (Φ.applyState σ) =
      (1 / 2 : ℝ) * (Φ.applyState ρ).traceNormDistance (Φ.applyState σ) := rfl
  have h2 : ρ.normalizedTraceDistance σ = (1 / 2 : ℝ) * ρ.traceNormDistance σ := rfl
  linarith

/-- Left-to-right composition of a sequence of channels on a fixed system:
`conversionComposeChannels T n = T (n-1) ∘ ⋯ ∘ T 0`. -/
def conversionComposeChannels {X : Type} [Fintype X] [DecidableEq X]
    (T : ℕ → Channel X X) : ℕ → Channel X X
  | 0 => Channel.idChannel X
  | n + 1 => (T n).comp (conversionComposeChannels T n)

/-- The `(q−1)`-step telescope: if each channel step moves `η_j` to within
`ε` of `η_{j+1}`, the composed channel moves `η_0` to within `n ε` of
`η_n`. -/
theorem conversionTelescope_error
    {X : Type} [Fintype X] [DecidableEq X]
    (T : ℕ → Channel X X) (η : ℕ → State X) {ε : ℝ} (hε : 0 ≤ ε)
    (hstep : ∀ j : ℕ, ((T j).applyState (η j)).traceNormDistance (η (j + 1)) ≤ ε) :
    ∀ n : ℕ,
      ((conversionComposeChannels T n).applyState (η 0)).traceNormDistance (η n) ≤
        (n : ℝ) * ε := by
  intro n
  induction n with
  | zero =>
      rw [show (conversionComposeChannels T 0).applyState (η 0) = η 0 by
        simp [conversionComposeChannels]]
      simpa only [State.traceNormDistance_self] using
        mul_nonneg (Nat.cast_nonneg (α := ℝ) 0) hε
  | succ n ih =>
      have happly : (conversionComposeChannels T (n + 1)).applyState (η 0) =
          (T n).applyState ((conversionComposeChannels T n).applyState (η 0)) := by
        change ((T n).comp (conversionComposeChannels T n)).applyState (η 0) =
          (T n).applyState ((conversionComposeChannels T n).applyState (η 0))
        rw [Channel.applyState_comp]
      rw [happly]
      have htri := state_traceNormDistance_triangle_columns
        ((T n).applyState ((conversionComposeChannels T n).applyState (η 0)))
        ((T n).applyState (η n)) (η (n + 1))
      have hcontr := state_traceNormDistance_channel_le_columns (T n)
        ((conversionComposeChannels T n).applyState (η 0)) (η n)
      have hstepn := hstep n
      have hsum : ((T n).applyState (η n)).traceNormDistance (η (n + 1)) +
          ((conversionComposeChannels T n).applyState (η 0)).traceNormDistance (η n) ≤
          ε + (n : ℝ) * ε := add_le_add hstepn ih
      have hn : ((n : ℝ) + 1) * ε = (n : ℝ) * ε + ε := by ring
      calc
        _ ≤ ((T n).applyState ((conversionComposeChannels T n).applyState (η 0))).traceNormDistance
              ((T n).applyState (η n)) +
            ((T n).applyState (η n)).traceNormDistance (η (n + 1)) := htri
        _ ≤ ((conversionComposeChannels T n).applyState (η 0)).traceNormDistance (η n) +
            ((T n).applyState (η n)).traceNormDistance (η (n + 1)) :=
              add_le_add hcontr le_rfl
        _ ≤ (n : ℝ) * ε + ε := by linarith [hsum]
        _ = ((n + 1 : ℕ) : ℝ) * ε := by push_cast; ring

/-! ## Column extraction and hybrid replacements -/

/-- Split a function on an index type at a distinguished point. -/
def finPiSplitAtEquiv {ι : Type} [DecidableEq ι] (j : ι) (α : Type) :
    (ι → α) ≃ Prod α ({k : ι // k ≠ j} → α) where
  toFun f := (f j, fun k => f k.1)
  invFun g := fun k => if h : k = j then g.1 else g.2 ⟨k, h⟩
  left_inv f := by
    funext k
    by_cases h : k = j <;> simp [h]
  right_inv g := by
    apply Prod.ext
    · simp
    · funext k
      simp [k.2]

/-- Coordinate equivalence between a recursive tensor power of `q`-tuple rows
and a matrix of `N` rows by `q` columns. -/
def rowCoordEquiv (A : Type) [DecidableEq A] (q N : ℕ) :
    TensorPower (TensorPower A q) N ≃ (Fin N → Fin q → A) :=
  (tensorPowerEquiv (a := TensorPower A q) N).trans
    (Equiv.piCongrRight (fun _ : Fin N => tensorPowerEquiv (a := A) q))

/-- Split coordinate functions on `N × q` positions into column `j` and the
remaining positions. -/
def finColumnSplitEquiv (A : Type) (q N : ℕ) (j : Fin q) :
    (Fin N → Fin q → A) ≃
      Prod (Fin N → A) (Fin N → {k : Fin q // k ≠ j} → A) where
  toFun f := (fun r => f r j, fun r k => f r k.1)
  invFun g := fun r k => if h : k = j then g.1 r else g.2 r ⟨k, h⟩
  left_inv f := by
    funext r k
    by_cases h : k = j <;> simp [h]
  right_inv g := by
    apply Prod.ext
    · funext r
      simp
    · funext r k
      simp [k.2]

/-- Extract column `j` (as `N` pairs) and the remaining registers from the
row layout. -/
def rowColumnSplitEquiv (A : Type) [DecidableEq A] (q N : ℕ) (j : Fin q) :
    TensorPower (TensorPower A q) N ≃
      Prod (TensorPower A N) (Fin N → {k : Fin q // k ≠ j} → A) :=
  (rowCoordEquiv A q N).trans
    ((finColumnSplitEquiv A q N j).trans
      (Equiv.prodCongr (tensorPowerEquiv (a := A) N).symm (Equiv.refl _)))

/-- Bipartite rearrangement extracting column `j` as a bipartite `N`-pair
register and the rest as reference. -/
def rowColumnBipartiteEquiv (a b : Type) [DecidableEq a] [DecidableEq b]
    (q N : ℕ) (j : Fin q) :
    Prod (TensorPower (TensorPower a q) N) (TensorPower (TensorPower b q) N) ≃
      Prod (Prod (TensorPower a N) (TensorPower b N))
        (Prod (Fin N → {k : Fin q // k ≠ j} → a)
          (Fin N → {k : Fin q // k ≠ j} → b)) :=
  (Equiv.prodCongr (rowColumnSplitEquiv a q N j) (rowColumnSplitEquiv b q N j)).trans
    (catalystInputEquiv (TensorPower a N) (TensorPower b N)
      (Fin N → {k : Fin q // k ≠ j} → a)
      (Fin N → {k : Fin q // k ≠ j} → b)).symm

/-- The bipartite state on the distinguished column `j` of a row-layout
state. -/
def columnState {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (q N : ℕ) (j : Fin q)
    (ρ : State (Prod (TensorPower (TensorPower a q) N)
      (TensorPower (TensorPower b q) N))) :
    State (Prod (TensorPower a N) (TensorPower b N)) :=
  (ρ.reindex (rowColumnBipartiteEquiv a b q N j)).marginalA

/-- The reference state (all columns other than `j`) of a row-layout state. -/
def columnRestState {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (q N : ℕ) (j : Fin q)
    (ρ : State (Prod (TensorPower (TensorPower a q) N)
      (TensorPower (TensorPower b q) N))) :
    State (Prod (Fin N → {k : Fin q // k ≠ j} → a)
      (Fin N → {k : Fin q // k ≠ j} → b)) :=
  (ρ.reindex (rowColumnBipartiteEquiv a b q N j)).marginalB

/-- Replace column `j` of a row-layout state by the product state
`μ^{⊗N}`, leaving every other column as it was. -/
def replaceColumnState {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (μ : State (Prod a b)) (q N : ℕ) (j : Fin q)
    (ρ : State (Prod (TensorPower (TensorPower a q) N)
      (TensorPower (TensorPower b q) N))) :
    State (Prod (TensorPower (TensorPower a q) N)
      (TensorPower (TensorPower b q) N)) :=
  (μ.tensorPowerBipartite N).prod (columnRestState q N j ρ) |>.reindex
    (rowColumnBipartiteEquiv a b q N j).symm

private lemma state_reindex_symm_reindex_symm_conversion
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : State β) (e : α ≃ β) :
    (ρ.reindex e.symm).reindex e = ρ := by
  apply State.ext
  ext x y
  simp [State.reindex]

/-- The distinguished column of a replaced state is exactly `μ^{⊗N}`. -/
theorem columnState_replaceColumnState
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (μ : State (Prod a b)) (q N : ℕ) (j : Fin q)
    (ρ : State (Prod (TensorPower (TensorPower a q) N)
      (TensorPower (TensorPower b q) N))) :
    columnState q N j (replaceColumnState μ q N j ρ) =
      μ.tensorPowerBipartite N := by
  unfold columnState replaceColumnState columnRestState
  rw [state_reindex_symm_reindex_symm_conversion _
    (rowColumnBipartiteEquiv a b q N j)]
  exact state_marginalA_prod_conversion _ _

/-- Conditional assembly of Theorem `sm:thm:convert` (Eq. `sm:eq:conversion`)
from the main conversion inequality and the GKS amortization step. -/
theorem conversionTheoremConclusion_of_hypotheses
    {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (α : State (Prod a b)) (σ : State (Prod c d))
    (hMain : MarginalConversionHypothesis α σ)
    (hGKS : GKSAmortizationHypothesis α σ) :
    ConversionTheoremConclusion α σ :=
  conversionRates_eq_of_main_inequalities α σ hMain hGKS

/-- Conditional assembly of Corollary `sm:cor:cm` from the conversion theorem
for `Φ₂`, the reciprocal-rate identifications, and the GKS amortization step. -/
theorem marginalPreparationCost_eq_entanglementCost_of_hypotheses
    {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (σ : State (Prod c d))
    (hMain : MarginalConversionHypothesis phi2State σ)
    (hGKS : GKSAmortizationHypothesis phi2State σ)
    (hrec : ReciprocalRateIdentifications σ) :
    MarginalCostCorollaryConclusion σ := by
  have hconv := (conversionTheoremConclusion_of_hypotheses phi2State σ hMain hGKS).1
  exact marginalPreparationCost_eq_entanglementCost_of_reciprocal_identifications σ
    hconv hrec

end

end Decoupling.LOCC
