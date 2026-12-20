import QIT.Util.Order.Majorization
import QIT.Symmetry.DeFinetti.RennerProjectors
import QIT.States.Purification.Gram
import QIT.States.Purification.ReferenceIsometry
import QIT.States.Purification.GramFactorization
import QIT.Protocols.LOCC.InstrumentEntanglement
import QIT.Protocols.LOCC.Construction
import Decoupling.LOCC.Core
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Perm

/-!
# Nielsen pure-state majorization

This module formalizes Nielsen's deterministic pure-state conversion theorem for
finite-dimensional bipartite pure states: a pure state `ψ` can be converted
deterministically to a pure state `φ` by finite adaptive LOCC (with no catalysts,
no postselection and no Bell resources) exactly when the sorted Schmidt
probability vector of `ψ` is majorized by that of `φ`.

The Schmidt probability vector is defined from the sorted eigenvalues of the
reduced state on Bob's system (`schmidtProb`).  We prove that Bob's reduced
state matrix equals the Gram matrix `A Aᴴ` of the amplitude matrix `A`
(`marginalB_matrix_eq_amplitudeMatrix_mul_conjTranspose`) and that the prefix
agrees with the sorted eigenvalues of Alice's reduced state, and expose a
prefix-sum majorization predicate
`SchmidtMajorizedBy` together with its equivalence to `QIT.Majorizes` on padded
finite vectors.

The necessity direction uses the concavity of spectral prefix sums
(`stateEigenPrefix_average_le`) and an induction over the adaptive LOCC tree.
The sufficiency direction uses Birkhoff/Hahn--Banach separation to write a
majorized probability vector as a convex combination of permutations of the
output vector, then constructs an explicit one-way finite instrument and
outcome-conditioned local channels implementing the corresponding weak
measurement and local unitaries.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix InnerProductSpace ComplexConjugate

open QIT

namespace Decoupling.LOCC

universe u v w x

noncomputable section

/-! ## Spectral prefix sums -/

/-- Sum of the `k` largest eigenvalues of a Hermitian matrix. -/
def eigenPrefix {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : ℕ) : ℝ :=
  ∑ i : Fin (Fintype.card ι), if (i : ℕ) < k then hA.eigenvalues₀ i else 0

/-- Sum of the `k` largest eigenvalues of a state density matrix. -/
def stateEigenPrefix {ι : Type u} [Fintype ι] [DecidableEq ι]
    (ρ : State ι) (k : ℕ) : ℝ :=
  eigenPrefix ρ.pos.isHermitian k

/-- Tail sum of the eigenvalues of a state density matrix after the `k` largest. -/
def stateEigenTail {ι : Type u} [Fintype ι] [DecidableEq ι]
    (ρ : State ι) (k : ℕ) : ℝ :=
  1 - stateEigenPrefix ρ k

lemma eigenvalues₀_nonneg_of_posSemidef {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (i : Fin (Fintype.card ι)) : 0 ≤ hA.isHermitian.eigenvalues₀ i := by
  have hpos : A.toEuclideanLin.IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr hA
  have hsymm : A.toEuclideanLin.IsSymmetric := hpos.isSymmetric
  have h := hpos.nonneg_eigenvalues finrank_euclideanSpace i
  simpa [Matrix.IsHermitian.eigenvalues₀, hsymm] using h

lemma eigenvalues₀_antitone_of_hermitian {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Antitone hA.eigenvalues₀ :=
  hA.eigenvalues₀_antitone

lemma eigenPrefix_nonneg {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (k : ℕ) :
    0 ≤ eigenPrefix hA.isHermitian k := by
  unfold eigenPrefix
  refine Finset.sum_nonneg ?_
  intro i _
  split_ifs
  · exact eigenvalues₀_nonneg_of_posSemidef hA i
  · exact le_rfl

lemma eigenPrefix_zero {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : eigenPrefix hA 0 = 0 := by
  unfold eigenPrefix
  simp

lemma eigenPrefix_mono {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {k l : ℕ} (hkl : k ≤ l) :
    eigenPrefix hA.isHermitian k ≤ eigenPrefix hA.isHermitian l := by
  unfold eigenPrefix
  refine Finset.sum_le_sum ?_
  intro i _
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact eigenvalues₀_nonneg_of_posSemidef hA i
  · exact le_rfl

lemma sum_fin_eq_sum_range {N : ℕ} (g : Fin N → ℝ) :
    (∑ i : Fin N, g i) =
      ∑ i ∈ Finset.range N, if h : i < N then g ⟨i, h⟩ else 0 := by
  let f : ℕ → ℝ := fun i => if h : i < N then g ⟨i, h⟩ else 0
  calc
    (∑ i : Fin N, g i) = ∑ i : Fin N, f i := by
      refine Finset.sum_congr rfl ?_
      intro i _
      have h : (i : ℕ) < N := i.isLt
      simp [f, h]
    _ = ∑ i ∈ Finset.range N, f i :=
      Fin.sum_univ_eq_sum_range f N
    _ = _ := rfl

lemma sum_range_ite_lt_eq {N k : ℕ} (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range N, if i < k then f i else 0) =
      ∑ i ∈ Finset.range k, if i < N then f i else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext i
  simp [and_comm]

lemma eigenPrefix_eq_sum_range {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : ℕ) :
    eigenPrefix hA k =
      ∑ i ∈ Finset.range k,
        if h : i < Fintype.card ι then hA.eigenvalues₀ ⟨i, h⟩ else 0 := by
  unfold eigenPrefix
  rw [sum_fin_eq_sum_range]
  have h1 :
      (∑ i ∈ Finset.range (Fintype.card ι),
          if h : i < Fintype.card ι then
            (if i < k then hA.eigenvalues₀ ⟨i, h⟩ else 0) else 0) =
        ∑ i ∈ Finset.range (Fintype.card ι),
          if i < k then
            (if h : i < Fintype.card ι then hA.eigenvalues₀ ⟨i, h⟩ else 0) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h : i < Fintype.card ι := Finset.mem_range.mp hi
    simp [h]
  rw [h1]
  rw [sum_range_ite_lt_eq
    (fun i => if h : i < Fintype.card ι then hA.eigenvalues₀ ⟨i, h⟩ else 0)]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : i < Fintype.card ι <;> simp [h]

lemma eigenPrefix_eq_one_of_state {ι : Type u} [Fintype ι] [DecidableEq ι]
    (ρ : State ι) {k : ℕ} (hk : Fintype.card ι ≤ k) :
    stateEigenPrefix ρ k = 1 := by
  unfold stateEigenPrefix eigenPrefix
  have hall : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k := fun i =>
    lt_of_lt_of_le i.isLt hk
  simp only [ite_true, hall]
  -- sum of sorted eigenvalues equals the real trace
  have hsum : ∑ i : Fin (Fintype.card ι), ρ.pos.isHermitian.eigenvalues₀ i = 1 := by
    have htr : ρ.matrix.trace = ∑ i : Fin (Fintype.card ι),
        ((ρ.pos.isHermitian.eigenvalues₀ i : ℝ) : ℂ) := by
      let e : Fin (Fintype.card ι) ≃ ι :=
        (Fintype.equivOfCardEq (Fintype.card_fin _))
      have h := ρ.pos.isHermitian.trace_eq_sum_eigenvalues
      rw [h]
      have hsum : (∑ i : ι, ((ρ.pos.isHermitian.eigenvalues i : ℝ) : ℂ)) =
          ∑ j : Fin (Fintype.card ι),
            ((ρ.pos.isHermitian.eigenvalues₀ j : ℝ) : ℂ) := by
        refine (Fintype.sum_equiv e _ _ ?_).symm
        intro j
        simp [Matrix.IsHermitian.eigenvalues, e]
      exact hsum
    have hre := congrArg Complex.re htr
    rw [ρ.trace_eq_one] at hre
    simpa using hre.symm
  simpa using hsum

/-! ## Schmidt probability vectors -/

/-- `schmidtProb ψ i` is the `i`-th largest Schmidt probability (eigenvalue of
the reduced state on Bob's system), padded by zeros beyond Bob's dimension. -/
def schmidtProb {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : PureVector (Prod a b)) (i : ℕ) : ℝ :=
  if h : i < Fintype.card b then
    ψ.state.marginalB.pos.isHermitian.eigenvalues₀ ⟨i, h⟩
  else 0

/-- Sum of the `k` largest Schmidt probabilities of a bipartite pure state. -/
def schmidtPrefix {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : PureVector (Prod a b)) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, schmidtProb ψ i

/-- Total Schmidt probability mass. -/
def schmidtTotal {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : PureVector (Prod a b)) : ℝ :=
  schmidtPrefix ψ (Fintype.card b)

/-- The Schmidt probability vector of `φ` majorizes that of `ψ`, i.e. the
sorted Schmidt-probability vector of the input `ψ` is majorized by that of the
output `φ`.  This is Nielsen's order for deterministic pure-state conversion. -/
def SchmidtMajorizedBy {a : Type u} {b : Type v} {c : Type w} {d : Type x}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (ψ : PureVector (Prod a b)) (φ : PureVector (Prod c d)) : Prop :=
  ∀ k : ℕ, schmidtPrefix ψ k ≤ schmidtPrefix φ k

lemma schmidtPrefix_eq_stateEigenPrefix {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : PureVector (Prod a b)) (k : ℕ) :
    schmidtPrefix ψ k = stateEigenPrefix ψ.state.marginalB k := by
  unfold schmidtPrefix stateEigenPrefix
  rw [eigenPrefix_eq_sum_range]
  unfold schmidtProb
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : i < Fintype.card b
  · simp [h]
  · simp [h]

lemma schmidtProb_nonneg {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : PureVector (Prod a b)) (i : ℕ) :
    0 ≤ schmidtProb ψ i := by
  unfold schmidtProb
  split_ifs with h
  · exact eigenvalues₀_nonneg_of_posSemidef ψ.state.marginalB.pos ⟨i, h⟩
  · exact le_rfl

lemma schmidtProb_antitone {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : PureVector (Prod a b)) :
    Antitone (schmidtProb ψ) := by
  intro i j hij
  by_cases hi : i < Fintype.card b
  · by_cases hj : j < Fintype.card b
    · simp only [schmidtProb, hi, hj, dite_eq_left]
      exact ψ.state.marginalB.pos.isHermitian.eigenvalues₀_antitone
        (show (⟨i, hi⟩ : Fin (Fintype.card b)) ≤ ⟨j, hj⟩ from hij)
    · simp only [schmidtProb, hi, hj, dite_eq_left, dite_eq_right, not_false_eq_true]
      exact eigenvalues₀_nonneg_of_posSemidef ψ.state.marginalB.pos ⟨i, hi⟩
  · have hj : ¬ j < Fintype.card b := fun h => hi (lt_of_le_of_lt hij h)
    simp [schmidtProb, hi, hj]

lemma schmidtProb_eq_zero_of_card_le {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : PureVector (Prod a b)) {i : ℕ} (hi : Fintype.card b ≤ i) :
    schmidtProb ψ i = 0 := by
  unfold schmidtProb
  simp [Nat.not_lt.mpr hi]

lemma schmidtPrefix_zero {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : PureVector (Prod a b)) :
    schmidtPrefix ψ 0 = 0 := by
  simp [schmidtPrefix]

lemma schmidtPrefix_mono {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : PureVector (Prod a b)) {k l : ℕ} (hkl : k ≤ l) :
    schmidtPrefix ψ k ≤ schmidtPrefix ψ l := by
  unfold schmidtPrefix
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr hkl) (fun i _ _ => schmidtProb_nonneg ψ i)

lemma schmidtPrefix_eq_one_of_card_le {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : PureVector (Prod a b)) {k : ℕ} (hk : Fintype.card b ≤ k) :
    schmidtPrefix ψ k = 1 := by
  rw [schmidtPrefix_eq_stateEigenPrefix]
  exact eigenPrefix_eq_one_of_state ψ.state.marginalB hk

lemma schmidtTotal_eq_one {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : PureVector (Prod a b)) :
    schmidtTotal ψ = 1 :=
  schmidtPrefix_eq_one_of_card_le ψ le_rfl

lemma schmidtPrefix_eq_sum_schmidtProbVec {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : PureVector (Prod a b)) (N k : ℕ) (hN : Fintype.card b ≤ N) :
    schmidtPrefix ψ k =
      ∑ i : Fin N, if (i : ℕ) < k then schmidtProb ψ i else 0 := by
  rw [sum_fin_eq_sum_range (fun i : Fin N =>
    if (i : ℕ) < k then schmidtProb ψ i else 0)]
  have h1 :
      (∑ i ∈ Finset.range N,
        if h : i < N then (if i < k then schmidtProb ψ i else 0) else 0) =
      ∑ i ∈ Finset.range N, if i < k then schmidtProb ψ i else 0 := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h : i < N := Finset.mem_range.mp hi
    simp [h]
  rw [h1]
  rw [sum_range_ite_lt_eq (schmidtProb ψ)]
  unfold schmidtPrefix
  refine Finset.sum_congr rfl ?_
  intro i hi
  by_cases h : i < N
  · simp [h]
  · have hge : Fintype.card b ≤ i := le_trans hN (Nat.le_of_not_lt h)
    have hzero : schmidtProb ψ i = 0 := schmidtProb_eq_zero_of_card_le ψ hge
    simp [h, hzero]

/-! ## Majorization of finite vectors -/

lemma descEntries_fin_eq_ofFn_of_antitone {N : ℕ} {x : Fin N → ℝ} (hx : Antitone x) :
    QIT.descEntries x = List.ofFn x := by
  unfold QIT.descEntries
  have huniv : (Finset.univ : Finset (Fin N)).toList.Perm (List.finRange N) := by
    have h := List.toFinset_toList (List.nodup_finRange N)
    rwa [List.toFinset_finRange] at h
  have hL1 : ((Finset.univ : Finset (Fin N)).toList.map x).Perm (List.ofFn x) := by
    rw [List.ofFn_eq_map]
    exact huniv.map x
  have hmerge : List.Perm
      (((Finset.univ : Finset (Fin N)).toList.map x).mergeSort (fun a b : ℝ => b ≤ a))
      (List.ofFn x) :=
    (List.mergeSort_perm _ _).trans hL1
  exact List.Perm.eq_of_sortedGE (QIT.descEntries_sortedGE x)
    hx.sortedGE_ofFn hmerge

lemma descPrefixSum_eq_vecPrefix_fin {N : ℕ} {x : Fin N → ℝ} (hx : Antitone x) (k : ℕ) :
    QIT.descPrefixSum x k =
      ∑ i : Fin N, if (i : ℕ) < k then x i else 0 := by
  unfold QIT.descPrefixSum
  rw [descEntries_fin_eq_ofFn_of_antitone hx]
  rw [List.sum_take_ofFn]
  rw [← Finset.sum_filter]

lemma descTotalSum_eq_sum_fin {N : ℕ} {x : Fin N → ℝ} (hx : Antitone x) :
    QIT.descTotalSum x = ∑ i : Fin N, x i := by
  unfold QIT.descTotalSum
  rw [descEntries_fin_eq_ofFn_of_antitone hx, List.sum_ofFn]

lemma descEntries_comp_perm_fin {N : ℕ} (x : Fin N → ℝ) (e : Equiv.Perm (Fin N)) :
    QIT.descEntries (fun i => x (e i)) = QIT.descEntries x := by
  unfold QIT.descEntries
  have huniv : (Finset.univ : Finset (Fin N)).toList.Perm (List.finRange N) := by
    have h := List.toFinset_toList (List.nodup_finRange N)
    rwa [List.toFinset_finRange] at h
  have hL1 : ((Finset.univ : Finset (Fin N)).toList.map (fun i => x (e i))).Perm
      (List.ofFn (fun i => x (e i))) := by
    rw [List.ofFn_eq_map]
    exact huniv.map _
  have hL2 : ((Finset.univ : Finset (Fin N)).toList.map x).Perm (List.ofFn x) := by
    rw [List.ofFn_eq_map]
    exact huniv.map x
  have hofn : List.Perm (List.ofFn (fun i => x (e i))) (List.ofFn x) :=
    Equiv.Perm.ofFn_comp_perm e x
  have hperm : List.Perm
      ((Finset.univ : Finset (Fin N)).toList.map (fun i => x (e i)))
      ((Finset.univ : Finset (Fin N)).toList.map x) :=
    hL1.trans (hofn.trans hL2.symm)
  have hmerge : List.Perm
      (((Finset.univ : Finset (Fin N)).toList.map (fun i => x (e i))).mergeSort
        (fun a b : ℝ => b ≤ a))
      (((Finset.univ : Finset (Fin N)).toList.map x).mergeSort (fun a b : ℝ => b ≤ a)) :=
    (List.mergeSort_perm _ _).trans (hperm.trans (List.mergeSort_perm _ _).symm)
  exact List.Perm.eq_of_sortedGE (QIT.descEntries_sortedGE _) (QIT.descEntries_sortedGE _) hmerge

lemma majorizes_comp_perm_fin {N : ℕ} (x y : Fin N → ℝ) (e : Equiv.Perm (Fin N)) :
    QIT.Majorizes (fun i => y (e i)) (fun i => x (e i)) ↔ QIT.Majorizes y x := by
  simp only [QIT.Majorizes, QIT.descPrefixSum, QIT.descTotalSum,
    descEntries_comp_perm_fin]

lemma sum_fin_ite_eq_sum_range_prefix {N : ℕ} (v : Fin N → ℝ) (k : ℕ) :
    (∑ i : Fin N, if (i : ℕ) < k then v i else 0) =
      ∑ i ∈ Finset.range k, if hi : i < N then v ⟨i, hi⟩ else 0 := by
  rw [sum_fin_eq_sum_range (fun i : Fin N => if (i : ℕ) < k then v i else 0)]
  have h1 :
      (∑ i ∈ Finset.range N,
        if h : i < N then (if i < k then v ⟨i, h⟩ else 0) else 0) =
      ∑ i ∈ Finset.range N,
        if i < k then (if h : i < N then v ⟨i, h⟩ else 0) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h : i < N := Finset.mem_range.mp hi
    simp [h]
  rw [h1, sum_range_ite_lt_eq]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : i < N <;> simp [h]

lemma sum_range_sub_prefix_nonneg {N : ℕ} {x y : Fin N → ℝ}
    (hpref : ∀ k : ℕ,
      (∑ i : Fin N, if (i : ℕ) < k then x i else 0) ≤
        ∑ i : Fin N, if (i : ℕ) < k then y i else 0)
    (i : ℕ) :
    0 ≤ (∑ j ∈ Finset.range (i + 1),
        ((if h : j < N then y ⟨j, h⟩ else 0) -
          (if h : j < N then x ⟨j, h⟩ else 0))) := by
  let xF : ℕ → ℝ := fun j => if h : j < N then x ⟨j, h⟩ else 0
  let yF : ℕ → ℝ := fun j => if h : j < N then y ⟨j, h⟩ else 0
  rw [Finset.sum_sub_distrib]
  have hx := sum_fin_ite_eq_sum_range_prefix x (i + 1)
  have hy := sum_fin_ite_eq_sum_range_prefix y (i + 1)
  change 0 ≤ (∑ j ∈ Finset.range (i + 1), yF j) - ∑ j ∈ Finset.range (i + 1), xF j
  have hle := hpref (i + 1)
  rw [hx, hy] at hle
  change (∑ j ∈ Finset.range (i + 1), xF j) ≤ ∑ j ∈ Finset.range (i + 1), yF j at hle
  linarith

lemma sum_mul_le_of_prefix_le_antitone {N : ℕ} {x y h : Fin N → ℝ}
    (hh : Antitone h) (hsum : ∑ i : Fin N, x i = ∑ i : Fin N, y i)
    (hpref : ∀ k : ℕ,
      (∑ i : Fin N, if (i : ℕ) < k then x i else 0) ≤
        ∑ i : Fin N, if (i : ℕ) < k then y i else 0) :
    ∑ i : Fin N, x i * h i ≤ ∑ i : Fin N, y i * h i := by
  let xF : ℕ → ℝ := fun i => if hi : i < N then x ⟨i, hi⟩ else 0
  let yF : ℕ → ℝ := fun i => if hi : i < N then y ⟨i, hi⟩ else 0
  let hF : ℕ → ℝ := fun i => if hi : i < N then h ⟨i, hi⟩ else 0
  have hxrange : (∑ i : Fin N, x i * h i) =
      ∑ i ∈ Finset.range N, xF i * hF i := by
    rw [sum_fin_eq_sum_range (fun i : Fin N => x i * h i)]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h : i < N := Finset.mem_range.mp hi
    simp [xF, hF, h]
  have hyrange : (∑ i : Fin N, y i * h i) =
      ∑ i ∈ Finset.range N, yF i * hF i := by
    rw [sum_fin_eq_sum_range (fun i : Fin N => y i * h i)]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h : i < N := Finset.mem_range.mp hi
    simp [yF, hF, h]
  rw [hxrange, hyrange]
  refine sub_nonneg.mp ?_
  rw [← Finset.sum_sub_distrib]
  have hrewrite : (∑ i ∈ Finset.range N, (yF i * hF i - xF i * hF i)) =
      ∑ i ∈ Finset.range N, (yF i - xF i) * hF i := by
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [hrewrite]
  cases N with
  | zero => simp
  | succ N' =>
    have hdiffsum : (∑ i ∈ Finset.range (N' + 1), (yF i - xF i)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hy : (∑ i ∈ Finset.range (N' + 1), yF i) = ∑ i : Fin (N' + 1), y i := by
        rw [sum_fin_eq_sum_range (fun i : Fin (N' + 1) => y i)]
      have hx : (∑ i ∈ Finset.range (N' + 1), xF i) = ∑ i : Fin (N' + 1), x i := by
        rw [sum_fin_eq_sum_range (fun i : Fin (N' + 1) => x i)]
      rw [hy, hx, hsum]
      ring
    have hparts := Finset.sum_range_by_parts'
      (fun i : ℕ => yF i - xF i) (fun i : ℕ => hF i) (N' + 1)
    simp only [smul_eq_mul] at hparts
    rw [hparts]
    have hterm : ∀ i ∈ Finset.range N',
        (∑ j ∈ Finset.range (i + 1), (yF j - xF j)) * (hF (i + 1) - hF i) ≤ 0 := by
      intro i hi
      have hiN : i < N' := Finset.mem_range.mp hi
      have hP : 0 ≤ ∑ j ∈ Finset.range (i + 1), (yF j - xF j) := by
        simpa [xF, yF] using sum_range_sub_prefix_nonneg hpref i
      have hanti : hF (i + 1) ≤ hF i := by
        have hi1 : i + 1 < N' + 1 := Nat.succ_lt_succ hiN
        have hi0 : i < N' + 1 := Nat.lt_trans hiN (Nat.lt_succ_self _)
        simp only [hF]
        rw [dite_eq_left hi1, dite_eq_left hi0]
        exact hh (Nat.le_succ i)
      have hdiff : hF (i + 1) - hF i ≤ 0 := sub_nonpos.mpr hanti
      exact mul_nonpos_of_nonneg_of_nonpos hP hdiff
    have hsumle : (∑ i ∈ Finset.range N',
        (∑ j ∈ Finset.range (i + 1), (yF j - xF j)) * (hF (i + 1) - hF i)) ≤ 0 :=
      Finset.sum_nonpos hterm
    simp only [Nat.add_sub_cancel]
    rw [hdiffsum]
    simp only [zero_mul, zero_sub]
    exact neg_nonneg.mpr hsumle

lemma monovary_of_antitone {N : ℕ} {f g : Fin N → ℝ}
    (hf : Antitone f) (hg : Antitone g) : Monovary f g := by
  intro i j hij
  have hnot : ¬ (i : ℕ) ≤ j := by
    intro hle
    have hleFin : i ≤ j := hle
    have := hg hleFin
    linarith
  have hji : j ≤ i := Nat.le_of_lt (Nat.lt_of_not_ge hnot)
  exact hf hji

lemma rearrangement_bound_fin {N : ℕ} {x : Fin N → ℝ} (hx : Antitone x) (c : Fin N → ℝ) :
    (∑ i, x i * c i) ≤
      ∑ i, x i * c (Tuple.sort (fun j : Fin N => -c j) i) := by
  let rho : Equiv.Perm (Fin N) := Tuple.sort (fun j : Fin N => -c j)
  have hmono : Monotone ((fun j : Fin N => -c j) ∘ rho) :=
    Tuple.monotone_sort (fun j : Fin N => -c j)
  have hcanti : Antitone (c ∘ rho) := by
    intro i j hij
    have h := hmono hij
    simp only [Function.comp_apply] at h ⊢
    linarith
  have hmonov : Monovary x (c ∘ rho) := monovary_of_antitone hx hcanti
  have h := hmonov.sum_smul_comp_perm_le_sum_smul (σ := rho.symm)
  simpa [Function.comp_apply, smul_eq_mul] using h

lemma sum_perm_mu_le_sorted {N : ℕ} {mu : Fin N → ℝ} (hmu : Antitone mu) (c : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) :
    (∑ i, mu (π i) * c i) ≤
      ∑ i, mu i * c (Tuple.sort (fun j : Fin N => -c j) i) := by
  let rho : Equiv.Perm (Fin N) := Tuple.sort (fun j : Fin N => -c j)
  have h1 : (∑ i, mu (π i) * c i) = ∑ j, mu j * c (π.symm j) := by
    refine Fintype.sum_equiv π (fun i => mu (π i) * c i)
      (fun j => mu j * c (π.symm j)) ?_
    intro i
    simp
  rw [h1]
  have hmono : Monotone ((fun j : Fin N => -c j) ∘ rho) :=
    Tuple.monotone_sort (fun j : Fin N => -c j)
  have hcanti : Antitone (c ∘ rho) := by
    intro i j hij
    have h := hmono hij
    simp only [Function.comp_apply] at h ⊢
    linarith
  have hmonov : Monovary mu (c ∘ rho) := monovary_of_antitone hmu hcanti
  have h := hmonov.sum_smul_comp_perm_le_sum_smul (σ := π.symm.trans rho.symm)
  simpa [Function.comp_apply, smul_eq_mul] using h

lemma exists_perm_weights_of_prefix_le {N : ℕ} {lam mu : Fin N → ℝ}
    (hlam : Antitone lam) (hmu : Antitone mu)
    (hsum : ∑ i, lam i = ∑ i, mu i)
    (hpref : ∀ k : ℕ,
      (∑ i : Fin N, if (i : ℕ) < k then lam i else 0) ≤
        ∑ i : Fin N, if (i : ℕ) < k then mu i else 0) :
    ∃ w : Equiv.Perm (Fin N) → ℝ, (∀ π, 0 ≤ w π) ∧ (∑ π, w π = 1) ∧
      ∀ i, lam i = ∑ π, w π * mu (π i) := by
  classical
  let P : Set (Fin N → ℝ) :=
    Set.range fun π : Equiv.Perm (Fin N) => (fun i => mu (π i))
  have hmem : lam ∈ convexHull ℝ P := by
    by_contra hnot
    have hconv : Convex ℝ (convexHull ℝ P) := convex_convexHull ℝ P
    have hfin : P.Finite := Set.finite_range _
    have hcompact : IsCompact (convexHull ℝ P) := hfin.isCompact_convexHull ℝ
    have hclosed : IsClosed (convexHull ℝ P) := hcompact.isClosed
    obtain ⟨f, u, hfu, hux⟩ :=
      geometric_hahn_banach_closed_point hconv hclosed hnot
    let c : Fin N → ℝ := fun i => f (Pi.single i (1 : ℝ))
    have hf_apply : ∀ y : Fin N → ℝ, f y = ∑ i, y i * c i := by
      intro y
      have hy : y = ∑ i : Fin N, y i • (Pi.single i (1 : ℝ) : Fin N → ℝ) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_smul]
      simp [c, smul_eq_mul]
    let rho : Equiv.Perm (Fin N) := Tuple.sort (fun j : Fin N => -c j)
    have hmono : Monotone ((fun j : Fin N => -c j) ∘ rho) :=
      Tuple.monotone_sort (fun j : Fin N => -c j)
    have hcanti : Antitone (c ∘ rho) := by
      intro i j hij
      have h := hmono hij
      simp only [Function.comp_apply] at h ⊢
      linarith
    have hle1 : f lam ≤ ∑ i, lam i * c (rho i) := by
      rw [hf_apply lam]
      exact rearrangement_bound_fin hlam c
    have hle2 : (∑ i, lam i * c (rho i)) ≤ ∑ i, mu i * c (rho i) :=
      sum_mul_le_of_prefix_le_antitone hcanti hsum hpref
    have hle3 : (∑ i, mu i * c (rho i)) = f (fun i => mu (rho.symm i)) := by
      rw [hf_apply]
      -- The sorted pairing dominates every permutation and is attained at rho.symm.
      refine le_antisymm ?_ (sum_perm_mu_le_sorted hmu c rho.symm)
      refine le_of_eq (Fintype.sum_equiv rho (fun i => mu i * c (rho i))
        (fun j => mu (rho.symm j) * c j) ?_)
      intro i
      simp
    have hp : (fun i : Fin N => mu (rho.symm i)) ∈ convexHull ℝ P :=
      subset_convexHull ℝ P (Set.mem_range.mpr ⟨rho.symm, rfl⟩)
    have hfp_lt : f (fun i : Fin N => mu (rho.symm i)) < u := hfu _ hp
    linarith
  obtain ⟨ι, hι, w, z, hw0, hw1, hz, hzw⟩ :=
    (mem_convexHull_iff_exists_fintype (R := ℝ)).mp hmem
  let πi : ι → Equiv.Perm (Fin N) := fun i => Classical.choose (hz i)
  have hπi : ∀ i, z i = (fun j => mu (πi i j)) := by
    intro i
    exact (Classical.choose_spec (hz i)).symm
  let w' : Equiv.Perm (Fin N) → ℝ := fun π =>
    ∑ i : ι, if πi i = π then w i else 0
  have hw'0 : ∀ π, 0 ≤ w' π := by
    intro π
    unfold w'
    refine Finset.sum_nonneg ?_
    intro i _
    split_ifs
    · exact hw0 i
    · exact le_rfl
  have hw'1 : ∑ π, w' π = 1 := by
    unfold w'
    rw [Finset.sum_comm]
    have hinner : ∀ i : ι,
        (∑ π : Equiv.Perm (Fin N), if πi i = π then w i else 0) = w i := by
      intro i
      rw [Finset.sum_eq_single (πi i)]
      · simp
      · intro π _ hπ
        have hne : πi i ≠ π := fun h => hπ h.symm
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    simp [hinner, hw1]
  refine ⟨w', hw'0, hw'1, ?_⟩
  intro j
  have hzwj := congrFun hzw j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hzwj
  rw [← hzwj]
  have hzterm : ∀ i : ι, z i j = mu (πi i j) := by
    intro i
    rw [hπi i]
  simp only [hzterm]
  calc
    (∑ i : ι, w i * mu (πi i j)) =
        ∑ i : ι, ∑ π : Equiv.Perm (Fin N),
          (if πi i = π then w i else 0) * mu (π j) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.sum_eq_single (πi i)]
      · simp
      · intro π _ hπ
        have hne : πi i ≠ π := fun h => hπ h.symm
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    _ = ∑ π : Equiv.Perm (Fin N),
          (∑ i : ι, if πi i = π then w i else 0) * mu (π j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro π _
      rw [Finset.sum_mul]

lemma antitone_comp_sort_neg {N : ℕ} (x : Fin N → ℝ) :
    Antitone (fun i : Fin N => x (Tuple.sort (fun j : Fin N => -x j) i)) := by
  intro i j hij
  have hmono : Monotone ((fun k : Fin N => -x k) ∘
      Tuple.sort (fun k : Fin N => -x k)) :=
    Tuple.monotone_sort (fun k : Fin N => -x k)
  have h := hmono hij
  simp only [Function.comp_apply] at h ⊢
  linarith

lemma exists_perm_weights_of_majorizes {N : ℕ} {lam mu : Fin N → ℝ}
    (hmaj : QIT.Majorizes mu lam) :
    ∃ w : Equiv.Perm (Fin N) → ℝ, (∀ π, 0 ≤ w π) ∧ (∑ π, w π = 1) ∧
      ∀ i, lam i = ∑ π, w π * mu (π i) := by
  classical
  let σlam : Equiv.Perm (Fin N) := Tuple.sort (fun i : Fin N => -lam i)
  let σmu : Equiv.Perm (Fin N) := Tuple.sort (fun i : Fin N => -mu i)
  let lamS : Fin N → ℝ := fun i => lam (σlam i)
  let muS : Fin N → ℝ := fun i => mu (σmu i)
  have hlamS : Antitone lamS := antitone_comp_sort_neg lam
  have hmuS : Antitone muS := antitone_comp_sort_neg mu
  have hdescLam : QIT.descEntries lamS = QIT.descEntries lam :=
    descEntries_comp_perm_fin lam σlam
  have hdescMu : QIT.descEntries muS = QIT.descEntries mu :=
    descEntries_comp_perm_fin mu σmu
  have hmajS : QIT.Majorizes muS lamS := by
    refine ⟨?_, ?_⟩
    · intro k
      have h := hmaj.1 k
      unfold QIT.descPrefixSum at h ⊢
      rw [hdescLam, hdescMu]
      exact h
    · have htot := hmaj.2
      unfold QIT.descTotalSum at htot ⊢
      rw [hdescLam, hdescMu]
      exact htot
  have hprefS : ∀ k : ℕ,
      (∑ i : Fin N, if (i : ℕ) < k then lamS i else 0) ≤
        ∑ i : Fin N, if (i : ℕ) < k then muS i else 0 := by
    intro k
    have h := hmajS.1 k
    rw [descPrefixSum_eq_vecPrefix_fin hlamS k,
      descPrefixSum_eq_vecPrefix_fin hmuS k] at h
    exact h
  have hsumS : ∑ i : Fin N, lamS i = ∑ i : Fin N, muS i := by
    rw [← descTotalSum_eq_sum_fin hlamS, ← descTotalSum_eq_sum_fin hmuS]
    exact hmajS.2
  obtain ⟨wS, hwS0, hwS1, hwSeq⟩ :=
    exists_perm_weights_of_prefix_le hlamS hmuS hsumS hprefS
  let F : Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin N) :=
  { toFun := fun π => (σlam.symm.trans π).trans σmu
    invFun := fun τ => (σlam.trans τ).trans σmu.symm
    left_inv := by
      intro π
      ext i
      simp [Equiv.trans_apply]
    right_inv := by
      intro τ
      ext i
      simp [Equiv.trans_apply] }
  let w : Equiv.Perm (Fin N) → ℝ := fun τ => wS (F.symm τ)
  have hw0 : ∀ π, 0 ≤ w π := fun π => hwS0 _
  have hw1 : ∑ π, w π = 1 := by
    have hreindex : (∑ τ : Equiv.Perm (Fin N), w τ) =
        ∑ π : Equiv.Perm (Fin N), wS π := by
      refine Fintype.sum_equiv F.symm (fun τ => wS (F.symm τ)) wS ?_
      intro τ
      rfl
    rw [hreindex, hwS1]
  refine ⟨w, hw0, hw1, ?_⟩
  intro i
  have hlam_i : lam i = lamS (σlam.symm i) := by simp [lamS]
  rw [hlam_i, hwSeq (σlam.symm i)]
  have hreindex : (∑ π : Equiv.Perm (Fin N),
        wS π * muS (π (σlam.symm i))) =
      ∑ τ : Equiv.Perm (Fin N), w τ * mu (τ i) := by
    refine Fintype.sum_equiv F
      (fun π => wS π * muS (π (σlam.symm i)))
      (fun τ => w τ * mu (τ i)) ?_
    intro π
    have hF : F.symm (F π) = π := F.symm_apply_apply π
    have hwF : w (F π) = wS π := by simp [w, hF]
    have hmu : mu ((F π) i) = muS (π (σlam.symm i)) := by
      simp [F, muS, Equiv.trans_apply]
    rw [hwF, hmu]
  rw [hreindex]

/-! ## Canonical diagonal pure states and Kraus channels -/

/-- Amplitude of the canonical diagonal pure state with Schmidt probabilities `v`. -/
def diagAmp {N : ℕ} (v : Fin N → ℝ) : Prod (Fin N) (Fin N) → ℂ :=
  fun z => if z.1 = z.2 then ((Real.sqrt (v z.1) : ℝ) : ℂ) else 0

/-- Canonical diagonal pure state with Schmidt probabilities `v`. -/
def diagPureVector {N : ℕ} (v : Fin N → ℝ) (hv0 : ∀ i, 0 ≤ v i)
    (hvsum : ∑ i, v i = 1) : PureVector (Prod (Fin N) (Fin N)) where
  amp := diagAmp v
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    simp only [dotProduct, diagAmp]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin N,
        (∑ j : Fin N, (if i = j then ((Real.sqrt (v i) : ℝ) : ℂ) else 0) *
          star (if i = j then ((Real.sqrt (v i) : ℝ) : ℂ) else 0)) =
        ((v i : ℝ) : ℂ) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [ite_true]
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        exact congrArg Complex.ofReal (Real.mul_self_sqrt (hv0 i))
      · intro j _ hji
        have hne : i ≠ j := fun h => hji h.symm
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    simp only [hinner]
    rw [← Complex.ofReal_sum, hvsum]
    simp

/-- Build a CPTP channel from an explicit Kraus family. -/
def channelOfKraus {a : Type u} {b : Type v} {κ : Type w}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype κ]
    (K : κ → Matrix b a ℂ)
    (hK : MatrixMap.krausAdjoint K (1 : CMatrix b) = 1) : Channel a b where
  map := MatrixMap.ofKraus K
  completelyPositive := MatrixMap.ofKraus_isCompletelyPositive K
  tracePreserving := MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one K hK
  mapsPositive := MatrixMap.ofKraus_mapsPositive K

/-- A single Kraus operator with `Kᴴ * K ≤ 1` defines a trace-nonincreasing CP map. -/
lemma tniCP_singleKraus_of_conjTranspose_mul_le_one {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (K : Matrix b a ℂ) (hK : Kᴴ * K ≤ 1) :
    MatrixMap.TraceNonincreasingCP (MatrixMap.ofKraus (fun _ : Unit => K)) := by
  refine ⟨MatrixMap.ofKraus_isCompletelyPositive _, ?_⟩
  intro X hX
  have hmap : (MatrixMap.ofKraus (fun _ : Unit => K)) X = K * X * Kᴴ := by
    simp [MatrixMap.ofKraus]
  change ((MatrixMap.ofKraus (fun _ : Unit => K)) X).trace.re ≤ X.trace.re
  rw [hmap]
  have hcyc : (K * X * Kᴴ).trace = (X * (Kᴴ * K)).trace := by
    calc
      (K * X * Kᴴ).trace = ((K * X) * Kᴴ).trace := rfl
      _ = (Kᴴ * (K * X)).trace := by rw [Matrix.trace_mul_comm]
      _ = ((Kᴴ * K) * X).trace := by rw [Matrix.mul_assoc]
      _ = (X * (Kᴴ * K)).trace := by rw [Matrix.trace_mul_comm]
  rw [hcyc]
  have hle := cMatrix_trace_mul_le_of_le_posSemidef_left hX hK
  simpa using hle

lemma posSemidef_one_sub_diagonal_real {N : ℕ} (d : Fin N → ℝ)
    (hd : ∀ i, d i ≤ 1) :
    (1 - Matrix.diagonal (fun i => ((d i : ℝ) : ℂ))).PosSemidef := by
  rw [show (1 : CMatrix (Fin N)) - Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => ((1 - d i : ℝ) : ℂ)) by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]]
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact_mod_cast sub_nonneg.mpr (hd i)

/-! ## Explicit Kraus operators for canonical LOCC -/

/-- Weighted permutation coefficient of the Alice weak measurement. -/
def permCoeff {N : ℕ} (w : Equiv.Perm (Fin N) → ℝ) (lam mu : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) (i : Fin N) : ℂ :=
  if lam i = 0 then 0 else ((Real.sqrt (w π * mu (π i) / lam i) : ℝ) : ℂ)

/-- Weighted permutation Kraus operator on Alice. -/
def permKraus {N : ℕ} (w : Equiv.Perm (Fin N) → ℝ) (lam mu : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r c => if r = π c then permCoeff w lam mu π c else 0

/-- Complement Kraus operator on Alice, supported on zero-Schmidt coordinates. -/
def compKraus {N : ℕ} (lam : Fin N → ℝ) (i0 : Fin N) (j : Fin N) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r c => if lam j = 0 ∧ c = j ∧ r = i0 then 1 else 0

/-- Partial permutation Kraus operator on Bob for a permutation outcome. -/
def bobPermKraus {N : ℕ} (mu : Fin N → ℝ) (π : Equiv.Perm (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r c => if r = π c ∧ mu (π c) ≠ 0 then 1 else 0

/-- Complement Kraus operator on Bob. -/
def bobCompKraus {N : ℕ} (mu : Fin N → ℝ) (i0 : Fin N)
    (π : Equiv.Perm (Fin N)) (j : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r c => if mu (π j) = 0 ∧ c = j ∧ r = i0 then 1 else 0

/-- Bob's Kraus family for a permutation outcome. -/
def bobKraus {N : ℕ} (mu : Fin N → ℝ) (i0 : Fin N)
    (π : Equiv.Perm (Fin N)) : Option (Fin N) → Matrix (Fin N) (Fin N) ℂ
  | none => bobPermKraus mu π
  | some j => bobCompKraus mu i0 π j

lemma permKraus_conjTranspose_mul_self {N : ℕ} {w : Equiv.Perm (Fin N) → ℝ}
    {lam mu : Fin N → ℝ} (hw0 : ∀ π, 0 ≤ w π) (hmu0 : ∀ i, 0 ≤ mu i)
    (hlam0 : ∀ i, 0 ≤ lam i) (π : Equiv.Perm (Fin N)) :
    (permKraus w lam mu π)ᴴ * permKraus w lam mu π =
      Matrix.diagonal (fun c : Fin N =>
        if lam c = 0 then 0 else ((w π * mu (π c) / lam c : ℝ) : ℂ)) := by
  ext c' c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permKraus, Matrix.of_apply]
  by_cases hcc : c' = c
  · subst c'
    rw [Matrix.diagonal_apply_eq]
    rw [Finset.sum_eq_single (π c)]
    · by_cases hlamc : lam c = 0
      · simp [permCoeff, hlamc]
      · have hlampos : 0 < lam c := lt_of_le_of_ne (hlam0 c) (Ne.symm hlamc)
        have hq : 0 ≤ w π * mu (π c) / lam c :=
          div_nonneg (mul_nonneg (hw0 π) (hmu0 (π c))) hlampos.le
        simp only [permCoeff, hlamc, ↓reduceIte]
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1
        exact Real.mul_self_sqrt hq
    · intro r _ hr
      have hne : r ≠ π c := hr
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · rw [Matrix.diagonal_apply_ne _ hcc]
    apply Finset.sum_eq_zero
    intro r _
    by_cases h1 : r = π c'
    · have h2 : r ≠ π c := by
        intro h2
        apply hcc
        apply π.injective
        rw [← h1, h2]
      simp only [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · simp only [ite_eq_right h1, star_zero, zero_mul]

lemma compKraus_conjTranspose_mul_self {N : ℕ} (lam : Fin N → ℝ) (i0 : Fin N)
    (j : Fin N) :
    (compKraus lam i0 j)ᴴ * compKraus lam i0 j =
      Matrix.diagonal (fun c : Fin N =>
        if lam j = 0 ∧ c = j then (1 : ℂ) else 0) := by
  ext c' c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, compKraus, Matrix.of_apply]
  by_cases hcc : c' = c
  · subst c'
    rw [Matrix.diagonal_apply_eq]
    by_cases hlj : lam c = 0
    · rw [Finset.sum_eq_single i0]
      · simp
      · intro r _ hr
        simp [hr]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · have hnot : ¬ (lam j = 0 ∧ c = j) := by
        rintro ⟨hj0, hcj⟩
        apply hlj
        simpa [hcj] using hj0
      rw [ite_eq_right hnot]
      apply Finset.sum_eq_zero
      intro r _
      have hcond : ¬ (lam j = 0 ∧ c = j ∧ r = i0) := fun h => hnot ⟨h.1, h.2.1⟩
      rw [ite_eq_right hcond]
      simp
  · rw [Matrix.diagonal_apply_ne _ hcc]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hlj : lam j = 0
    · by_cases hcj : c = j
      · have hc'j : c' ≠ j := by
          intro h; apply hcc; rw [hcj, h]
        simp [hlj, hcj, hc'j]
      · simp [hlj, hcj]
    · simp [hlj]

lemma bobPermKraus_conjTranspose_mul_self {N : ℕ} (mu : Fin N → ℝ)
    (π : Equiv.Perm (Fin N)) :
    (bobPermKraus mu π)ᴴ * bobPermKraus mu π =
      Matrix.diagonal (fun c : Fin N => if mu (π c) ≠ 0 then (1 : ℂ) else 0) := by
  ext c' c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bobPermKraus, Matrix.of_apply]
  by_cases hcc : c' = c
  · subst c'
    rw [Matrix.diagonal_apply_eq]
    by_cases hmu : mu (π c) ≠ 0
    · rw [Finset.sum_eq_single (π c)]
      · simp [hmu]
      · intro r _ hr
        simp [hr]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · have hm0 : mu (π c) = 0 := by simpa using hmu
      rw [ite_eq_right hmu]
      apply Finset.sum_eq_zero
      intro r _
      simp [hm0]
  · rw [Matrix.diagonal_apply_ne _ hcc]
    apply Finset.sum_eq_zero
    intro r _
    by_cases h1 : r = π c'
    · have h2 : r ≠ π c := by
        intro h2
        apply hcc
        apply π.injective
        exact h1.symm.trans h2
      have hc2 : ¬ (r = π c ∧ mu (π c) ≠ 0) := fun h => h2 h.1
      simp only [ite_eq_right hc2, mul_zero]
    · have hc1 : ¬ (r = π c' ∧ mu (π c') ≠ 0) := fun h => h1 h.1
      simp only [ite_eq_right hc1, star_zero, zero_mul]

lemma bobCompKraus_conjTranspose_mul_self {N : ℕ} (mu : Fin N → ℝ) (i0 : Fin N)
    (π : Equiv.Perm (Fin N)) (j : Fin N) :
    (bobCompKraus mu i0 π j)ᴴ * bobCompKraus mu i0 π j =
      Matrix.diagonal (fun c : Fin N =>
        if mu (π j) = 0 ∧ c = j then (1 : ℂ) else 0) := by
  ext c' c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bobCompKraus, Matrix.of_apply]
  by_cases hcc : c' = c
  · subst c'
    rw [Matrix.diagonal_apply_eq]
    by_cases hmj : mu (π j) = 0
    · by_cases hcj : c = j
      · rw [Finset.sum_eq_single i0]
        · simp [hmj, hcj]
        · intro r _ hr
          simp [hmj, hcj, hr]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      · simp [hmj, hcj]
    · have hnot : ¬ (mu (π j) = 0 ∧ c = j) := by
        intro h
        exact hmj h.1
      rw [ite_eq_right hnot]
      apply Finset.sum_eq_zero
      intro r _
      have hcond : ¬ (mu (π j) = 0 ∧ c = j ∧ r = i0) := fun h => hnot ⟨h.1, h.2.1⟩
      rw [ite_eq_right hcond]
      simp
  · rw [Matrix.diagonal_apply_ne _ hcc]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hmj : mu (π j) = 0
    · by_cases hcj : c = j
      · have hc'j : c' ≠ j := by
          intro h; apply hcc; rw [hcj, h]
        simp [hmj, hcj, hc'j]
      · simp [hmj, hcj]
    · simp [hmj]


/-- Alice's Kraus family: weighted permutations plus zero-coordinate complement. -/
def aliceKraus {N : ℕ} (w : Equiv.Perm (Fin N) → ℝ) (lam mu : Fin N → ℝ)
    (i0 : Fin N) : Sum (Equiv.Perm (Fin N)) (Fin N) → Matrix (Fin N) (Fin N) ℂ
  | Sum.inl π => permKraus w lam mu π
  | Sum.inr j => compKraus lam i0 j

lemma aliceKraus_krausAdjoint_one {N : ℕ} {w : Equiv.Perm (Fin N) → ℝ}
    {lam mu : Fin N → ℝ} (i0 : Fin N)
    (hw0 : ∀ π, 0 ≤ w π) (hmu0 : ∀ i, 0 ≤ mu i)
    (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam : ∀ i, lam i = ∑ π, w π * mu (π i)) :
    MatrixMap.krausAdjoint (aliceKraus w lam mu i0) 1 = 1 := by
  ext c' c
  simp only [MatrixMap.krausAdjoint, Matrix.mul_one]
  rw [Fintype.sum_sum_type]
  simp only [aliceKraus]
  simp_rw [permKraus_conjTranspose_mul_self hw0 hmu0 hlam0,
    compKraus_conjTranspose_mul_self]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hcc : c' = c
  · subst c'
    simp only [ite_true]
    by_cases hlamc : lam c = 0
    · rw [Finset.sum_eq_single c]
      · simp [hlamc]
      · intro j _ hj
        have hcj : c ≠ j := fun h => hj h.symm
        simp [hcj]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · have hlamcne : lam c ≠ 0 := hlamc
      have hreal : (∑ π : Equiv.Perm (Fin N), w π * mu (π c) / lam c) = 1 := by
        rw [← Finset.sum_div]
        have hnum : (∑ π : Equiv.Perm (Fin N), w π * mu (π c)) = lam c :=
          (hlam c).symm
        rw [hnum]
        exact div_self hlamcne
      have hpermzero : ∀ π : Equiv.Perm (Fin N),
          ((if lam c = 0 then (0 : ℂ) else ((w π * mu (π c) / lam c : ℝ) : ℂ))) =
            ((w π * mu (π c) / lam c : ℝ) : ℂ) := by
        intro π
        simp [hlamcne]
      simp_rw [hpermzero]
      rw [← Complex.ofReal_sum, hreal]
      simp only [Complex.ofReal_one]
      have hcompsum : (∑ j : Fin N,
          (if lam j = 0 ∧ c = j then (1 : ℂ) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hnotj : ¬ (lam j = 0 ∧ c = j) := by
          rintro ⟨hj0, hcj⟩
          apply hlamcne
          rw [hcj]
          exact hj0
        simp [hnotj]
      rw [hcompsum]
      simp
  · simp [hcc]

lemma bobKraus_krausAdjoint_one {N : ℕ} (mu : Fin N → ℝ) (i0 : Fin N)
    (π : Equiv.Perm (Fin N)) :
    MatrixMap.krausAdjoint (bobKraus mu i0 π) 1 = 1 := by
  ext c' c
  simp only [MatrixMap.krausAdjoint, Matrix.mul_one]
  rw [Fintype.sum_option]
  simp only [bobKraus]
  simp_rw [bobPermKraus_conjTranspose_mul_self,
    bobCompKraus_conjTranspose_mul_self]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hcc : c' = c
  · subst c'
    simp only [ite_true]
    by_cases hmu : mu (π c) = 0
    · have hperm0 : (if mu (π c) ≠ 0 then (1 : ℂ) else 0) = 0 := by
        simp [hmu]
      rw [hperm0, zero_add]
      rw [Finset.sum_eq_single c]
      · simp [hmu]
      · intro j _ hj
        have hcj : c ≠ j := fun h => hj h.symm
        simp [hcj]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · have hperm1 : (if mu (π c) ≠ 0 then (1 : ℂ) else 0) = 1 := by
        simp [hmu]
      rw [hperm1]
      have hcompsum : (∑ j : Fin N,
          (if mu (π j) = 0 ∧ c = j then (1 : ℂ) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hnotj : ¬ (mu (π j) = 0 ∧ c = j) := by
          rintro ⟨hj0, hcj⟩
          apply hmu
          rw [hcj]
          exact hj0
        simp [hnotj]
      rw [hcompsum]
      simp
  · simp [hcc]


lemma posSemidef_one_sub_diagonal_ite {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    (1 - Matrix.diagonal (fun c : Fin N => if P c then (1 : ℂ) else 0)).PosSemidef := by
  let d : Fin N → ℝ := fun c => if P c then 1 else 0
  have hd : ∀ c, d c ≤ 1 := by
    intro c
    dsimp [d]
    split_ifs <;> norm_num
  have h := posSemidef_one_sub_diagonal_real d hd
  convert h using 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, d]
    split_ifs <;> simp
  · simp [Matrix.diagonal, hij]

lemma matrix_le_one_of_diagonal_real {N : ℕ} {K : CMatrix (Fin N)} {d : Fin N → ℝ}
    (hK : Kᴴ * K = Matrix.diagonal (fun c => ((d c : ℝ) : ℂ)))
    (hd : ∀ c, d c ≤ 1) : Kᴴ * K ≤ 1 := by
  rw [Matrix.le_iff, hK]
  exact posSemidef_one_sub_diagonal_real d hd

lemma permDiag_le_one {N : ℕ} {w : Equiv.Perm (Fin N) → ℝ} {lam mu : Fin N → ℝ}
    (hw0 : ∀ π, 0 ≤ w π) (hmu0 : ∀ i, 0 ≤ mu i)
    (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam : ∀ i, lam i = ∑ π, w π * mu (π i))
    (π : Equiv.Perm (Fin N)) (c : Fin N) :
    (if lam c = 0 then 0 else w π * mu (π c) / lam c) ≤ 1 := by
  by_cases hc : lam c = 0
  · simp [hc]
  · have hcpos : 0 < lam c := lt_of_le_of_ne (hlam0 c) (Ne.symm hc)
    have hsingle : w π * mu (π c) ≤ lam c := by
      rw [hlam c]
      exact Finset.single_le_sum
        (f := fun σ : Equiv.Perm (Fin N) => w σ * mu (σ c))
        (fun σ _ => mul_nonneg (hw0 σ) (hmu0 (σ c))) (Finset.mem_univ π)
    simp only [hc, ite_false]
    exact (div_le_one hcpos).mpr hsingle

lemma aliceKraus_branch_le_one {N : ℕ} {w : Equiv.Perm (Fin N) → ℝ}
    {lam mu : Fin N → ℝ} (i0 : Fin N)
    (hw0 : ∀ π, 0 ≤ w π) (hmu0 : ∀ i, 0 ≤ mu i)
    (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam : ∀ i, lam i = ∑ π, w π * mu (π i))
    (r : Sum (Equiv.Perm (Fin N)) (Fin N)) :
    (aliceKraus w lam mu i0 r)ᴴ * aliceKraus w lam mu i0 r ≤ 1 := by
  cases r with
  | inl π =>
      change (permKraus w lam mu π)ᴴ * permKraus w lam mu π ≤ 1
      rw [Matrix.le_iff]
      have hdiag : (permKraus w lam mu π)ᴴ * permKraus w lam mu π =
          Matrix.diagonal (fun c : Fin N =>
            (((if lam c = 0 then 0 else w π * mu (π c) / lam c : ℝ)) : ℂ)) := by
        rw [permKraus_conjTranspose_mul_self hw0 hmu0 hlam0 π]
        congr 1
        funext c
        by_cases hc : lam c = 0 <;> simp [hc]
      rw [hdiag]
      exact posSemidef_one_sub_diagonal_real _
        (fun c => permDiag_le_one hw0 hmu0 hlam0 hlam π c)
  | inr j =>
      rw [Matrix.le_iff, show aliceKraus w lam mu i0 (Sum.inr j) = compKraus lam i0 j from rfl]
      rw [compKraus_conjTranspose_mul_self]
      exact posSemidef_one_sub_diagonal_ite (fun c => lam j = 0 ∧ c = j)

lemma bobKraus_branch_le_one {N : ℕ} (mu : Fin N → ℝ) (i0 : Fin N)
    (π : Equiv.Perm (Fin N)) (k : Option (Fin N)) :
    (bobKraus mu i0 π k)ᴴ * bobKraus mu i0 π k ≤ 1 := by
  cases k with
  | none =>
      rw [Matrix.le_iff]
      change (1 - (bobPermKraus mu π)ᴴ * bobPermKraus mu π).PosSemidef
      rw [bobPermKraus_conjTranspose_mul_self]
      exact posSemidef_one_sub_diagonal_ite (fun c => mu (π c) ≠ 0)
  | some j =>
      rw [Matrix.le_iff]
      change (1 - (bobCompKraus mu i0 π j)ᴴ * bobCompKraus mu i0 π j).PosSemidef
      rw [bobCompKraus_conjTranspose_mul_self]
      exact posSemidef_one_sub_diagonal_ite (fun c => mu (π j) = 0 ∧ c = j)

/-- Alice's finite instrument for the canonical majorization protocol. -/
def canonicalAliceInstrument {N : ℕ} {w : Equiv.Perm (Fin N) → ℝ}
    {lam mu : Fin N → ℝ} (i0 : Fin N)
    (hw0 : ∀ π, 0 ≤ w π) (hmu0 : ∀ i, 0 ≤ mu i)
    (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam : ∀ i, lam i = ∑ π, w π * mu (π i)) :
    FiniteInstrument (Fin N) (Fin N) (Sum (Equiv.Perm (Fin N)) (Fin N)) where
  branch r := MatrixMap.ofKraus (fun _ : Unit => aliceKraus w lam mu i0 r)
  branchTraceNonincreasingCP r :=
    tniCP_singleKraus_of_conjTranspose_mul_le_one _
      (aliceKraus_branch_le_one i0 hw0 hmu0 hlam0 hlam r)
  total := channelOfKraus (aliceKraus w lam mu i0)
    (aliceKraus_krausAdjoint_one i0 hw0 hmu0 hlam0 hlam)
  sum_branch_eq_total := by
    apply LinearMap.ext
    intro X
    simp [MatrixMap.ofKraus, channelOfKraus]

/-- Bob's outcome-conditioned channels for the canonical majorization protocol. -/
def canonicalBobChannel {N : ℕ} (mu : Fin N → ℝ) (i0 : Fin N) :
    Sum (Equiv.Perm (Fin N)) (Fin N) → Channel (Fin N) (Fin N)
  | Sum.inl π => channelOfKraus (bobKraus mu i0 π) (bobKraus_krausAdjoint_one mu i0 π)
  | Sum.inr _ => Channel.idChannel (Fin N)


lemma sqrt_div_mul_sqrt {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    Real.sqrt (a * b / c) * Real.sqrt c = Real.sqrt a * Real.sqrt b := by
  have hq : 0 ≤ a * b / c := div_nonneg (mul_nonneg ha hb) hc.le
  rw [← Real.sqrt_mul hq c]
  have hcancel : a * b / c * c = a * b := by
    field_simp [ne_of_gt hc]
  rw [hcancel, Real.sqrt_mul ha b]

lemma rankOneMatrix_real_sqrt_smul {ι : Type u} [Fintype ι] [DecidableEq ι]
    {w : ℝ} (hw : 0 ≤ w) (v : ι → ℂ) :
    rankOneMatrix (fun x => ((Real.sqrt w : ℝ) : ℂ) * v x) =
      ((w : ℝ) : ℂ) • rankOneMatrix v := by
  ext x y
  simp only [rankOneMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  set c : ℂ := ((Real.sqrt w : ℝ) : ℂ)
  have hc : star c = c := by
    dsimp [c]
    exact Complex.conj_ofReal (Real.sqrt w)
  have hsq : c * c = ((w : ℝ) : ℂ) := by
    dsimp [c]
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt hw)
  have h1 : star (c * v y) = star (v y) * c := by
    rw [star_mul, hc]
  rw [h1]
  calc
    (c * v x) * (star (v y) * c) = (c * c) * (v x * star (v y)) := by ring
    _ = ((w : ℝ) : ℂ) * (v x * star (v y)) := by rw [hsq]

lemma postAmp_perm {N : ℕ} {w : Equiv.Perm (Fin N) → ℝ} {lam mu : Fin N → ℝ}
    (hw0 : ∀ π, 0 ≤ w π) (hmu0 : ∀ i, 0 ≤ mu i)
    (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam : ∀ i, lam i = ∑ π, w π * mu (π i))
    (π : Equiv.Perm (Fin N)) (x y : Fin N) :
    (∑ a : Fin N, ∑ b : Fin N,
      permKraus w lam mu π x a * bobPermKraus mu π y b * diagAmp lam (a, b))
      = ((Real.sqrt (w π) : ℝ) : ℂ) * diagAmp mu (x, y) := by
  have hinner : ∀ a : Fin N,
      (∑ b : Fin N,
        permKraus w lam mu π x a * bobPermKraus mu π y b * diagAmp lam (a, b)) =
      permKraus w lam mu π x a * bobPermKraus mu π y a *
        ((Real.sqrt (lam a) : ℝ) : ℂ) := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp [diagAmp]
    · intro b _ hba
      have hab : a ≠ b := fun h => hba h.symm
      simp [diagAmp, hab]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  simp_rw [hinner]
  by_cases hxy : x = y
  · subst hxy
    let a0 : Fin N := π.symm x
    have hπa0 : π a0 = x := π.apply_symm_apply x
    rw [Finset.sum_eq_single a0]
    · simp only [diagAmp, ite_true, permKraus, bobPermKraus, Matrix.of_apply,
        hπa0, true_and]
      by_cases hlam0a : lam a0 = 0
      · have hzero : w π * mu x = 0 := by
          have hsum0 : (∑ σ : Equiv.Perm (Fin N), w σ * mu (σ a0)) = 0 := by
            rw [← hlam a0, hlam0a]
          have hsingle : w π * mu (π a0) ≤
              ∑ σ : Equiv.Perm (Fin N), w σ * mu (σ a0) :=
            Finset.single_le_sum
              (f := fun σ : Equiv.Perm (Fin N) => w σ * mu (σ a0))
              (fun σ _ => mul_nonneg (hw0 σ) (hmu0 (σ a0))) (Finset.mem_univ π)
          have hnonneg : 0 ≤ w π * mu (π a0) := mul_nonneg (hw0 π) (hmu0 (π a0))
          have : w π * mu (π a0) = 0 := le_antisymm (hsingle.trans_eq hsum0) hnonneg
          simpa [hπa0] using this
        have hsqrtprod : Real.sqrt (w π) * Real.sqrt (mu x) = 0 := by
          rw [← Real.sqrt_mul (hw0 π) (mu x), hzero, Real.sqrt_zero]
        have hc0 : permCoeff w lam mu π a0 = 0 := by simp [permCoeff, hlam0a]
        have hprodC : (((Real.sqrt (w π) : ℝ) : ℂ) *
            ((Real.sqrt (mu x) : ℝ) : ℂ)) = 0 := by
          rw [← Complex.ofReal_mul, hsqrtprod]
          simp
        rw [hc0]
        simp [hprodC]
      · have hlampos : 0 < lam a0 := lt_of_le_of_ne (hlam0 a0) (Ne.symm hlam0a)
        by_cases hmux : mu x = 0
        · have hbob0 : (if mu x ≠ 0 then (1 : ℂ) else 0) = 0 := by simp [hmux]
          have hcoeff0 : permCoeff w lam mu π a0 = 0 := by
            simp [permCoeff, hlam0a, hπa0, hmux]
          rw [hcoeff0, hbob0]
          simp [hmux]
        · have hbob : (if mu x ≠ 0 then (1 : ℂ) else 0) = 1 := by
            simp [hmux]
          rw [hbob, mul_one]
          simp only [permCoeff, hlam0a, ↓reduceIte]
          have hsqrt : Real.sqrt (w π * mu (π a0) / lam a0) * Real.sqrt (lam a0) =
              Real.sqrt (w π) * Real.sqrt (mu (π a0)) :=
            sqrt_div_mul_sqrt (hw0 π) (hmu0 (π a0)) hlampos
          have hsqrt' : Real.sqrt (w π * mu (π a0) / lam a0) * Real.sqrt (lam a0) =
              Real.sqrt (w π) * Real.sqrt (mu x) := by
            simpa [hπa0] using hsqrt
          simpa [← Complex.ofReal_mul] using congrArg Complex.ofReal hsqrt'
    · intro a _ ha
      have hne : x ≠ π a := by
        intro h
        apply ha
        apply π.injective
        rw [hπa0, h]
      simp [permKraus, hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · have hdiagmu : diagAmp mu (x, y) = 0 := by simp [diagAmp, hxy]
    rw [hdiagmu, mul_zero]
    apply Finset.sum_eq_zero
    intro a _
    by_cases h1 : x = π a
    · have h2 : y ≠ π a := by
        intro h2
        apply hxy
        rw [h1, h2]
      simp [permKraus, bobPermKraus, h1, h2]
    · simp [permKraus, h1]


lemma postAmp_bobComp_zero {N : ℕ} {w : Equiv.Perm (Fin N) → ℝ}
    {lam mu : Fin N → ℝ} (i0 : Fin N) (π : Equiv.Perm (Fin N)) (j : Fin N)
    (x y : Fin N) :
    (∑ a : Fin N, ∑ b : Fin N,
      permKraus w lam mu π x a * bobCompKraus mu i0 π j y b * diagAmp lam (a, b))
      = 0 := by
  by_cases hcond : y = i0 ∧ mu (π j) = 0
  · obtain ⟨hy, hmuj⟩ := hcond
    rw [hy]
    have hinner : ∀ a : Fin N,
        (∑ b : Fin N,
          (permKraus w lam mu π) x a * bobCompKraus mu i0 π j i0 b *
            diagAmp lam (a, b)) =
        (permKraus w lam mu π) x a * diagAmp lam (a, j) := by
      intro a
      rw [Finset.sum_eq_single j]
      · simp [bobCompKraus, hmuj]
      · intro b _ hbj
        have hne : b ≠ j := hbj
        simp [bobCompKraus, hmuj, hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    simp_rw [hinner]
    rw [Finset.sum_eq_single j]
    · have hcoeffj : permCoeff w lam mu π j = 0 := by
        unfold permCoeff
        by_cases hlj : lam j = 0
        · simp [hlj]
        · simp [hlj, hmuj]
      simp [permKraus, diagAmp, hcoeffj]
    · intro a _ haj
      have hne : a ≠ j := haj
      simp [diagAmp, hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    have hnot : ¬ (mu (π j) = 0 ∧ b = j ∧ i0 = i0 ∧ y = i0) := by
      intro h
      exact hcond ⟨h.2.2.2, h.1⟩
    have hnot' : ¬ (mu (π j) = 0 ∧ b = j ∧ y = i0) := fun h => hcond ⟨h.2.2, h.1⟩
    simp [bobCompKraus, hnot']

lemma postAmp_comp_id_zero {N : ℕ} (lam : Fin N → ℝ) (i0 : Fin N) (j : Fin N)
    (x y : Fin N) :
    (∑ a : Fin N, ∑ b : Fin N,
      compKraus lam i0 j x a * (if y = b then (1 : ℂ) else 0) * diagAmp lam (a, b))
      = 0 := by
  have hinner : ∀ a : Fin N,
      (∑ b : Fin N,
        compKraus lam i0 j x a * (if y = b then (1 : ℂ) else 0) * diagAmp lam (a, b)) =
      compKraus lam i0 j x a * diagAmp lam (a, y) := by
    intro a
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hby
      have hyb : y ≠ b := fun h => hby h.symm
      simp [hyb]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  simp_rw [hinner]
  by_cases hlj : lam j = 0
  · rw [Finset.sum_eq_single j]
    · simp [compKraus, diagAmp, hlj]
    · intro a _ haj
      have hne : a ≠ j := haj
      simp [compKraus, hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · apply Finset.sum_eq_zero
    intro a _
    simp [compKraus, hlj]


/-- The canonical one-way LOCC protocol realizing a permutation decomposition. -/
def canonicalProtocol {N : ℕ} {w : Equiv.Perm (Fin N) → ℝ}
    {lam mu : Fin N → ℝ} (i0 : Fin N)
    (hw0 : ∀ π, 0 ≤ w π) (hmu0 : ∀ i, 0 ≤ mu i)
    (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam : ∀ i, lam i = ∑ π, w π * mu (π i)) :
    MultiRoundLOCC (Fin N) (Fin N) (Fin N) (Fin N) :=
  MultiRoundLOCC.ofOneWay
    (OneWayLOCC.ofFiniteInstrument
      (canonicalAliceInstrument i0 hw0 hmu0 hlam0 hlam)
      (canonicalBobChannel mu i0))

lemma kron_perm_branch_action {N : ℕ} {w : Equiv.Perm (Fin N) → ℝ}
    {lam mu : Fin N → ℝ} (i0 : Fin N)
    (hw0 : ∀ π, 0 ≤ w π) (hmu0 : ∀ i, 0 ≤ mu i)
    (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam : ∀ i, lam i = ∑ π, w π * mu (π i))
    (π : Equiv.Perm (Fin N)) :
    MatrixMap.kron (MatrixMap.ofKraus (fun _ : Unit => permKraus w lam mu π))
        (MatrixMap.ofKraus (bobKraus mu i0 π)) (rankOneMatrix (diagAmp lam)) =
      ((w π : ℝ) : ℂ) • rankOneMatrix (diagAmp mu) := by
  rw [← FiniteInstrument.sum_rankOne_bilocalPostAmplitude_eq_kron_ofKraus
    (KA := fun _ : Unit => permKraus w lam mu π)
    (KB := bobKraus mu i0 π) (v := diagAmp lam)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.univ_unit, Finset.sum_singleton]
  rw [Fintype.sum_option]
  change rankOneMatrix (fun x : Prod (Fin N) (Fin N) =>
      ∑ a : Fin N, ∑ r : Fin N,
        permKraus w lam mu π x.1 a * bobPermKraus mu π x.2 r *
          diagAmp lam (a, r)) +
      (∑ j : Fin N, rankOneMatrix (fun x : Prod (Fin N) (Fin N) =>
        ∑ a : Fin N, ∑ r : Fin N,
          permKraus w lam mu π x.1 a * bobCompKraus mu i0 π j x.2 r *
            diagAmp lam (a, r))) =
    ((w π : ℝ) : ℂ) • rankOneMatrix (diagAmp mu)
  have hnone : rankOneMatrix (fun x : Prod (Fin N) (Fin N) =>
      ∑ a : Fin N, ∑ r : Fin N,
        permKraus w lam mu π x.1 a * bobPermKraus mu π x.2 r *
          diagAmp lam (a, r)) =
      ((w π : ℝ) : ℂ) • rankOneMatrix (diagAmp mu) := by
    have hfun : (fun x : Prod (Fin N) (Fin N) =>
        ∑ a : Fin N, ∑ r : Fin N,
          permKraus w lam mu π x.1 a * bobPermKraus mu π x.2 r *
            diagAmp lam (a, r)) =
        fun x => ((Real.sqrt (w π) : ℝ) : ℂ) * diagAmp mu x := by
      funext x
      exact postAmp_perm hw0 hmu0 hlam0 hlam π x.1 x.2
    rw [hfun]
    exact rankOneMatrix_real_sqrt_smul (hw0 π) (diagAmp mu)
  have hsome : ∀ j : Fin N,
      rankOneMatrix (fun x : Prod (Fin N) (Fin N) =>
        ∑ a : Fin N, ∑ r : Fin N,
          permKraus w lam mu π x.1 a * bobCompKraus mu i0 π j x.2 r *
            diagAmp lam (a, r)) = 0 := by
    intro j
    have hfun : (fun x : Prod (Fin N) (Fin N) =>
        ∑ a : Fin N, ∑ r : Fin N,
          permKraus w lam mu π x.1 a * bobCompKraus mu i0 π j x.2 r *
            diagAmp lam (a, r)) = 0 := by
      funext x
      exact postAmp_bobComp_zero i0 π j x.1 x.2
    rw [hfun]
    simp [rankOneMatrix]
  rw [hnone]
  simp_rw [hsome]
  simp

lemma kron_comp_branch_action {N : ℕ} (lam : Fin N → ℝ) (i0 : Fin N) (j : Fin N) :
    MatrixMap.kron (MatrixMap.ofKraus (fun _ : Unit => compKraus lam i0 j))
        (Channel.idChannel (Fin N)).map (rankOneMatrix (diagAmp lam)) = 0 := by
  have hid : (Channel.idChannel (Fin N)).map =
      MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix (Fin N))) := rfl
  rw [hid]
  rw [← FiniteInstrument.sum_rankOne_bilocalPostAmplitude_eq_kron_ofKraus
    (KA := fun _ : Unit => compKraus lam i0 j)
    (KB := fun _ : Unit => (1 : CMatrix (Fin N))) (v := diagAmp lam)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.univ_unit, Finset.sum_singleton]
  have hzero : (fun x : Prod (Fin N) (Fin N) =>
      ∑ a : Fin N, ∑ r : Fin N,
        compKraus lam i0 j x.1 a *
          (1 : CMatrix (Fin N)) x.2 r * diagAmp lam (a, r)) = 0 := by
    funext x
    simp only [Matrix.one_apply]
    exact postAmp_comp_id_zero lam i0 j x.1 x.2
  rw [hzero]
  simp [rankOneMatrix]

lemma canonicalProtocol_realization_action {N : ℕ} {w : Equiv.Perm (Fin N) → ℝ}
    {lam mu : Fin N → ℝ} (i0 : Fin N)
    (hw0 : ∀ π, 0 ≤ w π) (hw1 : ∑ π, w π = 1)
    (hmu0 : ∀ i, 0 ≤ mu i)
    (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam : ∀ i, lam i = ∑ π, w π * mu (π i)) :
    (canonicalProtocol i0 hw0 hmu0 hlam0 hlam).realization.map
        (rankOneMatrix (diagAmp lam)) =
      rankOneMatrix (diagAmp mu) := by
  have hmap : (canonicalProtocol i0 hw0 hmu0 hlam0 hlam).realization.map =
      ∑ r : Sum (Equiv.Perm (Fin N)) (Fin N),
        MatrixMap.kron ((canonicalAliceInstrument i0 hw0 hmu0 hlam0 hlam).branch r)
          (canonicalBobChannel mu i0 r).map := by
    rw [canonicalProtocol, MultiRoundLOCC.ofOneWay_realization_map]
    exact OneWayLOCC.ofFiniteInstrument_toChannel_map _ _
  rw [hmap, LinearMap.sum_apply, Fintype.sum_sum_type]
  have hperm : ∀ π : Equiv.Perm (Fin N),
      MatrixMap.kron
          ((canonicalAliceInstrument i0 hw0 hmu0 hlam0 hlam).branch (Sum.inl π))
          (canonicalBobChannel mu i0 (Sum.inl π)).map (rankOneMatrix (diagAmp lam)) =
        ((w π : ℝ) : ℂ) • rankOneMatrix (diagAmp mu) := by
    intro π
    simpa [canonicalAliceInstrument, canonicalBobChannel, channelOfKraus,
      aliceKraus] using
      kron_perm_branch_action i0 hw0 hmu0 hlam0 hlam π
  have hcomp : ∀ j : Fin N,
      MatrixMap.kron
          ((canonicalAliceInstrument i0 hw0 hmu0 hlam0 hlam).branch (Sum.inr j))
          (canonicalBobChannel mu i0 (Sum.inr j)).map (rankOneMatrix (diagAmp lam)) = 0 := by
    intro j
    simpa [canonicalAliceInstrument, canonicalBobChannel, channelOfKraus,
      aliceKraus] using
      kron_comp_branch_action lam i0 j
  rw [Finset.sum_congr rfl (fun π _ => hperm π),
    Finset.sum_congr rfl (fun j _ => hcomp j)]
  simp only [Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_smul]
  have hsumC : (∑ π : Equiv.Perm (Fin N), ((w π : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, hw1]
    simp
  rw [hsumC, one_smul]


lemma card_filter_fin_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n => (j : ℕ) < k)).card = k := by
  classical
  let f : Fin k → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun x : Fin n => x.val) hij
  have hS : (Finset.univ.filter (fun j : Fin n => (j : ℕ) < k)) =
      Finset.univ.image f := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [hS, Finset.card_image_of_injective _ hf]
  simp

lemma sum_mul_le_top_of_antitone {n k : ℕ} (hk : k ≤ n) {lam p : Fin n → ℝ}
    (hlam : Antitone lam) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (hpsum : ∑ j : Fin n, p j = (k : ℝ)) :
    (∑ j : Fin n, lam j * p j) ≤
      ∑ j : Fin n, if (j : ℕ) < k then lam j else 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => (j : ℕ) < k)
  let Sc : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => ¬ (j : ℕ) < k)
  have hsplit : (∑ j : Fin n, lam j * p j) =
      (∑ j ∈ S, lam j * p j) + ∑ j ∈ Sc, lam j * p j := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (f := fun j : Fin n => lam j * p j) (p := fun j : Fin n => (j : ℕ) < k)]
  have hsplitP : (∑ j : Fin n, p j) =
      (∑ j ∈ S, p j) + ∑ j ∈ Sc, p j := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (f := fun j : Fin n => p j) (p := fun j : Fin n => (j : ℕ) < k)]
  have hprefix : (∑ j : Fin n, if (j : ℕ) < k then lam j else 0) =
      ∑ j ∈ S, lam j := by
    rw [← Finset.sum_filter]
  have hcardS : (S.card : ℝ) = (k : ℝ) := by
    exact_mod_cast card_filter_fin_lt hk
  have hA : (∑ j ∈ S, (1 - p j)) =
      (k : ℝ) - ∑ j ∈ S, p j := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcardS]
  have hB : (∑ j ∈ Sc, p j) = (k : ℝ) - ∑ j ∈ S, p j := by
    linarith
  have hAB : (∑ j ∈ S, (1 - p j)) = ∑ j ∈ Sc, p j := hA.trans hB.symm
  have hSrewrite : (∑ j ∈ S, lam j * p j) - ∑ j ∈ S, lam j =
      - ∑ j ∈ S, lam j * (1 - p j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have hdiff : (∑ j : Fin n, lam j * p j) -
      (∑ j : Fin n, if (j : ℕ) < k then lam j else 0) =
      - (∑ j ∈ S, lam j * (1 - p j)) + ∑ j ∈ Sc, lam j * p j := by
    rw [hsplit, hprefix]
    calc
      (∑ j ∈ S, lam j * p j) + (∑ j ∈ Sc, lam j * p j) - ∑ j ∈ S, lam j =
          ((∑ j ∈ S, lam j * p j) - ∑ j ∈ S, lam j) +
            ∑ j ∈ Sc, lam j * p j := by ring
      _ = - (∑ j ∈ S, lam j * (1 - p j)) + ∑ j ∈ Sc, lam j * p j := by
        rw [hSrewrite]
  by_cases hk0 : k = 0
  · subst k
    have hpzero : ∀ j : Fin n, p j = 0 := by
      intro j
      have hsingle : p j ≤ ∑ i : Fin n, p i :=
        Finset.single_le_sum (fun i _ => hp0 i) (Finset.mem_univ j)
      have hsum0 : ∑ i : Fin n, p i = 0 := by simpa using hpsum
      have : p j ≤ 0 := by linarith
      exact le_antisymm this (hp0 j)
    have hleft : (∑ j : Fin n, lam j * p j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [hpzero j]
    have hright : (∑ j : Fin n, if (j : ℕ) < 0 then lam j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp
    rw [hleft, hright]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    by_cases hkn : k = n
    · have hAll : S = Finset.univ := by
        ext j
        simp [S, hkn]
      have hsumP : (∑ j ∈ S, p j) = (n : ℝ) := by
        rw [hAll]
        simpa [hkn] using hpsum
      have hcardSn : (S.card : ℝ) = (n : ℝ) := by
        simpa [hkn] using hcardS
      have hA0 : (∑ j ∈ S, (1 - p j)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          hcardSn, hsumP]
        simp
      have hB0 : (∑ j ∈ Sc, p j) = 0 := by linarith [hAB, hA0]
      have hSc0 : ∀ j ∈ Sc, p j = 0 := by
        intro j hj
        have hsingle : p j ≤ ∑ i ∈ Sc, p i :=
          Finset.single_le_sum (fun i _ => hp0 i) hj
        have hpj0 : p j ≤ 0 := hsingle.trans_eq hB0
        exact le_antisymm hpj0 (hp0 j)
      have hlamA0 : (∑ j ∈ S, lam j * (1 - p j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hsingle : 1 - p j ≤ ∑ i ∈ S, (1 - p i) :=
          Finset.single_le_sum (fun i _ => sub_nonneg.mpr (hp1 i)) hj
        have hle0 : 1 - p j ≤ 0 := hsingle.trans_eq hA0
        have hzero : 1 - p j = 0 := le_antisymm hle0 (sub_nonneg.mpr (hp1 j))
        simp [hzero]
      have hdiffle : (∑ j : Fin n, lam j * p j) -
          (∑ j : Fin n, if (j : ℕ) < k then lam j else 0) ≤ 0 := by
        rw [hdiff, hlamA0]
        have hz : (∑ j ∈ Sc, lam j * p j) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          simp [hSc0 j hj]
        rw [hz]
        simp
      exact sub_nonpos.mp hdiffle
    · have hklt : k < n := lt_of_le_of_ne hk hkn
      let jlo : Fin n := ⟨k - 1, by omega⟩
      let jhi : Fin n := ⟨k, hklt⟩
      have hlo_le : ∀ j ∈ S, lam jlo ≤ lam j := by
        intro j hj
        have hjlt : (j : ℕ) < k := (Finset.mem_filter.mp hj).2
        have hle : j ≤ jlo := by
          show (j : ℕ) ≤ k - 1
          omega
        exact hlam hle
      have hhi_ge : ∀ j ∈ Sc, lam j ≤ lam jhi := by
        intro j hj
        have hjn : ¬ (j : ℕ) < k := (Finset.mem_filter.mp hj).2
        have hle : jhi ≤ j := by
          show k ≤ (j : ℕ)
          omega
        exact hlam hle
      have hSA : lam jlo * (∑ j ∈ S, (1 - p j)) ≤
          ∑ j ∈ S, lam j * (1 - p j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro j hj
        exact mul_le_mul_of_nonneg_right (hlo_le j hj) (sub_nonneg.mpr (hp1 j))
      have hSB : (∑ j ∈ Sc, lam j * p j) ≤ lam jhi * (∑ j ∈ Sc, p j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro j hj
        exact mul_le_mul_of_nonneg_right (hhi_ge j hj) (hp0 j)
      have hlo_ge_hi : lam jhi ≤ lam jlo := by
        apply hlam
        show jlo ≤ jhi
        show k - 1 ≤ k
        omega
      have hle : (∑ j : Fin n, lam j * p j) -
          (∑ j : Fin n, if (j : ℕ) < k then lam j else 0) ≤ 0 := by
        rw [hdiff]
        have hSA' : lam jlo * (∑ j ∈ Sc, p j) ≤
            ∑ j ∈ S, lam j * (1 - p j) := by
          calc
            lam jlo * (∑ j ∈ Sc, p j) = lam jlo * (∑ j ∈ S, (1 - p j)) := by
              rw [← hAB]
            _ ≤ _ := hSA
        have hScP0 : 0 ≤ ∑ j ∈ Sc, p j := Finset.sum_nonneg (fun j _ => hp0 j)
        have hmult : lam jhi * (∑ j ∈ Sc, p j) ≤ lam jlo * (∑ j ∈ Sc, p j) :=
          mul_le_mul_of_nonneg_right hlo_ge_hi hScP0
        linarith [hSA', hSB, hmult]
      exact sub_nonpos.mp hle


/-! ## Spectral variational formula and concavity -/

/-- Sum of the `k` largest eigenvalues of a symmetric linear map. -/
def symTopSum {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (k : ℕ) : ℝ :=
  ∑ j : Fin (Module.finrank ℂ E),
    if (j : ℕ) < k then hT.eigenvalues rfl j else 0

theorem orthonormal_sum_reInner_le_symTopSum {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E}
    (hT : T.IsSymmetric) {k : ℕ} (hk : k ≤ Module.finrank ℂ E)
    (v : Fin k → E) (hv : Orthonormal ℂ v) :
    (∑ i : Fin k, (inner ℂ (v i) (T (v i))).re) ≤ symTopSum hT k := by
  classical
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℂ E = Module.finrank ℂ E)
  let lam : Fin (Module.finrank ℂ E) → ℝ := fun j => hT.eigenvalues rfl j
  let c : Fin k → Fin (Module.finrank ℂ E) → ℂ := fun i j => b.repr (v i) j
  let p : Fin (Module.finrank ℂ E) → ℝ := fun j => ∑ i : Fin k, Complex.normSq (c i j)
  have hTapply : ∀ j : Fin (Module.finrank ℂ E), T (b j) = (lam j : ℂ) • b j := by
    intro j
    exact hT.apply_eigenvectorBasis (rfl : Module.finrank ℂ E = Module.finrank ℂ E) j
  have hexpand : ∀ i : Fin k, v i = ∑ j, c i j • b j := by
    intro i
    simpa [c] using (b.sum_repr (v i)).symm
  have hquad : ∀ i : Fin k, (inner ℂ (v i) (T (v i))).re =
      ∑ j, lam j * Complex.normSq (c i j) := by
    intro i
    have hTv : T (v i) = ∑ j, (c i j * (lam j : ℂ)) • b j := by
      rw [hexpand i]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [hTapply j, smul_smul]
    have hinner : inner ℂ (v i) (T (v i)) =
        ∑ j, conj (c i j) * (c i j * (lam j : ℂ)) := by
      rw [hTv, hexpand i]
      exact b.orthonormal.inner_sum (c i) (fun j => c i j * (lam j : ℂ)) Finset.univ
    rw [hinner]
    have hreal_sum : Complex.re (∑ j : Fin (Module.finrank ℂ E),
        conj (c i j) * (c i j * (lam j : ℂ))) =
        ∑ j : Fin (Module.finrank ℂ E),
          Complex.re (conj (c i j) * (c i j * (lam j : ℂ))) := by
      simp
    rw [hreal_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hterm : conj (c i j) * (c i j * (lam j : ℂ)) =
        ((lam j * Complex.normSq (c i j) : ℝ) : ℂ) := by
      have h1 : conj (c i j) * c i j = ((Complex.normSq (c i j) : ℝ) : ℂ) :=
        (show ((Complex.normSq (c i j) : ℝ) : ℂ) = conj (c i j) * c i j from
          Complex.normSq_eq_conj_mul_self).symm
      calc
        conj (c i j) * (c i j * (lam j : ℂ)) =
            (conj (c i j) * c i j) * (lam j : ℂ) := by ring
        _ = ((Complex.normSq (c i j) : ℝ) : ℂ) * ((lam j : ℝ) : ℂ) := by
          rw [h1]
        _ = ((lam j * Complex.normSq (c i j) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          ring
    rw [hterm, Complex.ofReal_re]
  have hp0 : ∀ j, 0 ≤ p j := by
    intro j
    exact Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (c i j))
  have hp1 : ∀ j, p j ≤ 1 := by
    intro j
    have hbessel := hv.sum_inner_products_le (x := b j) (s := Finset.univ)
    have hbj : ‖b j‖ = 1 := b.norm_eq_one j
    rw [hbj, one_pow] at hbessel
    have hterm : ∀ i : Fin k, Complex.normSq (c i j) = ‖inner ℂ (v i) (b j)‖ ^ 2 := by
      intro i
      rw [Complex.normSq_eq_norm_sq]
      congr 1
      have hc : c i j = inner ℂ (b j) (v i) := by
        simp [c, OrthonormalBasis.repr_apply_apply]
      rw [hc, ← inner_conj_symm (b j) (v i), Complex.norm_conj]
    simp only [p]
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    exact hbessel
  have hpsum : ∑ j : Fin (Module.finrank ℂ E), p j = (k : ℝ) := by
    simp only [p]
    rw [Finset.sum_comm]
    have hrow : ∀ i : Fin k,
        (∑ j : Fin (Module.finrank ℂ E), Complex.normSq (c i j)) = 1 := by
      intro i
      have h := b.sum_sq_norm_inner_right (v i)
      have hvi : ‖v i‖ = 1 := hv.norm_eq_one i
      rw [hvi, one_pow] at h
      have hterm : ∀ j : Fin (Module.finrank ℂ E),
          Complex.normSq (c i j) = ‖inner ℂ (b j) (v i)‖ ^ 2 := by
        intro j
        rw [Complex.normSq_eq_norm_sq]
        congr 1
        simp [c, OrthonormalBasis.repr_apply_apply]
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      exact h
    rw [Finset.sum_congr rfl (fun i _ => hrow i)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have htotal : (∑ i : Fin k, (inner ℂ (v i) (T (v i))).re) =
      ∑ j : Fin (Module.finrank ℂ E), lam j * p j := by
    simp_rw [hquad]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.mul_sum]
  rw [htotal]
  have hanti : Antitone lam := by
    simpa [lam] using
      hT.eigenvalues_antitone (rfl : Module.finrank ℂ E = Module.finrank ℂ E)
  have h := sum_mul_le_top_of_antitone hk hanti hp0 hp1 hpsum
  simpa [symTopSum, lam] using h

theorem exists_orthonormal_reInner_eq_symTopSum {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E}
    (hT : T.IsSymmetric) {k : ℕ} (hk : k ≤ Module.finrank ℂ E) :
    ∃ v : Fin k → E, Orthonormal ℂ v ∧
      (∑ i : Fin k, (inner ℂ (v i) (T (v i))).re) = symTopSum hT k := by
  classical
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℂ E = Module.finrank ℂ E)
  let f : Fin k → Fin (Module.finrank ℂ E) := fun i =>
    ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  let v : Fin k → E := fun i => b (f i)
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun x : Fin (Module.finrank ℂ E) => x.val) hij
  have hv : Orthonormal ℂ v := b.orthonormal.comp f hf
  refine ⟨v, hv, ?_⟩
  have hterm : ∀ i : Fin k,
      (inner ℂ (v i) (T (v i))).re = hT.eigenvalues rfl (f i) := by
    intro i
    have hTb : T (b (f i)) = (hT.eigenvalues rfl (f i) : ℂ) • b (f i) :=
      hT.apply_eigenvectorBasis (rfl : Module.finrank ℂ E = Module.finrank ℂ E) (f i)
    have hinner : inner ℂ (b (f i)) (T (b (f i))) =
        (hT.eigenvalues rfl (f i) : ℂ) := by
      rw [hTb, inner_smul_right, b.inner_eq_one]
      simp
    change (inner ℂ (b (f i)) (T (b (f i)))).re = hT.eigenvalues rfl (f i)
    rw [hinner, Complex.ofReal_re]
  simp_rw [hterm]
  unfold symTopSum
  let S : Finset (Fin (Module.finrank ℂ E)) :=
    Finset.univ.filter (fun j : Fin (Module.finrank ℂ E) => (j : ℕ) < k)
  have hprefix : (∑ j : Fin (Module.finrank ℂ E),
      if (j : ℕ) < k then hT.eigenvalues rfl j else 0) =
      ∑ j ∈ S, hT.eigenvalues rfl j := by
    rw [← Finset.sum_filter]
  rw [hprefix]
  have hS : S = Finset.univ.image f := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [hS]
  have hsumimg : (∑ j ∈ Finset.univ.image f, hT.eigenvalues rfl j) =
      ∑ i : Fin k, hT.eigenvalues rfl (f i) := by
    rw [Finset.sum_image]
    intro i _ j _ hij
    exact hf hij
  rw [hsumimg]


lemma sum_ite_eq_of_fn_eq {m n : ℕ} {f : Fin m → ℝ} {g : Fin n → ℝ}
    (h : List.ofFn f = List.ofFn g) (k : ℕ) :
    (∑ i : Fin n, if (i : ℕ) < k then g i else 0) =
      ∑ j : Fin m, if (j : ℕ) < k then f j else 0 := by
  have hsigma := List.ofFn_inj'.mp h
  obtain ⟨hmn, hheq⟩ := Sigma.mk.inj_iff.mp hsigma
  cases hmn
  have hfg : f = g := eq_of_heq hheq
  rw [← hfg]

lemma stateEigenPrefix_eq_symTopSum {ι : Type u} [Fintype ι] [DecidableEq ι]
    (ρ : State ι) (k : ℕ) :
    stateEigenPrefix ρ k =
      symTopSum (Matrix.isSymmetric_toEuclideanLin_iff.mpr ρ.pos.isHermitian) k := by
  let hT : (ρ.matrix.toEuclideanLin).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr ρ.pos.isHermitian
  change eigenPrefix ρ.pos.isHermitian k = symTopSum hT k
  unfold eigenPrefix symTopSum
  have hlist : List.ofFn (hT.eigenvalues (rfl : Module.finrank ℂ (EuclideanSpace ℂ ι) =
        Module.finrank ℂ (EuclideanSpace ℂ ι))) =
      List.ofFn (hT.eigenvalues finrank_euclideanSpace) := by
    rw [← hT.sort_roots_charpoly_eq_eigenvalues (rfl :
        Module.finrank ℂ (EuclideanSpace ℂ ι) =
          Module.finrank ℂ (EuclideanSpace ℂ ι)),
      ← hT.sort_roots_charpoly_eq_eigenvalues finrank_euclideanSpace]
  have hsum := sum_ite_eq_of_fn_eq hlist k
  simpa [Matrix.IsHermitian.eigenvalues₀, hT] using hsum

lemma stateEigenPrefix_average_le {ι : Type u} [Fintype ι] [DecidableEq ι]
    {R : Type w} [Fintype R]
    (w : R → ℝ) (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1)
    (ρ : R → State ι) (ρbar : State ι)
    (havg : ρbar.matrix = ∑ r, w r • (ρ r).matrix)
    (k : ℕ) :
    stateEigenPrefix ρbar k ≤ ∑ r, w r * stateEigenPrefix (ρ r) k := by
  classical
  by_cases hk : k ≤ Fintype.card ι
  · have hkFin : k ≤ Module.finrank ℂ (EuclideanSpace ℂ ι) := by
      simpa [finrank_euclideanSpace] using hk
    let Tbar := ρbar.matrix.toEuclideanLin
    let hTbar : Tbar.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr ρbar.pos.isHermitian
    obtain ⟨v, hv, hveq⟩ := exists_orthonormal_reInner_eq_symTopSum hTbar hkFin
    rw [stateEigenPrefix_eq_symTopSum, ← hveq]
    have hlin : ∀ i : Fin k,
        (inner ℂ (v i) (Tbar (v i))).re =
          ∑ r : R, w r *
            (inner ℂ (v i) (((ρ r).matrix.toEuclideanLin) (v i))).re := by
      intro i
      have hmat : Tbar (v i) =
          ∑ r : R, w r • (((ρ r).matrix.toEuclideanLin) (v i)) := by
        dsimp [Tbar]
        rw [havg]
        simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [hmat]
      simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      simp only [inner_sum, inner_smul_right]
      have hre_sum : Complex.re (∑ r : R, ((w r : ℝ) : ℂ) *
          inner ℂ (v i) (((ρ r).matrix.toEuclideanLin) (v i))) =
          ∑ r : R, Complex.re (((w r : ℝ) : ℂ) *
            inner ℂ (v i) (((ρ r).matrix.toEuclideanLin) (v i))) := by
        simp
      calc
        (∑ r : R, ((w r : ℝ) : ℂ) *
            inner ℂ (v i) (((ρ r).matrix.toEuclideanLin) (v i))).re =
            ∑ r : R, (((w r : ℝ) : ℂ) *
              inner ℂ (v i) (((ρ r).matrix.toEuclideanLin) (v i))).re := hre_sum
        _ = ∑ r : R, w r *
              (inner ℂ (v i) (((ρ r).matrix.toEuclideanLin) (v i))).re := by
          refine Finset.sum_congr rfl ?_
          intro r _
          rw [Complex.mul_re]
          simp
    calc
      (∑ i : Fin k, (inner ℂ (v i) (Tbar (v i))).re) =
          ∑ i : Fin k, ∑ r : R, w r *
            (inner ℂ (v i) (((ρ r).matrix.toEuclideanLin) (v i))).re := by
        exact Finset.sum_congr rfl (fun i _ => hlin i)
      _ = ∑ r : R, w r *
            (∑ i : Fin k,
              (inner ℂ (v i) (((ρ r).matrix.toEuclideanLin) (v i))).re) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro r _
        rw [Finset.mul_sum]
      _ ≤ ∑ r : R, w r * stateEigenPrefix (ρ r) k := by
        refine Finset.sum_le_sum ?_
        intro r _
        refine mul_le_mul_of_nonneg_left ?_ (hw0 r)
        rw [stateEigenPrefix_eq_symTopSum]
        exact orthonormal_sum_reInner_le_symTopSum _ hkFin v hv
  · have hk' : Fintype.card ι ≤ k := le_of_not_ge hk
    have hbar : stateEigenPrefix ρbar k = 1 := eigenPrefix_eq_one_of_state ρbar hk'
    have hrhs : ∀ r : R, stateEigenPrefix (ρ r) k = 1 :=
      fun r => eigenPrefix_eq_one_of_state (ρ r) hk'
    rw [hbar]
    simp [hrhs, hw1]


lemma charpoly_roots_map_re_eq_ofFn_eigenvalues₀ {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.charpoly.roots.map Complex.re =
      ((List.ofFn hA.eigenvalues₀ : List ℝ) : Multiset ℝ) := by
  rw [hA.roots_charpoly_eq_eigenvalues₀]
  simp [Function.comp_def, Fin.univ_val_map]

lemma nsmul_singleton_eq_replicate (n : ℕ) (a : ℝ) :
    n • ({a} : Multiset ℝ) = Multiset.replicate n a := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [succ_nsmul, ih, Multiset.replicate_succ, add_comm, Multiset.singleton_add]

lemma sum_take_ofFn_append_replicate {m n k : ℕ} (f : Fin m → ℝ) :
    ((List.ofFn f ++ List.replicate n (0 : ℝ)).take k).sum =
      ∑ i : Fin m, if (i : ℕ) < k then f i else 0 := by
  by_cases hk : k ≤ m
  · rw [List.take_append_of_le_length (by simpa using hk)]
    rw [List.sum_take_ofFn]
    rw [← Finset.sum_filter]
  · have hk' : m ≤ k := le_of_not_ge hk
    have htake : (List.ofFn f ++ List.replicate n (0 : ℝ)).take k =
        List.ofFn f ++ (List.replicate n (0 : ℝ)).take (k - m) := by
      rw [List.take_append]
      simp [List.length_ofFn, hk']
    rw [htake, List.sum_append, List.sum_ofFn]
    have hzero : ((List.replicate n (0 : ℝ)).take (k - m)).sum = 0 := by
      simp
    rw [hzero, add_zero]
    have hif : (∑ i : Fin m, if (i : ℕ) < k then f i else 0) = ∑ i : Fin m, f i := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [ite_eq_left (lt_of_lt_of_le i.isLt hk')]
    rw [hif]

lemma sortedGE_replicate_zero (n : ℕ) :
    (List.replicate n (0 : ℝ)).SortedGE := by
  rw [List.sortedGE_iff_pairwise]
  exact List.pairwise_replicate.mpr (Or.inr (show (0 : ℝ) ≥ 0 from le_rfl))

lemma eigenPrefix_eq_of_charpoly_mul_X {ι : Type v} {κ : Type w}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hchar : (Polynomial.X : Polynomial ℂ) ^ Fintype.card κ * A.charpoly =
             (Polynomial.X : Polynomial ℂ) ^ Fintype.card ι * B.charpoly) :
    ∀ k : ℕ, eigenPrefix hA.isHermitian k = eigenPrefix hB.isHermitian k := by
  classical
  let m := Fintype.card ι
  let n := Fintype.card κ
  let LA : List ℝ :=
    List.ofFn hA.isHermitian.eigenvalues₀ ++ List.replicate n 0
  let LB : List ℝ :=
    List.ofFn hB.isHermitian.eigenvalues₀ ++ List.replicate m 0
  have hLA_sorted : LA.SortedGE := by
    dsimp [LA]
    rw [List.sortedGE_append]
    refine ⟨hA.isHermitian.eigenvalues₀_antitone.sortedGE_ofFn,
      sortedGE_replicate_zero n, ?_⟩
    intro a ha b hb
    have hb0 : b = 0 := List.eq_of_mem_replicate hb
    subst hb0
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact eigenvalues₀_nonneg_of_posSemidef hA i
  have hLB_sorted : LB.SortedGE := by
    dsimp [LB]
    rw [List.sortedGE_append]
    refine ⟨hB.isHermitian.eigenvalues₀_antitone.sortedGE_ofFn,
      sortedGE_replicate_zero m, ?_⟩
    intro a ha b hb
    have hb0 : b = 0 := List.eq_of_mem_replicate hb
    subst hb0
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact eigenvalues₀_nonneg_of_posSemidef hB i
  have hlist : LA = LB := by
    have hAne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
    have hBne : B.charpoly ≠ 0 := (Matrix.charpoly_monic B).ne_zero
    have hXne : ((Polynomial.X : Polynomial ℂ) ^ n) ≠ 0 := by simp
    have hYmne : ((Polynomial.X : Polynomial ℂ) ^ m) ≠ 0 := by simp
    have hroots := congrArg Polynomial.roots hchar
    rw [Polynomial.roots_mul (mul_ne_zero hXne hAne),
      Polynomial.roots_mul (mul_ne_zero hYmne hBne),
      Polynomial.roots_X_pow, Polynomial.roots_X_pow] at hroots
    have hmap := congrArg (fun s : Multiset ℂ => s.map Complex.re) hroots
    simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton,
      Complex.zero_re] at hmap
    -- hmap has nsmul singletons; convert to replicate
    rw [nsmul_singleton_eq_replicate n (0 : ℝ),
      nsmul_singleton_eq_replicate m (0 : ℝ)] at hmap
    have hmapA := charpoly_roots_map_re_eq_ofFn_eigenvalues₀ hA.isHermitian
    have hmapB := charpoly_roots_map_re_eq_ofFn_eigenvalues₀ hB.isHermitian
    have hmsA : (LA : Multiset ℝ) =
        Multiset.replicate n 0 + A.charpoly.roots.map Complex.re := by
      dsimp [LA]
      rw [← Multiset.coe_add, Multiset.coe_replicate, hmapA, add_comm]
    have hmsB : (LB : Multiset ℝ) =
        Multiset.replicate m 0 + B.charpoly.roots.map Complex.re := by
      dsimp [LB]
      rw [← Multiset.coe_add, Multiset.coe_replicate, hmapB, add_comm]
    have hperm : List.Perm LA LB := by
      apply Multiset.coe_eq_coe.mp
      rw [hmsA, hmsB]
      exact hmap
    exact List.Perm.eq_of_sortedGE hLA_sorted hLB_sorted hperm
  have hLALB : LA = LB := hlist
  intro k
  have hsum := congrArg (fun l : List ℝ => (l.take k).sum) hLALB
  rw [sum_take_ofFn_append_replicate] at hsum
  rw [sum_take_ofFn_append_replicate] at hsum
  exact hsum


lemma marginalB_matrix_eq_amplitudeMatrix_mul_conjTranspose {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : PureVector (Prod a b)) :
    ψ.state.marginalB.matrix =
      ψ.amplitudeMatrix * Matrix.conjTranspose ψ.amplitudeMatrix := by
  change partialTraceA (a := a) (b := b) (rankOneMatrix ψ.amp) =
    ψ.amplitudeMatrix * Matrix.conjTranspose ψ.amplitudeMatrix
  exact PureVector.partialTraceA_rankOneMatrix_eq_amplitudeMatrix_mul_conjTranspose ψ

lemma marginalA_matrix_eq_transpose_mul {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : PureVector (Prod a b)) :
    ψ.state.marginalA.matrix =
      Matrix.transpose ψ.amplitudeMatrix *
        Matrix.conjTranspose (Matrix.transpose ψ.amplitudeMatrix) := by
  change partialTraceB (a := a) (b := b) (rankOneMatrix ψ.amp) = _
  ext i j
  simp [PureVector.amplitudeMatrix, partialTraceB, rankOneMatrix_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]

lemma stateEigenPrefix_marginalA_eq_marginalB {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : PureVector (Prod a b)) (k : ℕ) :
    stateEigenPrefix ψ.state.marginalA k =
      stateEigenPrefix ψ.state.marginalB k := by
  let A := ψ.amplitudeMatrix
  let AT : Matrix a b ℂ := Matrix.transpose A
  have hB : ψ.state.marginalB.matrix = A * Matrix.conjTranspose A :=
    marginalB_matrix_eq_amplitudeMatrix_mul_conjTranspose ψ
  have hA : ψ.state.marginalA.matrix =
      AT * Matrix.conjTranspose AT := by
    simpa [A, AT] using marginalA_matrix_eq_transpose_mul ψ
  have hCross : Matrix.conjTranspose AT * AT =
      Matrix.transpose (A * Matrix.conjTranspose A) := by
    ext i j
    simp [A, AT, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      mul_comm]
  have hchar : (Polynomial.X : Polynomial ℂ) ^ Fintype.card b *
        ψ.state.marginalA.matrix.charpoly =
      (Polynomial.X : Polynomial ℂ) ^ Fintype.card a *
        ψ.state.marginalB.matrix.charpoly := by
    rw [hA, hB]
    have hcomm := Matrix.charpoly_mul_comm' (A := AT) (B := Matrix.conjTranspose AT)
    rw [hCross, Matrix.charpoly_transpose] at hcomm
    simpa [A, AT, Matrix.mul_assoc] using hcomm
  exact eigenPrefix_eq_of_charpoly_mul_X ψ.state.marginalA.pos ψ.state.marginalB.pos
    hchar k

lemma marginalB_reindex_prodComm {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : PureVector (Prod a b)) :
    (ψ.reindex (Equiv.prodComm a b)).state.marginalB = ψ.state.marginalA := by
  apply State.ext
  ext i j
  simp [State.marginalB, State.marginalA,
    partialTraceA, partialTraceB, PureVector.state, rankOneMatrix_apply]

lemma schmidtPrefix_reindex_prodComm {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : PureVector (Prod a b)) (k : ℕ) :
    schmidtPrefix (ψ.reindex (Equiv.prodComm a b)) k = schmidtPrefix ψ k := by
  rw [schmidtPrefix_eq_stateEigenPrefix, schmidtPrefix_eq_stateEigenPrefix,
    marginalB_reindex_prodComm]
  exact stateEigenPrefix_marginalA_eq_marginalB ψ k

lemma schmidtMajorizedBy_iff_majorizes_padded {a : Type u} {b : Type v}
    {c : Type w} {d : Type x}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (ψ : PureVector (Prod a b)) (φ : PureVector (Prod c d))
    {N : ℕ} (hNb : Fintype.card b ≤ N) (hNd : Fintype.card d ≤ N) :
    SchmidtMajorizedBy ψ φ ↔
      QIT.Majorizes (fun i : Fin N => schmidtProb φ i.val)
        (fun i : Fin N => schmidtProb ψ i.val) := by
  let xψ : Fin N → ℝ := fun i => schmidtProb ψ i.val
  let xφ : Fin N → ℝ := fun i => schmidtProb φ i.val
  have hψanti : Antitone xψ := by
    intro i j hij
    exact schmidtProb_antitone ψ hij
  have hφanti : Antitone xφ := by
    intro i j hij
    exact schmidtProb_antitone φ hij
  have hψprefix : ∀ k, QIT.descPrefixSum xψ k = schmidtPrefix ψ k := by
    intro k
    rw [descPrefixSum_eq_vecPrefix_fin hψanti k]
    exact (schmidtPrefix_eq_sum_schmidtProbVec ψ N k hNb).symm
  have hφprefix : ∀ k, QIT.descPrefixSum xφ k = schmidtPrefix φ k := by
    intro k
    rw [descPrefixSum_eq_vecPrefix_fin hφanti k]
    exact (schmidtPrefix_eq_sum_schmidtProbVec φ N k hNd).symm
  have hψtotal : QIT.descTotalSum xψ = 1 := by
    rw [descTotalSum_eq_sum_fin hψanti]
    have h2 : (∑ i : Fin N, if (i : ℕ) < N then schmidtProb ψ i else 0) =
        ∑ i : Fin N, xψ i := by
      refine Finset.sum_congr rfl ?_
      intro i _
      simp [xψ]
    rw [← h2, ← schmidtPrefix_eq_sum_schmidtProbVec ψ N N hNb]
    exact schmidtPrefix_eq_one_of_card_le ψ hNb
  have hφtotal : QIT.descTotalSum xφ = 1 := by
    rw [descTotalSum_eq_sum_fin hφanti]
    have h2 : (∑ i : Fin N, if (i : ℕ) < N then schmidtProb φ i else 0) =
        ∑ i : Fin N, xφ i := by
      refine Finset.sum_congr rfl ?_
      intro i _
      simp [xφ]
    rw [← h2, ← schmidtPrefix_eq_sum_schmidtProbVec φ N N hNd]
    exact schmidtPrefix_eq_one_of_card_le φ hNd
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro k
      rw [hψprefix k, hφprefix k]
      exact h k
    · rw [hψtotal, hφtotal]
  · intro h k
    have hk := h.1 k
    rwa [hψprefix k, hφprefix k] at hk


/-! ## Average Schmidt prefixes under a local instrument -/

/-- Average `k`-prefix of Schmidt probabilities over the refined branches of a
finite instrument acting on the first party. -/
def instrumentAveragePrefix {A : Type u} {A' : Type v} {B : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype R]
    (M : FiniteInstrument A A' R) (ψ : PureVector (Prod A B)) (k : ℕ) : ℝ :=
  ∑ i : M.positiveSupport ψ,
    (M.branchWeight ψ i.1 : ℝ) * schmidtPrefix (M.normalizedBranch ψ i) k

lemma instrumentAveragePrefix_ge {A : Type u} {A' : Type v} {B : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype R]
    (M : FiniteInstrument A A' R) (ψ : PureVector (Prod A B)) (k : ℕ) :
    schmidtPrefix ψ k ≤ instrumentAveragePrefix M ψ k := by
  classical
  let w : M.positiveSupport ψ → ℝ := fun i => (M.branchWeight ψ i.1 : ℝ)
  have hw0 : ∀ i, 0 ≤ w i := fun i => NNReal.coe_nonneg _
  have hw1 : ∑ i, w i = 1 := by
    have h := congrArg (fun r : NNReal => (r : ℝ))
      (M.sum_positiveSupport_branchWeight_eq_one ψ)
    simpa [w] using h
  have havg : ψ.state.marginalB.matrix =
      ∑ i : M.positiveSupport ψ, w i •
        (M.normalizedBranch ψ i).state.marginalB.matrix := by
    have hEq := M.remoteMarginalEnsemble_averageState ψ
    have hmat := congrArg State.matrix hEq
    rw [Ensemble.averageState_matrix] at hmat
    rw [← hmat]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [w, FiniteInstrument.remoteMarginalEnsemble, NNReal.smul_def]
  have h := stateEigenPrefix_average_le (w := w) hw0 hw1
    (ρ := fun i => (M.normalizedBranch ψ i).state.marginalB)
    (ρbar := ψ.state.marginalB) havg k
  have hrewrite :
      (∑ i : M.positiveSupport ψ,
        w i * stateEigenPrefix (M.normalizedBranch ψ i).state.marginalB k) =
      ∑ i : M.positiveSupport ψ,
        w i * schmidtPrefix (M.normalizedBranch ψ i) k := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← schmidtPrefix_eq_stateEigenPrefix]
  rw [hrewrite] at h
  rw [← schmidtPrefix_eq_stateEigenPrefix] at h
  simpa [instrumentAveragePrefix, w] using h

/-- A finite local channel on the first party. -/
def channelAveragePrefix {A : Type u} {A' : Type v} {B : Type w}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B]
    (Φ : Channel A A') (ψ : PureVector (Prod A B)) (k : ℕ) : ℝ :=
  instrumentAveragePrefix (FiniteInstrument.ofChannel Φ) ψ k

lemma channelAveragePrefix_ge {A : Type u} {A' : Type v} {B : Type w}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B]
    (Φ : Channel A A') (ψ : PureVector (Prod A B)) (k : ℕ) :
    schmidtPrefix ψ k ≤ channelAveragePrefix Φ ψ k :=
  instrumentAveragePrefix_ge (FiniteInstrument.ofChannel Φ) ψ k

/-- The normalized branch vector of an instrument acting on the second party,
reindexed back to the original ordering `A × B'`. -/
def bobNormalizedBranch {A : Type u} {B : Type v} {B' : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B))
    (i : M.positiveSupport (ψ.reindex (Equiv.prodComm A B))) : PureVector (Prod A B') :=
  (M.normalizedBranch (ψ.reindex (Equiv.prodComm A B)) i).reindex
    (Equiv.prodComm B' A)

/-- Average `k`-prefix of Schmidt probabilities over the refined branches of a
finite instrument acting on the second party. -/
def bobInstrumentAveragePrefix {A : Type u} {B : Type v} {B' : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B)) (k : ℕ) : ℝ :=
  ∑ i : M.positiveSupport (ψ.reindex (Equiv.prodComm A B)),
    (M.branchWeight (ψ.reindex (Equiv.prodComm A B)) i.1 : ℝ) *
      schmidtPrefix (bobNormalizedBranch M ψ i) k

lemma bobInstrumentAveragePrefix_ge {A : Type u} {B : Type v} {B' : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B)) (k : ℕ) :
    schmidtPrefix ψ k ≤ bobInstrumentAveragePrefix M ψ k := by
  classical
  let ψ' : PureVector (Prod B A) := ψ.reindex (Equiv.prodComm A B)
  have h := instrumentAveragePrefix_ge M ψ' k
  rw [schmidtPrefix_reindex_prodComm ψ k] at h
  have hrewrite : instrumentAveragePrefix M ψ' k = bobInstrumentAveragePrefix M ψ k := by
    unfold instrumentAveragePrefix bobInstrumentAveragePrefix bobNormalizedBranch
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [schmidtPrefix_reindex_prodComm
      (M.normalizedBranch (ψ.reindex (Equiv.prodComm A B)) i) k]
  rwa [hrewrite] at h

/-- A finite local channel on the second party. -/
def bobChannelAveragePrefix {A : Type u} {B : Type v} {B' : Type w}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B']
    (Ψ : Channel B B') (ψ : PureVector (Prod A B)) (k : ℕ) : ℝ :=
  bobInstrumentAveragePrefix (FiniteInstrument.ofChannel Ψ) ψ k

lemma bobChannelAveragePrefix_ge {A : Type u} {B : Type v} {B' : Type w}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B']
    (Ψ : Channel B B') (ψ : PureVector (Prod A B)) (k : ℕ) :
    schmidtPrefix ψ k ≤ bobChannelAveragePrefix Ψ ψ k :=
  bobInstrumentAveragePrefix_ge (FiniteInstrument.ofChannel Ψ) ψ k


lemma state_eq_of_overlapSq_eq_one {ι : Type u} [Fintype ι] [DecidableEq ι]
    {ψ φ : PureVector ι} (h : ψ.overlapSq φ = 1) :
    ψ.state.matrix = φ.state.matrix := by
  let D : CMatrix ι := ψ.state.matrix - φ.state.matrix
  have hDherm : D.IsHermitian := ψ.state.pos.isHermitian.sub φ.state.pos.isHermitian
  have hre := PureVector.state_sub_state_sq_trace_re_eq_two_mul_one_sub_overlapSq ψ φ
  have htr : (D * D).trace.re = 0 := by
    change (((ψ.state.matrix - φ.state.matrix) *
      (ψ.state.matrix - φ.state.matrix)).trace).re = 0
    rw [hre, h]
    ring
  have hDD : Dᴴ * D = D * D := by
    rw [show Dᴴ = D from hDherm.eq]
  have hpos : (Dᴴ * D).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self D
  have hzero : Dᴴ * D = 0 := by
    apply (Matrix.PosSemidef.trace_eq_zero_iff hpos).mp
    apply Complex.ext
    · simpa [hDD] using htr
    · have him := (Matrix.PosSemidef.trace_nonneg hpos).2
      simpa using him.symm
  have hD0 : D = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hzero
  exact sub_eq_zero.mp hD0

lemma re_star_dotProduct_rankOneMatrix_mulVec {ι : Type u} [Fintype ι]
    (x v : ι → ℂ) :
    (star x ⬝ᵥ (rankOneMatrix v *ᵥ x)).re =
      Complex.normSq (star x ⬝ᵥ v) := by
  have hmul : rankOneMatrix v *ᵥ x = fun i => v i * (star v ⬝ᵥ x) := by
    funext i
    calc
      (rankOneMatrix v *ᵥ x) i = ∑ j, v i * star (v j) * x j := by
        simp [rankOneMatrix_apply, Matrix.mulVec, dotProduct, mul_assoc]
      _ = v i * ∑ j, star (v j) * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [mul_assoc]
      _ = v i * (star v ⬝ᵥ x) := by simp [dotProduct]
  rw [hmul]
  have hdot : (star x ⬝ᵥ fun i => v i * (star v ⬝ᵥ x)) =
      (star x ⬝ᵥ v) * (star v ⬝ᵥ x) := by
    calc
      (star x ⬝ᵥ fun i => v i * (star v ⬝ᵥ x))
          = ∑ i, (star x i * v i) * (star v ⬝ᵥ x) := by
            simp only [dotProduct]
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [mul_assoc]
      _ = (∑ i, star x i * v i) * (star v ⬝ᵥ x) := by rw [Finset.sum_mul]
      _ = (star x ⬝ᵥ v) * (star v ⬝ᵥ x) := by simp [dotProduct]
  rw [hdot]
  have hconj : (star v ⬝ᵥ x) = star (star x ⬝ᵥ v) := by
    simp [dotProduct, star_sum, mul_comm]
  rw [hconj]
  have hnorm : ((star x ⬝ᵥ v) * star (star x ⬝ᵥ v)) =
      ((Complex.normSq (star x ⬝ᵥ v) : ℝ) : ℂ) := by
    rw [mul_comm]
    exact (show ((Complex.normSq (star x ⬝ᵥ v) : ℝ) : ℂ) =
      star (star x ⬝ᵥ v) * (star x ⬝ᵥ v) from
        Complex.normSq_eq_conj_mul_self).symm
  rw [hnorm, Complex.ofReal_re]

lemma pureVector_state_eq_of_sum_smul_state_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    {R : Type v} [Fintype R] (p : R → ℝ) (hp0 : ∀ r, 0 ≤ p r)
    (hp1 : ∑ r, p r = 1) (ψ : R → PureVector ι) (φ : PureVector ι)
    (havg : ∑ r, p r • (ψ r).state.matrix = φ.state.matrix)
    (r0 : R) (hpr0 : 0 < p r0) :
    (ψ r0).state.matrix = φ.state.matrix := by
  classical
  let x : ι → ℂ := φ.amp
  have hxnorm : star x ⬝ᵥ x = 1 := by
    have htr := φ.trace_rankOne_eq_one
    rw [rankOneMatrix_trace] at htr
    simpa [dotProduct, x, mul_comm] using htr
  have hlin : (∑ r, p r • (ψ r).state.matrix) *ᵥ x =
      ∑ r, p r • ((ψ r).state.matrix *ᵥ x) := by
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [Matrix.smul_mulVec]
  have hquad : (star x ⬝ᵥ
      ((∑ r, p r • (ψ r).state.matrix) *ᵥ x)).re =
      ∑ r, p r * φ.overlapSq (ψ r) := by
    rw [hlin]
    have hdot : (star x ⬝ᵥ ∑ r, p r • ((ψ r).state.matrix *ᵥ x)) =
        ∑ r, p r • (star x ⬝ᵥ ((ψ r).state.matrix *ᵥ x)) := by
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [dotProduct_smul]
    rw [hdot]
    simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    have hreal : Complex.re (∑ r : R, ((p r : ℝ) : ℂ) *
          (star x ⬝ᵥ ((ψ r).state.matrix *ᵥ x))) =
        ∑ r : R, Complex.re (((p r : ℝ) : ℂ) *
          (star x ⬝ᵥ ((ψ r).state.matrix *ᵥ x))) := by
      simp
    have hsumreal : Complex.re (∑ r : R, ((p r : ℝ) : ℂ) *
          (star x ⬝ᵥ ((ψ r).state.matrix *ᵥ x))) =
        ∑ r : R, p r * φ.overlapSq (ψ r) := by
      rw [hreal]
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [Complex.mul_re]
      have hterm : (star x ⬝ᵥ ((ψ r).state.matrix *ᵥ x)).re =
          φ.overlapSq (ψ r) := by
        rw [PureVector.state_matrix, re_star_dotProduct_rankOneMatrix_mulVec]
        simp [x, PureVector.overlapSq_eq_normSq, PureVector.overlap, dotProduct]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hterm]
    exact hsumreal
  have hR : (star x ⬝ᵥ
      (((∑ r, p r • (ψ r).state.matrix) *ᵥ x))).re = 1 := by
    rw [havg, PureVector.state_matrix, re_star_dotProduct_rankOneMatrix_mulVec]
    have hxx : star x ⬝ᵥ φ.amp = 1 := by simpa [x] using hxnorm
    rw [hxx, Complex.normSq_one]
  have hsumEq : (∑ r, p r * φ.overlapSq (ψ r)) = 1 := by
    rw [← hquad, hR]
  have hnonneg : ∀ r, 0 ≤ p r * (1 - φ.overlapSq (ψ r)) := by
    intro r
    exact mul_nonneg (hp0 r)
      (PureVector.one_sub_overlapSq_nonneg φ (ψ r))
  have hzero : (∑ r, p r * (1 - φ.overlapSq (ψ r))) = 0 := by
    have hdist : (∑ r, p r * (1 - φ.overlapSq (ψ r))) =
        (∑ r, p r) - ∑ r, p r * φ.overlapSq (ψ r) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro r _
      ring
    rw [hdist, hp1, hsumEq]
    ring
  have hterm0 : p r0 * (1 - φ.overlapSq (ψ r0)) = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun r _ => hnonneg r)).mp hzero r0 (Finset.mem_univ r0)
    exact h
  have hover1 : φ.overlapSq (ψ r0) = 1 := by
    have h1 : 1 - φ.overlapSq (ψ r0) = 0 := by
      rcases mul_eq_zero.mp hterm0 with hpz | hz
      · linarith
      · exact hz
    linarith
  apply state_eq_of_overlapSq_eq_one
  rw [PureVector.overlapSq_comm]
  exact hover1


private lemma complex_smul_matrix_eq_real_smul {ι : Type u} [Fintype ι]
    (c : ℝ) (M : CMatrix ι) : (c : ℂ) • M = c • M := by
  ext x y
  simp [Complex.real_smul]

/-- If a convex combination of density matrices is a pure state, then every
density matrix with positive weight equals that pure state. -/
lemma state_matrix_eq_of_sum_smul_eq_pure {ι : Type u} [Fintype ι] [DecidableEq ι]
    {R : Type v} [Fintype R] (p : R → ℝ) (hp0 : ∀ r, 0 ≤ p r)
    (hp1 : ∑ r, p r = 1) (ρ : R → State ι) (φ : PureVector ι)
    (havg : ∑ r, p r • (ρ r).matrix = φ.state.matrix)
    (r0 : R) (hr0 : 0 < p r0) :
    (ρ r0).matrix = φ.state.matrix := by
  classical
  let lam : R → ι → ℝ := fun r i => ((ρ r).pos.isHermitian.eigenvalues i : ℝ)
  let ψ : R × ι → PureVector ι := fun z => (ρ z.1).spectralPureVector z.2
  let w : R × ι → ℝ := fun z => p z.1 * lam z.1 z.2
  have hlam0 : ∀ r i, 0 ≤ lam r i := fun r i => (ρ r).pos.eigenvalues_nonneg i
  have hlam1 : ∀ r, ∑ i, lam r i = 1 := fun r => (ρ r).sum_eigenvalues_eq_one
  have hspec : ∀ r, (ρ r).matrix =
      ∑ i, lam r i • (ψ (r, i)).state.matrix := by
    intro r
    have h := (ρ r).matrix_eq_sum_spectralPureVector
    rw [h]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact complex_smul_matrix_eq_real_smul (lam r i) _
  have hw0 : ∀ z : R × ι, 0 ≤ w z := fun z =>
    mul_nonneg (hp0 z.1) (hlam0 z.1 z.2)
  have hw1 : ∑ z : R × ι, w z = 1 := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ r : R, ∑ i : ι, p r * lam r i =
          ∑ r : R, p r * ∑ i : ι, lam r i := by
        refine Finset.sum_congr rfl ?_
        intro r _
        rw [Finset.mul_sum]
      _ = ∑ r : R, p r * 1 := by
        refine Finset.sum_congr rfl ?_
        intro r _
        rw [hlam1 r]
      _ = 1 := by simpa using hp1
  have hmat : ∑ z : R × ι, w z • (ψ z).state.matrix = φ.state.matrix := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ r : R, ∑ i : ι, (p r * lam r i) • (ψ (r, i)).state.matrix =
          ∑ r : R, ∑ i : ι, p r • (lam r i • (ψ (r, i)).state.matrix) := by
        refine Finset.sum_congr rfl ?_
        intro r _
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [mul_smul]
      _ = ∑ r : R, p r • ∑ i : ι, lam r i • (ψ (r, i)).state.matrix := by
        refine Finset.sum_congr rfl ?_
        intro r _
        rw [Finset.smul_sum]
      _ = ∑ r : R, p r • (ρ r).matrix := by
        refine Finset.sum_congr rfl ?_
        intro r _
        rw [hspec r]
      _ = φ.state.matrix := havg
  have hbranch_pos : ∀ z : R × ι, 0 < w z → (ψ z).state.matrix = φ.state.matrix := by
    intro z hz
    exact pureVector_state_eq_of_sum_smul_state_eq w hw0 hw1 ψ φ hmat z hz
  have hsum_lam : ∑ i : ι, lam r0 i = 1 := hlam1 r0
  have hex : ∃ i : ι, 0 < lam r0 i := by
    by_contra h
    push Not at h
    have hzero : ∑ i : ι, lam r0 i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hlam0 r0 i)
    linarith
  obtain ⟨i0, hi0⟩ := hex
  have hbranch_all : ∀ i : ι, 0 < lam r0 i → (ψ (r0, i)).state.matrix = φ.state.matrix := by
    intro i hi
    exact hbranch_pos (r0, i) (mul_pos hr0 hi)
  calc
    (ρ r0).matrix = ∑ i : ι, lam r0 i • (ψ (r0, i)).state.matrix := hspec r0
    _ = ∑ i : ι, lam r0 i • φ.state.matrix := by
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases hi : 0 < lam r0 i
      · rw [hbranch_all i hi]
      · have hz : lam r0 i = 0 := le_antisymm (not_lt.mp hi) (hlam0 r0 i)
        rw [hz, zero_smul, zero_smul]
    _ = (∑ i : ι, lam r0 i) • φ.state.matrix := by
      rw [Finset.sum_smul]
    _ = φ.state.matrix := by
      rw [hsum_lam, one_smul]


/-! ## Refined branches for instruments acting on the second party -/

/-- Unnormalized output amplitude of a refined Kraus branch acting on Bob's party. -/
def bobRefinedPostAmp {A : Type u} {B : Type v} {B' : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B))
    (i : M.refinedBranchIndex) : Prod A B' → ℂ :=
  fun z => ∑ b : B, M.refinedKraus i z.2 b * ψ.amp (z.1, b)

/-- Branch probability weight of a Bob-side refined Kraus branch. -/
def bobRefinedWeight {A : Type u} {B : Type v} {B' : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B))
    (i : M.refinedBranchIndex) : NNReal :=
  ⟨(rankOneMatrix (bobRefinedPostAmp M ψ i)).trace.re,
    (Matrix.PosSemidef.trace_nonneg
      (rankOneMatrix_pos (bobRefinedPostAmp M ψ i))).1⟩

@[simp]
lemma bobRefinedWeight_coe {A : Type u} {B : Type v} {B' : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B))
    (i : M.refinedBranchIndex) :
    (bobRefinedWeight M ψ i : ℝ) =
      (rankOneMatrix (bobRefinedPostAmp M ψ i)).trace.re := rfl

/-- Positive-support Bob-side refined branches. -/
abbrev bobRefinedSupport {A : Type u} {B : Type v} {B' : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B)) :=
  { i : M.refinedBranchIndex // 0 < bobRefinedWeight M ψ i }

/-- Normalized pure output of a positive Bob-side refined branch. -/
def bobRefinedBranch {A : Type u} {B : Type v} {B' : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B))
    (i : bobRefinedSupport M ψ) : PureVector (Prod A B') :=
  PureVector.normalize (bobRefinedPostAmp M ψ i.1) (by
    change (0 : ℝ) < (rankOneMatrix (bobRefinedPostAmp M ψ i.1)).trace.re
    have hi : (0 : ℝ) < (bobRefinedWeight M ψ i.1 : ℝ) := by
      exact_mod_cast i.2
    exact hi)

lemma bobRefinedWeight_smul_branch_state_matrix {A : Type u} {B : Type v}
    {B' : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B))
    (i : bobRefinedSupport M ψ) :
    (bobRefinedWeight M ψ i.1 : ℝ) • (bobRefinedBranch M ψ i).state.matrix =
      rankOneMatrix (bobRefinedPostAmp M ψ i.1) := by
  rw [bobRefinedBranch, PureVector.normalize_state_matrix]
  have hi : 0 < (bobRefinedWeight M ψ i.1 : ℝ) := by
    exact_mod_cast i.2
  have hne : (bobRefinedWeight M ψ i.1 : ℝ) ≠ 0 := ne_of_gt hi
  ext x y
  simp only [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, rankOneMatrix_apply,
    bobRefinedWeight]
  change ((bobRefinedWeight M ψ i.1 : ℝ) : ℂ) *
      (((((rankOneMatrix (bobRefinedPostAmp M ψ i.1)).trace.re)⁻¹ : ℝ) : ℂ) *
        (bobRefinedPostAmp M ψ i.1 x * star (bobRefinedPostAmp M ψ i.1 y))) =
    bobRefinedPostAmp M ψ i.1 x * star (bobRefinedPostAmp M ψ i.1 y)
  have hc : ((bobRefinedWeight M ψ i.1 : ℝ) : ℂ) *
      ((((rankOneMatrix (bobRefinedPostAmp M ψ i.1)).trace.re)⁻¹ : ℝ) : ℂ) = 1 := by
    have hreal : (bobRefinedWeight M ψ i.1 : ℝ) *
        ((rankOneMatrix (bobRefinedPostAmp M ψ i.1)).trace.re)⁻¹ = 1 := by
      rw [bobRefinedWeight_coe]
      exact mul_inv_cancel₀ hne
    exact_mod_cast hreal
  rw [← mul_assoc, hc, one_mul]

lemma postAmp_const_identity_eq_bobRefinedPostAmp {A : Type u} {B : Type v} {B' : Type w}
    {R : Type x} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B))
    (k : M.refinedBranchIndex) :
    (fun x : Prod A B' =>
      ∑ a : A, ∑ r : B,
        (1 : CMatrix A) x.1 a * M.refinedKraus k x.2 r * ψ.amp (a, r)) =
    bobRefinedPostAmp M ψ k := by
  funext x
  simp only [bobRefinedPostAmp]
  rw [Finset.sum_eq_single x.1]
  · simp
  · intro a _ hax
    have hne : x.1 ≠ a := fun h => hax h.symm
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

lemma sum_rankOne_bobRefinedPostAmp_eq_totalAction {A : Type u} {B : Type v}
    {B' : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B)) :
    (∑ i : M.refinedBranchIndex, rankOneMatrix (bobRefinedPostAmp M ψ i)) =
      MatrixMap.kron (Channel.idChannel A).map M.total.map ψ.state.matrix := by
  classical
  have h := FiniteInstrument.sum_rankOne_bilocalPostAmplitude_eq_kron_ofKraus
    (A := A) (A' := A) (B := B') (R := B)
    (κA := Unit) (κB := M.refinedBranchIndex)
    (KA := fun _ : Unit => (1 : CMatrix A))
    (KB := M.refinedKraus) (v := ψ.amp)
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.univ_unit, Finset.sum_singleton] at h
  simp_rw [postAmp_const_identity_eq_bobRefinedPostAmp M ψ] at h
  simpa [FiniteInstrument.ofKraus_refinedKraus_eq_total, Channel.idChannel] using h


lemma FiniteInstrument.positiveBranchMixture_eq {A : Type u} {A' : Type v} {B : Type w}
    {R : Type x} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype R]
    (M : FiniteInstrument A A' R) (ψ : PureVector (Prod A B))
    (φ : PureVector (Prod A' B))
    (h : MatrixMap.kron M.total.map (Channel.idChannel B).map ψ.state.matrix =
      φ.state.matrix) :
    (∑ i : M.positiveSupport ψ,
      (M.branchWeight ψ i.1 : ℝ) • (M.normalizedBranch ψ i).state.matrix) =
      φ.state.matrix := by
  classical
  let f : M.refinedBranchIndex → CMatrix (Prod A' B) :=
    fun i => rankOneMatrix (M.postAmplitude ψ i)
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun i : M.refinedBranchIndex => 0 < M.branchWeight ψ i) f
  have hzero : (∑ i : {i : M.refinedBranchIndex // ¬ 0 < M.branchWeight ψ i}, f i.1) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : M.branchWeight ψ i.1 = 0 :=
      le_antisymm (not_lt.mp i.2) bot_le
    exact M.rankOne_postAmplitude_eq_zero_of_branchWeight_eq_zero ψ i.1 hi
  have htotal : (∑ i : M.refinedBranchIndex, f i) = φ.state.matrix := by
    rw [M.sum_rankOne_postAmplitude_eq_totalAction ψ]
    exact h
  have hpos : (∑ i : M.positiveSupport ψ, f i.1) = φ.state.matrix := by
    rw [← htotal]
    rw [← hsplit]
    simp [hzero]
  calc
    (∑ i : M.positiveSupport ψ,
        (M.branchWeight ψ i.1 : ℝ) • (M.normalizedBranch ψ i).state.matrix) =
        ∑ i : M.positiveSupport ψ, f i.1 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      have hb := M.branchWeight_smul_normalizedBranch_state_matrix ψ i
      have hb' : (M.branchWeight ψ i.1 : ℝ) • (M.normalizedBranch ψ i).state.matrix =
          M.branchWeight ψ i.1 • (M.normalizedBranch ψ i).state.matrix := by
        simp [NNReal.smul_def]
      rw [hb', hb]
    _ = φ.state.matrix := hpos

lemma channelAveragePrefix_eq_of_pure {A : Type u} {A' : Type v} {B : Type w}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B]
    (Φ : Channel A A') (ψ : PureVector (Prod A B)) (φ : PureVector (Prod A' B))
    (h : (Φ.prod (Channel.idChannel B)).map ψ.state.matrix = φ.state.matrix)
    (k : ℕ) :
    channelAveragePrefix Φ ψ k = schmidtPrefix φ k := by
  classical
  let M := FiniteInstrument.ofChannel Φ
  have hsum : (∑ i : M.positiveSupport ψ,
      (M.branchWeight ψ i.1 : ℝ) • (M.normalizedBranch ψ i).state.matrix) =
      φ.state.matrix := by
    apply FiniteInstrument.positiveBranchMixture_eq M ψ φ
    simpa [M, Channel.prod, FiniteInstrument.ofChannel] using h
  have hp0 : ∀ i : M.positiveSupport ψ, 0 ≤ (M.branchWeight ψ i.1 : ℝ) :=
    fun i => NNReal.coe_nonneg _
  have hp1 : (∑ i : M.positiveSupport ψ, (M.branchWeight ψ i.1 : ℝ)) = 1 := by
    have h := congrArg (fun r : NNReal => (r : ℝ))
      (M.sum_positiveSupport_branchWeight_eq_one ψ)
    simpa using h
  have hbranch : ∀ i : M.positiveSupport ψ,
      (M.normalizedBranch ψ i).state.matrix = φ.state.matrix := by
    intro i
    exact pureVector_state_eq_of_sum_smul_state_eq
      (fun j : M.positiveSupport ψ => (M.branchWeight ψ j.1 : ℝ)) hp0 hp1
      (fun j => M.normalizedBranch ψ j) φ hsum i i.2
  have hprefix : ∀ i : M.positiveSupport ψ,
      schmidtPrefix (M.normalizedBranch ψ i) k = schmidtPrefix φ k := by
    intro i
    have hst : (M.normalizedBranch ψ i).state = φ.state := State.ext (hbranch i)
    rw [schmidtPrefix_eq_stateEigenPrefix, schmidtPrefix_eq_stateEigenPrefix]
    have hmarg : (M.normalizedBranch ψ i).state.marginalB = φ.state.marginalB := by
      apply State.ext
      ext a b
      simp [State.marginalB, hst]
    rw [hmarg]
  calc
    channelAveragePrefix Φ ψ k =
        ∑ i : M.positiveSupport ψ,
          (M.branchWeight ψ i.1 : ℝ) * schmidtPrefix (M.normalizedBranch ψ i) k := rfl
    _ = ∑ i : M.positiveSupport ψ,
          (M.branchWeight ψ i.1 : ℝ) * schmidtPrefix φ k := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [hprefix i]
    _ = schmidtPrefix φ k := by
        rw [← Finset.sum_mul, hp1, one_mul]


/-- Average Schmidt prefix over the refined branches of a Bob-side instrument. -/
def bobRefinedAveragePrefix {A : Type u} {B : Type v} {B' : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B)) (k : ℕ) : ℝ :=
  ∑ i : bobRefinedSupport M ψ,
    (bobRefinedWeight M ψ i.1 : ℝ) * schmidtPrefix (bobRefinedBranch M ψ i) k

lemma rankOne_bobRefinedPostAmp_eq_zero_of_weight_eq_zero {A : Type u} {B : Type v}
    {B' : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B))
    (i : M.refinedBranchIndex) (hi : bobRefinedWeight M ψ i = 0) :
    rankOneMatrix (bobRefinedPostAmp M ψ i) = 0 := by
  apply (Matrix.PosSemidef.trace_eq_zero_iff
    (rankOneMatrix_pos (bobRefinedPostAmp M ψ i))).mp
  apply Complex.ext
  · have hcoe := congrArg (fun r : NNReal => (r : ℝ)) hi
    simpa [bobRefinedWeight_coe] using hcoe
  · have him := (Matrix.PosSemidef.trace_nonneg
      (rankOneMatrix_pos (bobRefinedPostAmp M ψ i))).2
    simpa using him.symm

lemma sum_bobRefinedWeight_eq_one {A : Type u} {B : Type v} {B' : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B)) :
    (∑ i : M.refinedBranchIndex, (bobRefinedWeight M ψ i : ℝ)) = 1 := by
  classical
  have hsum := sum_rankOne_bobRefinedPostAmp_eq_totalAction M ψ
  have htr := congrArg Matrix.trace hsum
  have hrhs : (MatrixMap.kron (Channel.idChannel A).map M.total.map ψ.state.matrix).trace = 1 := by
    rw [MatrixMap.isTracePreserving_kron (Channel.idChannel A).map M.total.map
      (Channel.idChannel A).tracePreserving M.total.tracePreserving ψ.state.matrix]
    exact ψ.state.trace_eq_one
  rw [hrhs] at htr
  have hre := congrArg Complex.re htr
  have hlhs : Complex.re (Matrix.trace
      (∑ i : M.refinedBranchIndex, rankOneMatrix (bobRefinedPostAmp M ψ i))) =
      ∑ i : M.refinedBranchIndex, (bobRefinedWeight M ψ i : ℝ) := by
    rw [Matrix.trace_sum]
    simp [bobRefinedWeight_coe]
  rw [hlhs] at hre
  simpa using hre

lemma sum_bobRefinedPositiveWeight_eq_one {A : Type u} {B : Type v} {B' : Type w}
    {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B)) :
    (∑ i : bobRefinedSupport M ψ, (bobRefinedWeight M ψ i.1 : ℝ)) = 1 := by
  classical
  let p : M.refinedBranchIndex → Prop := fun i => 0 < bobRefinedWeight M ψ i
  let w : M.refinedBranchIndex → ℝ := fun i => (bobRefinedWeight M ψ i : ℝ)
  have hsplit := Fintype.sum_subtype_add_sum_subtype p w
  have hzero : (∑ i : {i : M.refinedBranchIndex // ¬ p i}, w i.1) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change (bobRefinedWeight M ψ i.1 : ℝ) = 0
    have hi : bobRefinedWeight M ψ i.1 = 0 :=
      le_antisymm (not_lt.mp i.2) bot_le
    simpa using congrArg (fun r : NNReal => (r : ℝ)) hi
  have htot : (∑ i : M.refinedBranchIndex, w i) = 1 :=
    sum_bobRefinedWeight_eq_one M ψ
  have hpos : (∑ i : {i : M.refinedBranchIndex // p i}, w i.1) = 1 := by
    have h := hsplit
    rw [htot] at h
    rw [hzero, add_zero] at h
    exact h
  change (∑ i : {i : M.refinedBranchIndex // p i}, w i.1) = 1
  exact hpos

lemma FiniteInstrument.bobPositiveBranchMixture_eq_matrix {A : Type u} {B : Type v}
    {B' : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B)) :
    (∑ i : bobRefinedSupport M ψ,
      (bobRefinedWeight M ψ i.1 : ℝ) • (bobRefinedBranch M ψ i).state.matrix) =
      MatrixMap.kron (Channel.idChannel A).map M.total.map ψ.state.matrix := by
  classical
  let f : M.refinedBranchIndex → CMatrix (Prod A B') :=
    fun i => rankOneMatrix (bobRefinedPostAmp M ψ i)
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun i : M.refinedBranchIndex => 0 < bobRefinedWeight M ψ i) f
  have hzero : (∑ i : {i : M.refinedBranchIndex // ¬ 0 < bobRefinedWeight M ψ i},
      f i.1) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : bobRefinedWeight M ψ i.1 = 0 :=
      le_antisymm (not_lt.mp i.2) bot_le
    exact rankOne_bobRefinedPostAmp_eq_zero_of_weight_eq_zero M ψ i.1 hi
  have hpos : (∑ i : bobRefinedSupport M ψ, f i.1) =
      MatrixMap.kron (Channel.idChannel A).map M.total.map ψ.state.matrix := by
    rw [← sum_rankOne_bobRefinedPostAmp_eq_totalAction M ψ, ← hsplit]
    simp [hzero]
  calc
    (∑ i : bobRefinedSupport M ψ,
        (bobRefinedWeight M ψ i.1 : ℝ) • (bobRefinedBranch M ψ i).state.matrix) =
        ∑ i : bobRefinedSupport M ψ, f i.1 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact bobRefinedWeight_smul_branch_state_matrix M ψ i
    _ = _ := hpos

lemma FiniteInstrument.bobPositiveBranchMixture_eq {A : Type u} {B : Type v} {B' : Type w}
    {R : Type x} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B))
    (φ : PureVector (Prod A B'))
    (h : MatrixMap.kron (Channel.idChannel A).map M.total.map ψ.state.matrix =
      φ.state.matrix) :
    (∑ i : bobRefinedSupport M ψ,
      (bobRefinedWeight M ψ i.1 : ℝ) • (bobRefinedBranch M ψ i).state.matrix) =
      φ.state.matrix := by
  rw [FiniteInstrument.bobPositiveBranchMixture_eq_matrix M ψ]
  exact h

lemma partialTraceB_sum_smul {A : Type u} {B : Type w} {R : Type v}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R]
    (p : R → ℝ) (M : R → CMatrix (Prod A B)) :
    QIT.partialTraceB (a := A) (b := B)
        (∑ r : R, p r • M r) =
      ∑ r : R, p r • QIT.partialTraceB (a := A) (b := B) (M r) := by
  ext x y
  simp only [QIT.partialTraceB, Matrix.sum_apply, Matrix.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [Finset.smul_sum]

lemma bobRefinedAveragePrefix_ge {A : Type u} {B : Type v} {B' : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B)) (k : ℕ) :
    schmidtPrefix ψ k ≤ bobRefinedAveragePrefix M ψ k := by
  classical
  let p : bobRefinedSupport M ψ → ℝ := fun i => (bobRefinedWeight M ψ i.1 : ℝ)
  have hp0 : ∀ i, 0 ≤ p i := fun i => NNReal.coe_nonneg _
  have hp1 : ∑ i, p i = 1 := sum_bobRefinedPositiveWeight_eq_one M ψ
  have hmat := FiniteInstrument.bobPositiveBranchMixture_eq_matrix M ψ
  have havgt := congrArg (fun X => QIT.partialTraceB (a := A) (b := B') X) hmat
  have havgA : ψ.state.marginalA.matrix =
      ∑ i : bobRefinedSupport M ψ, p i •
        (bobRefinedBranch M ψ i).state.marginalA.matrix := by
    rw [partialTraceB_sum_smul p (fun i : bobRefinedSupport M ψ =>
        (bobRefinedBranch M ψ i).state.matrix)] at havgt
    rw [MatrixMap.partialTraceB_kron_idChannel_of_tracePreserving M.total.map
      M.total.tracePreserving ψ.state.matrix] at havgt
    simpa [p, State.marginalA_matrix] using havgt.symm
  have hconc := stateEigenPrefix_average_le (w := p) hp0 hp1
    (ρ := fun i : bobRefinedSupport M ψ => (bobRefinedBranch M ψ i).state.marginalA)
    (ρbar := ψ.state.marginalA) havgA k
  have hleft : stateEigenPrefix ψ.state.marginalA k = schmidtPrefix ψ k := by
    rw [stateEigenPrefix_marginalA_eq_marginalB ψ k, ← schmidtPrefix_eq_stateEigenPrefix]
  have hright : (∑ i : bobRefinedSupport M ψ, p i *
        stateEigenPrefix (bobRefinedBranch M ψ i).state.marginalA k) =
      bobRefinedAveragePrefix M ψ k := by
    unfold bobRefinedAveragePrefix
    refine Finset.sum_congr rfl ?_
    intro i _
    congr 1
    rw [stateEigenPrefix_marginalA_eq_marginalB (bobRefinedBranch M ψ i) k,
      ← schmidtPrefix_eq_stateEigenPrefix]
  rw [hleft, hright] at hconc
  exact hconc


lemma bobRefinedAveragePrefix_eq_of_pure {A : Type u} {B : Type v} {B' : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (ψ : PureVector (Prod A B))
    (φ : PureVector (Prod A B'))
    (h : MatrixMap.kron (Channel.idChannel A).map M.total.map ψ.state.matrix =
      φ.state.matrix) (k : ℕ) :
    bobRefinedAveragePrefix M ψ k = schmidtPrefix φ k := by
  classical
  have hsum := FiniteInstrument.bobPositiveBranchMixture_eq M ψ φ h
  have hp0 : ∀ i : bobRefinedSupport M ψ, 0 ≤ (bobRefinedWeight M ψ i.1 : ℝ) :=
    fun i => NNReal.coe_nonneg _
  have hp1 : (∑ i : bobRefinedSupport M ψ, (bobRefinedWeight M ψ i.1 : ℝ)) = 1 :=
    sum_bobRefinedPositiveWeight_eq_one M ψ
  have hbranch : ∀ i : bobRefinedSupport M ψ,
      (bobRefinedBranch M ψ i).state.matrix = φ.state.matrix := by
    intro i
    exact pureVector_state_eq_of_sum_smul_state_eq
      (fun j : bobRefinedSupport M ψ => (bobRefinedWeight M ψ j.1 : ℝ)) hp0 hp1
      (fun j => bobRefinedBranch M ψ j) φ hsum i i.2
  have hprefix : ∀ i : bobRefinedSupport M ψ,
      schmidtPrefix (bobRefinedBranch M ψ i) k = schmidtPrefix φ k := by
    intro i
    have hst : (bobRefinedBranch M ψ i).state = φ.state := State.ext (hbranch i)
    rw [schmidtPrefix_eq_stateEigenPrefix, schmidtPrefix_eq_stateEigenPrefix]
    have hmarg : (bobRefinedBranch M ψ i).state.marginalB = φ.state.marginalB := by
      apply State.ext
      ext a b
      simp [State.marginalB, hst]
    rw [hmarg]
  calc
    bobRefinedAveragePrefix M ψ k =
        ∑ i : bobRefinedSupport M ψ,
          (bobRefinedWeight M ψ i.1 : ℝ) * schmidtPrefix (bobRefinedBranch M ψ i) k := rfl
    _ = ∑ i : bobRefinedSupport M ψ,
          (bobRefinedWeight M ψ i.1 : ℝ) * schmidtPrefix φ k := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [hprefix i]
    _ = schmidtPrefix φ k := by
        rw [← Finset.sum_mul, hp1, one_mul]



lemma FiniteInstrument.positiveBranchMixture_eq_matrix {A : Type u} {A' : Type v} {B : Type w}
    {R : Type x} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype R]
    (M : FiniteInstrument A A' R) (ψ : PureVector (Prod A B)) :
    (∑ i : M.positiveSupport ψ,
      (M.branchWeight ψ i.1 : ℝ) • (M.normalizedBranch ψ i).state.matrix) =
      MatrixMap.kron M.total.map (Channel.idChannel B).map ψ.state.matrix := by
  classical
  let f : M.refinedBranchIndex → CMatrix (Prod A' B) :=
    fun i => rankOneMatrix (M.postAmplitude ψ i)
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun i : M.refinedBranchIndex => 0 < M.branchWeight ψ i) f
  have hzero : (∑ i : {i : M.refinedBranchIndex // ¬ 0 < M.branchWeight ψ i}, f i.1) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : M.branchWeight ψ i.1 = 0 :=
      le_antisymm (not_lt.mp i.2) bot_le
    exact M.rankOne_postAmplitude_eq_zero_of_branchWeight_eq_zero ψ i.1 hi
  have hpos : (∑ i : M.positiveSupport ψ, f i.1) =
      MatrixMap.kron M.total.map (Channel.idChannel B).map ψ.state.matrix := by
    rw [← M.sum_rankOne_postAmplitude_eq_totalAction ψ, ← hsplit]
    simp [hzero]
  calc
    (∑ i : M.positiveSupport ψ,
        (M.branchWeight ψ i.1 : ℝ) • (M.normalizedBranch ψ i).state.matrix) =
        ∑ i : M.positiveSupport ψ, f i.1 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      have hb := M.branchWeight_smul_normalizedBranch_state_matrix ψ i
      have hb' : (M.branchWeight ψ i.1 : ℝ) • (M.normalizedBranch ψ i).state.matrix =
          M.branchWeight ψ i.1 • (M.normalizedBranch ψ i).state.matrix := by
        simp [NNReal.smul_def]
      rw [hb', hb]
    _ = MatrixMap.kron M.total.map (Channel.idChannel B).map ψ.state.matrix := hpos

lemma sum_rankOne_postAmplitude_eq_branch_kron {A : Type u} {A' : Type v}
    {B : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype R]
    (M : FiniteInstrument A A' R) (r : R) (ψ : PureVector (Prod A B)) :
    (∑ k : A × A', rankOneMatrix (M.postAmplitude ψ (r, k))) =
      MatrixMap.kron (M.branch r) (Channel.idChannel B).map ψ.state.matrix := by
  classical
  have h := FiniteInstrument.sum_rankOne_bilocalPostAmplitude_eq_kron_ofKraus
    (A := A) (A' := A') (B := B) (R := B)
    (κA := A × A') (κB := Unit)
    (KA := fun k : A × A' => M.refinedKraus (r, k))
    (KB := fun _ : Unit => (1 : CMatrix B))
    (v := ψ.amp)
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.univ_unit, Finset.sum_singleton] at h
  have hpost : ∀ k : A × A',
      (fun x : Prod A' B =>
        ∑ a : A, ∑ r' : B,
          M.refinedKraus (r, k) x.1 a * (1 : CMatrix B) x.2 r' * ψ.amp (a, r')) =
        M.postAmplitude ψ (r, k) := by
    intro k
    funext x
    simp [FiniteInstrument.postAmplitude, Matrix.one_apply]
  simp_rw [hpost] at h
  have hKA : MatrixMap.ofKraus (fun k : A × A' => M.refinedKraus (r, k)) = M.branch r := by
    simpa [FiniteInstrument.refinedKraus] using
      (M.branchTraceNonincreasingCP r).ofKraus_kraus
  have hKB : MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix B)) =
      (Channel.idChannel B).map := rfl
  rw [hKA, hKB, rankOneMatrix] at h
  exact h

lemma sum_rankOne_bobRefinedPostAmp_eq_branch_kron {A : Type u} {B : Type v}
    {B' : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype R]
    (M : FiniteInstrument B B' R) (r : R) (ψ : PureVector (Prod A B)) :
    (∑ k : B × B', rankOneMatrix (bobRefinedPostAmp M ψ (r, k))) =
      MatrixMap.kron (Channel.idChannel A).map (M.branch r) ψ.state.matrix := by
  classical
  have h := FiniteInstrument.sum_rankOne_bilocalPostAmplitude_eq_kron_ofKraus
    (A := A) (A' := A) (B := B') (R := B)
    (κA := Unit) (κB := B × B')
    (KA := fun _ : Unit => (1 : CMatrix A))
    (KB := fun k : B × B' => M.refinedKraus (r, k))
    (v := ψ.amp)
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.univ_unit, Finset.sum_singleton] at h
  have hpost : ∀ k : B × B',
      (fun x : Prod A B' =>
        ∑ a : A, ∑ r' : B,
          (1 : CMatrix A) x.1 a * M.refinedKraus (r, k) x.2 r' * ψ.amp (a, r')) =
        bobRefinedPostAmp M ψ (r, k) := by
    intro k
    funext x
    simp [bobRefinedPostAmp, Matrix.one_apply]
  simp_rw [hpost] at h
  have hKA : MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix A)) =
      (Channel.idChannel A).map := rfl
  have hKB : MatrixMap.ofKraus (fun k : B × B' => M.refinedKraus (r, k)) = M.branch r := by
    simpa [FiniteInstrument.refinedKraus] using
      (M.branchTraceNonincreasingCP r).ofKraus_kraus
  rw [hKA, hKB, rankOneMatrix] at h
  exact h

lemma instrumentChannel_prodIdRight_map_eq_sum_positive {A : Type u} {A' : Type v}
    {B : Type w} {C : Type u} {D : Type v} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Fintype R]
    (M : FiniteInstrument A A' R)
    (N : R → Channel (Prod A' B) (Prod C D)) (ψ : PureVector (Prod A B)) :
    (instrumentChannel (M.prodIdRight (R := B)) N).map ψ.state.matrix =
      ∑ i : M.positiveSupport ψ,
        (M.branchWeight ψ i.1 : ℝ) •
          (N i.1.1).map ((M.normalizedBranch ψ i).state.matrix) := by
  classical
  let f : M.refinedBranchIndex → CMatrix (Prod C D) :=
    fun i => (N i.1).map (rankOneMatrix (M.postAmplitude ψ i))
  have hfull : (instrumentChannel (M.prodIdRight (R := B)) N).map ψ.state.matrix =
      ∑ i : M.refinedBranchIndex, f i := by
    calc
      (instrumentChannel (M.prodIdRight (R := B)) N).map ψ.state.matrix =
          ∑ r : R, (N r).map (MatrixMap.kron (M.branch r)
            (Channel.idChannel B).map ψ.state.matrix) := by
        simp [instrumentChannel, FiniteInstrument.prodIdRight_branch]
      _ = ∑ r : R, ∑ k : A × A',
            (N r).map (rankOneMatrix (M.postAmplitude ψ (r, k))) := by
        refine Finset.sum_congr rfl ?_
        intro r _
        rw [← sum_rankOne_postAmplitude_eq_branch_kron M r ψ, map_sum]
      _ = ∑ i : M.refinedBranchIndex, f i := by
        rw [Fintype.sum_prod_type]
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun i : M.refinedBranchIndex => 0 < M.branchWeight ψ i) f
  have hzero : (∑ i : {i : M.refinedBranchIndex // ¬ 0 < M.branchWeight ψ i}, f i.1) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : M.branchWeight ψ i.1 = 0 :=
      le_antisymm (not_lt.mp i.2) bot_le
    have hz := M.rankOne_postAmplitude_eq_zero_of_branchWeight_eq_zero ψ i.1 hi
    simp [f, hz]
  have hpos : (∑ i : M.refinedBranchIndex, f i) = ∑ i : M.positiveSupport ψ, f i.1 := by
    rw [← hsplit, hzero, add_zero]
  rw [hfull, hpos]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hb := M.branchWeight_smul_normalizedBranch_state_matrix ψ i
  have hb' : (M.branchWeight ψ i.1 : ℝ) • (M.normalizedBranch ψ i).state.matrix =
      M.branchWeight ψ i.1 • (M.normalizedBranch ψ i).state.matrix := by
    simp [NNReal.smul_def]
  have hbR : (M.branchWeight ψ i.1 : ℝ) • (M.normalizedBranch ψ i).state.matrix =
      rankOneMatrix (M.postAmplitude ψ i.1) := by
    rw [hb', hb]
  have hmap : (N i.1.1).map (rankOneMatrix (M.postAmplitude ψ i.1)) =
      (M.branchWeight ψ i.1 : ℝ) • (N i.1.1).map ((M.normalizedBranch ψ i).state.matrix) := by
    rw [← hbR]
    rw [← complex_smul_matrix_eq_real_smul (c := (M.branchWeight ψ i.1 : ℝ))
        (M := (M.normalizedBranch ψ i).state.matrix),
      ← complex_smul_matrix_eq_real_smul (c := (M.branchWeight ψ i.1 : ℝ))
        (M := (N i.1.1).map ((M.normalizedBranch ψ i).state.matrix))]
    exact map_smul (N i.1.1).map ((M.branchWeight ψ i.1 : ℝ) : ℂ) _
  exact hmap

lemma instrumentChannel_prodIdLeft_map_eq_sum_positive {A : Type u} {B : Type v}
    {B' : Type w} {C : Type v} {D : Type w} {R : Type x}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Fintype R]
    (M : FiniteInstrument B B' R)
    (N : R → Channel (Prod A B') (Prod C D)) (ψ : PureVector (Prod A B)) :
    (instrumentChannel (prodIdLeft M (a := A)) N).map ψ.state.matrix =
      ∑ i : bobRefinedSupport M ψ,
        (bobRefinedWeight M ψ i.1 : ℝ) •
          (N i.1.1).map ((bobRefinedBranch M ψ i).state.matrix) := by
  classical
  let f : M.refinedBranchIndex → CMatrix (Prod C D) :=
    fun i => (N i.1).map (rankOneMatrix (bobRefinedPostAmp M ψ i))
  have hfull : (instrumentChannel (prodIdLeft M (a := A)) N).map ψ.state.matrix =
      ∑ i : M.refinedBranchIndex, f i := by
    calc
      (instrumentChannel (prodIdLeft M (a := A)) N).map ψ.state.matrix =
          ∑ r : R, (N r).map (MatrixMap.kron (Channel.idChannel A).map
            (M.branch r) ψ.state.matrix) := by
        simp [instrumentChannel, prodIdLeft_branch]
      _ = ∑ r : R, ∑ k : B × B',
            (N r).map (rankOneMatrix (bobRefinedPostAmp M ψ (r, k))) := by
        refine Finset.sum_congr rfl ?_
        intro r _
        rw [← sum_rankOne_bobRefinedPostAmp_eq_branch_kron M r ψ, map_sum]
      _ = ∑ i : M.refinedBranchIndex, f i := by
        rw [Fintype.sum_prod_type]
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun i : M.refinedBranchIndex => 0 < bobRefinedWeight M ψ i) f
  have hzero : (∑ i : {i : M.refinedBranchIndex // ¬ 0 < bobRefinedWeight M ψ i}, f i.1) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : bobRefinedWeight M ψ i.1 = 0 :=
      le_antisymm (not_lt.mp i.2) bot_le
    have hz := rankOne_bobRefinedPostAmp_eq_zero_of_weight_eq_zero M ψ i.1 hi
    simp [f, hz]
  have hpos : (∑ i : M.refinedBranchIndex, f i) = ∑ i : bobRefinedSupport M ψ, f i.1 := by
    rw [← hsplit, hzero, add_zero]
  rw [hfull, hpos]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hb := bobRefinedWeight_smul_branch_state_matrix M ψ i
  have hmap : (N i.1.1).map (rankOneMatrix (bobRefinedPostAmp M ψ i.1)) =
      (bobRefinedWeight M ψ i.1 : ℝ) • (N i.1.1).map ((bobRefinedBranch M ψ i).state.matrix) := by
    rw [← hb]
    rw [← complex_smul_matrix_eq_real_smul (c := (bobRefinedWeight M ψ i.1 : ℝ))
        (M := (bobRefinedBranch M ψ i).state.matrix),
      ← complex_smul_matrix_eq_real_smul (c := (bobRefinedWeight M ψ i.1 : ℝ))
        (M := (N i.1.1).map ((bobRefinedBranch M ψ i).state.matrix))]
    exact map_smul (N i.1.1).map ((bobRefinedWeight M ψ i.1 : ℝ) : ℂ) _
  exact hmap

namespace MultiRoundLOCC

/-- Average `k`-prefix of the Schmidt probabilities of all refined output
branches of a finite adaptive LOCC protocol tree. -/
def averagePrefix {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] :
    MultiRoundLOCC a b c d → PureVector (Prod a b) → ℕ → ℝ
  | .terminal Φ Ψ, ψ, k =>
      let MΦ : FiniteInstrument _ _ Unit := FiniteInstrument.ofChannel Φ
      let MΨ : FiniteInstrument _ _ Unit := FiniteInstrument.ofChannel Ψ
      ∑ i : MΦ.positiveSupport ψ,
        (MΦ.branchWeight ψ i.1 : ℝ) *
          bobRefinedAveragePrefix MΨ (MΦ.normalizedBranch ψ i) k
  | @MultiRoundLOCC.alice _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ next, ψ, k =>
      ∑ i : M.positiveSupport ψ,
        (M.branchWeight ψ i.1 : ℝ) *
          (next i.1.1).averagePrefix (M.normalizedBranch ψ i) k
  | @MultiRoundLOCC.bob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ next, ψ, k =>
      ∑ i : bobRefinedSupport M ψ,
        (bobRefinedWeight M ψ i.1 : ℝ) *
          (next i.1.1).averagePrefix (bobRefinedBranch M ψ i) k


/-- Local protocol branches cannot decrease the average Schmidt prefix: the
input `k`-prefix is at most the protocol-averaged output prefix. -/
theorem averagePrefix_ge {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d]
    (P : MultiRoundLOCC a b c d) (ψ : PureVector (Prod a b)) (k : ℕ) :
    schmidtPrefix ψ k ≤ P.averagePrefix ψ k := by
  induction P with
  | terminal Φ Ψ =>
      let MΦ : FiniteInstrument _ _ Unit := FiniteInstrument.ofChannel Φ
      let MΨ : FiniteInstrument _ _ Unit := FiniteInstrument.ofChannel Ψ
      have hΦ := channelAveragePrefix_ge Φ ψ k
      have hsum : channelAveragePrefix Φ ψ k ≤
          ∑ i : MΦ.positiveSupport ψ,
            (MΦ.branchWeight ψ i.1 : ℝ) *
              bobRefinedAveragePrefix MΨ (MΦ.normalizedBranch ψ i) k := by
        unfold channelAveragePrefix instrumentAveragePrefix
        refine Finset.sum_le_sum ?_
        intro i _
        exact mul_le_mul_of_nonneg_left
          (bobRefinedAveragePrefix_ge MΨ (MΦ.normalizedBranch ψ i) k)
          (NNReal.coe_nonneg _)
      exact le_trans hΦ hsum
  | alice M cost next ih =>
      have hM := instrumentAveragePrefix_ge M ψ k
      have hsum : instrumentAveragePrefix M ψ k ≤
          ∑ i : M.positiveSupport ψ,
            (M.branchWeight ψ i.1 : ℝ) *
              (next i.1.1).averagePrefix (M.normalizedBranch ψ i) k := by
        unfold instrumentAveragePrefix
        refine Finset.sum_le_sum ?_
        intro i _
        exact mul_le_mul_of_nonneg_left
          (ih i.1.1 (M.normalizedBranch ψ i)) (NNReal.coe_nonneg _)
      exact le_trans hM hsum
  | bob M cost next ih =>
      have hM := bobRefinedAveragePrefix_ge M ψ k
      have hsum : bobRefinedAveragePrefix M ψ k ≤
          ∑ i : bobRefinedSupport M ψ,
            (bobRefinedWeight M ψ i.1 : ℝ) *
              (next i.1.1).averagePrefix (bobRefinedBranch M ψ i) k := by
        unfold bobRefinedAveragePrefix
        refine Finset.sum_le_sum ?_
        intro i _
        exact mul_le_mul_of_nonneg_left
          (ih i.1.1 (bobRefinedBranch M ψ i)) (NNReal.coe_nonneg _)
      exact le_trans hM hsum

lemma kron_id_channel_comp_apply {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d]
    (Φ : Channel a c) (Ψ : Channel b d) (X : CMatrix (Prod a b)) :
    MatrixMap.kron (Channel.idChannel c).map Ψ.map
      (MatrixMap.kron Φ.map (Channel.idChannel b).map X) =
      MatrixMap.kron Φ.map Ψ.map X := by
  rw [MatrixMap.kron_comp_apply_general]
  rw [Channel.idChannel_map_eq_linearMap_id]
  rw [Channel.idChannel_map_eq_linearMap_id]
  simp only [LinearMap.id_comp, LinearMap.comp_id]

/-- If a finite adaptive LOCC protocol deterministically maps a pure state to a
pure target, its averaged output Schmidt prefix equals the target prefix. -/
theorem averagePrefix_eq_of_pure {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d]
    (P : MultiRoundLOCC a b c d) (ψ : PureVector (Prod a b))
    (φ : PureVector (Prod c d))
    (h : P.realization.map ψ.state.matrix = φ.state.matrix) (k : ℕ) :
    P.averagePrefix ψ k = schmidtPrefix φ k := by
  induction P with
  | terminal Φ Ψ =>
      let MΦ : FiniteInstrument _ _ Unit := FiniteInstrument.ofChannel Φ
      let MΨ : FiniteInstrument _ _ Unit := FiniteInstrument.ofChannel Ψ
      have hprod : MatrixMap.kron Φ.map Ψ.map ψ.state.matrix = φ.state.matrix := by
        simpa only [MultiRoundLOCC.realization, Channel.prod] using h
      have hAmix : (∑ i : MΦ.positiveSupport ψ,
          (MΦ.branchWeight ψ i.1 : ℝ) • (MΦ.normalizedBranch ψ i).state.matrix) =
          MatrixMap.kron Φ.map (Channel.idChannel _).map ψ.state.matrix := by
        have hh := FiniteInstrument.positiveBranchMixture_eq_matrix MΦ ψ
        simpa [MΦ, FiniteInstrument.ofChannel] using hh
      let ρ := fun i : MΦ.positiveSupport ψ =>
        ((Channel.idChannel _).prod Ψ).applyState (MΦ.normalizedBranch ψ i).state
      have hsum_map : (∑ i : MΦ.positiveSupport ψ,
            (MΦ.branchWeight ψ i.1 : ℝ) • (ρ i).matrix) =
          MatrixMap.kron (Channel.idChannel _).map Ψ.map
            (∑ i : MΦ.positiveSupport ψ,
              (MΦ.branchWeight ψ i.1 : ℝ) •
                (MΦ.normalizedBranch ψ i).state.matrix) := by
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [← complex_smul_matrix_eq_real_smul (c := (MΦ.branchWeight ψ i.1 : ℝ))
            (M := (ρ i).matrix),
          ← complex_smul_matrix_eq_real_smul (c := (MΦ.branchWeight ψ i.1 : ℝ))
            (M := (MΦ.normalizedBranch ψ i).state.matrix)]
        exact (map_smul (MatrixMap.kron (Channel.idChannel _).map Ψ.map)
          ((MΦ.branchWeight ψ i.1 : ℝ) : ℂ)
          ((MΦ.normalizedBranch ψ i).state.matrix)).symm
      have hkron_id : MatrixMap.kron (Channel.idChannel _).map Ψ.map
            (MatrixMap.kron Φ.map (Channel.idChannel _).map ψ.state.matrix) =
          MatrixMap.kron Φ.map Ψ.map ψ.state.matrix :=
        kron_id_channel_comp_apply Φ Ψ ψ.state.matrix
      have hsum : (∑ i : MΦ.positiveSupport ψ,
          (MΦ.branchWeight ψ i.1 : ℝ) • (ρ i).matrix) = φ.state.matrix := by
        rw [hsum_map, hAmix, hkron_id]
        exact hprod
      have hp0 : ∀ i : MΦ.positiveSupport ψ, 0 ≤ (MΦ.branchWeight ψ i.1 : ℝ) :=
        fun i => NNReal.coe_nonneg _
      have hp1 : (∑ i : MΦ.positiveSupport ψ,
          (MΦ.branchWeight ψ i.1 : ℝ)) = 1 := by
        have hh := congrArg (fun r : NNReal => (r : ℝ))
          (MΦ.sum_positiveSupport_branchWeight_eq_one ψ)
        simpa using hh
      have hρ : ∀ i : MΦ.positiveSupport ψ, (ρ i).matrix = φ.state.matrix :=
        fun i => state_matrix_eq_of_sum_smul_eq_pure
          (fun j : MΦ.positiveSupport ψ => (MΦ.branchWeight ψ j.1 : ℝ))
          hp0 hp1 ρ φ hsum i i.2
      have hbob : ∀ i : MΦ.positiveSupport ψ,
          bobRefinedAveragePrefix MΨ (MΦ.normalizedBranch ψ i) k =
            schmidtPrefix φ k := by
        intro i
        apply bobRefinedAveragePrefix_eq_of_pure MΨ (MΦ.normalizedBranch ψ i) φ
        simpa [ρ, MΨ, Channel.applyState, Channel.prod, FiniteInstrument.ofChannel] using hρ i
      calc
        (MultiRoundLOCC.terminal Φ Ψ).averagePrefix ψ k =
            ∑ i : MΦ.positiveSupport ψ,
              (MΦ.branchWeight ψ i.1 : ℝ) *
                bobRefinedAveragePrefix MΨ (MΦ.normalizedBranch ψ i) k := rfl
        _ = ∑ i : MΦ.positiveSupport ψ,
              (MΦ.branchWeight ψ i.1 : ℝ) * schmidtPrefix φ k := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [hbob i]
        _ = schmidtPrefix φ k := by
          rw [← Finset.sum_mul, hp1, one_mul]
  | alice M cost next ih =>
      have hreal : (instrumentChannel (M.prodIdRight)
          (fun r => (next r).realization)).map ψ.state.matrix = φ.state.matrix := by
        simpa only [MultiRoundLOCC.realization] using h
      have hdecomp := instrumentChannel_prodIdRight_map_eq_sum_positive M
        (fun r => (next r).realization) ψ
      let ρ := fun i : M.positiveSupport ψ =>
        (next i.1.1).realization.applyState (M.normalizedBranch ψ i).state
      have hsum : (∑ i : M.positiveSupport ψ,
          (M.branchWeight ψ i.1 : ℝ) • (ρ i).matrix) = φ.state.matrix := by
        exact hdecomp.symm.trans hreal
      have hp0 : ∀ i : M.positiveSupport ψ, 0 ≤ (M.branchWeight ψ i.1 : ℝ) :=
        fun i => NNReal.coe_nonneg _
      have hp1 : (∑ i : M.positiveSupport ψ,
          (M.branchWeight ψ i.1 : ℝ)) = 1 := by
        have hh := congrArg (fun r : NNReal => (r : ℝ))
          (M.sum_positiveSupport_branchWeight_eq_one ψ)
        simpa using hh
      have hρ : ∀ i : M.positiveSupport ψ, (ρ i).matrix = φ.state.matrix :=
        fun i => state_matrix_eq_of_sum_smul_eq_pure
          (fun j : M.positiveSupport ψ => (M.branchWeight ψ j.1 : ℝ))
          hp0 hp1 ρ φ hsum i i.2
      have hcont : ∀ i : M.positiveSupport ψ,
          (next i.1.1).averagePrefix (M.normalizedBranch ψ i) k =
            schmidtPrefix φ k := by
        intro i
        apply ih i.1.1 (M.normalizedBranch ψ i) φ
        exact hρ i
      calc
        (MultiRoundLOCC.alice M cost next).averagePrefix ψ k =
            ∑ i : M.positiveSupport ψ,
              (M.branchWeight ψ i.1 : ℝ) *
                (next i.1.1).averagePrefix (M.normalizedBranch ψ i) k := rfl
        _ = ∑ i : M.positiveSupport ψ,
              (M.branchWeight ψ i.1 : ℝ) * schmidtPrefix φ k := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [hcont i]
        _ = schmidtPrefix φ k := by
          rw [← Finset.sum_mul, hp1, one_mul]
  | bob M cost next ih =>
      have hreal : (instrumentChannel (prodIdLeft M)
          (fun r => (next r).realization)).map ψ.state.matrix = φ.state.matrix := by
        simpa only [MultiRoundLOCC.realization] using h
      have hdecomp := instrumentChannel_prodIdLeft_map_eq_sum_positive M
        (fun r => (next r).realization) ψ
      let ρ := fun i : bobRefinedSupport M ψ =>
        (next i.1.1).realization.applyState (bobRefinedBranch M ψ i).state
      have hsum : (∑ i : bobRefinedSupport M ψ,
          (bobRefinedWeight M ψ i.1 : ℝ) • (ρ i).matrix) = φ.state.matrix := by
        exact hdecomp.symm.trans hreal
      have hp0 : ∀ i : bobRefinedSupport M ψ, 0 ≤ (bobRefinedWeight M ψ i.1 : ℝ) :=
        fun i => NNReal.coe_nonneg _
      have hp1 : (∑ i : bobRefinedSupport M ψ,
          (bobRefinedWeight M ψ i.1 : ℝ)) = 1 :=
        sum_bobRefinedPositiveWeight_eq_one M ψ
      have hρ : ∀ i : bobRefinedSupport M ψ, (ρ i).matrix = φ.state.matrix :=
        fun i => state_matrix_eq_of_sum_smul_eq_pure
          (fun j : bobRefinedSupport M ψ => (bobRefinedWeight M ψ j.1 : ℝ))
          hp0 hp1 ρ φ hsum i i.2
      have hcont : ∀ i : bobRefinedSupport M ψ,
          (next i.1.1).averagePrefix (bobRefinedBranch M ψ i) k =
            schmidtPrefix φ k := by
        intro i
        apply ih i.1.1 (bobRefinedBranch M ψ i) φ
        exact hρ i
      calc
        (MultiRoundLOCC.bob M cost next).averagePrefix ψ k =
            ∑ i : bobRefinedSupport M ψ,
              (bobRefinedWeight M ψ i.1 : ℝ) *
                (next i.1.1).averagePrefix (bobRefinedBranch M ψ i) k := rfl
        _ = ∑ i : bobRefinedSupport M ψ,
              (bobRefinedWeight M ψ i.1 : ℝ) * schmidtPrefix φ k := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [hcont i]
        _ = schmidtPrefix φ k := by
          rw [← Finset.sum_mul, hp1, one_mul]

/-- **Necessity of majorization for deterministic finite adaptive LOCC.** If an
explicit finite multi-round LOCC tree maps a pure state's density matrix
deterministically to a pure target, then the input Schmidt vector is majorized
by the target Schmidt vector. -/
theorem schmidtMajorizedBy_of_realization_map {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d]
    (P : MultiRoundLOCC a b c d) (ψ : PureVector (Prod a b))
    (φ : PureVector (Prod c d))
    (h : P.realization.map ψ.state.matrix = φ.state.matrix) :
    SchmidtMajorizedBy ψ φ := by
  intro k
  rw [← averagePrefix_eq_of_pure P ψ φ h k]
  exact averagePrefix_ge P ψ k

/-- State-form necessity: deterministic conversion of pure states by a finite
adaptive LOCC realization implies Schmidt majorization. -/
theorem schmidtMajorizedBy_of_applyState {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d]
    (P : MultiRoundLOCC a b c d) (ψ : PureVector (Prod a b))
    (φ : PureVector (Prod c d))
    (h : P.realization.applyState ψ.state = φ.state) :
    SchmidtMajorizedBy ψ φ := by
  apply schmidtMajorizedBy_of_realization_map P ψ φ
  simpa [Channel.applyState] using congrArg State.matrix h

end MultiRoundLOCC

/-- The adjoint of a unitary is a reference isometry. -/
def referenceIsometryOfUnitary {n : Type u} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : ReferenceIsometry n n where
  matrix := Matrix.conjTranspose (U : CMatrix n)
  isometry := by
    rw [Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U

/-- The eigenvector unitary diagonalizes a Hermitian matrix with the eigenvalues
in the same index order. -/
lemma conjTranspose_eigenvectorUnitary_mul_eq_diagonal {n : Type u} [Fintype n] [DecidableEq n]
    {A : CMatrix n} (hA : A.IsHermitian) :
    Matrix.conjTranspose (hA.eigenvectorUnitary : CMatrix n) * A *
        (hA.eigenvectorUnitary : CMatrix n) =
      Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) := by
  let U : Matrix.unitaryGroup n ℂ := hA.eigenvectorUnitary
  let D : CMatrix n := Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))
  have hspec : A = (U : CMatrix n) * D * (U⁻¹ : Matrix.unitaryGroup n ℂ) := by
    simpa [U, D, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply,
      Function.comp_def] using hA.spectral_theorem
  have hstarU : Matrix.conjTranspose (U : CMatrix n) * (U : CMatrix n) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Unitary.coe_star_mul_self U)
  have hUinvU : ((U⁻¹ : Matrix.unitaryGroup n ℂ) : CMatrix n) * (U : CMatrix n) = 1 := by
    simp
  have hcalc : Matrix.conjTranspose (U : CMatrix n) * A * (U : CMatrix n) = D := by
    calc
      Matrix.conjTranspose (U : CMatrix n) * A * (U : CMatrix n) =
          Matrix.conjTranspose (U : CMatrix n) *
            ((U : CMatrix n) * D * (U⁻¹ : Matrix.unitaryGroup n ℂ)) * (U : CMatrix n) := by
        rw [hspec]
      _ = (Matrix.conjTranspose (U : CMatrix n) * (U : CMatrix n)) * D *
            (((U⁻¹ : Matrix.unitaryGroup n ℂ) : CMatrix n) * (U : CMatrix n)) := by
        simp only [Matrix.mul_assoc]
      _ = D := by rw [hstarU, hUinvU]; simp
  simpa [U, D] using hcalc

/-- Conjugating a diagonal matrix by an injective basis embedding reindexes the
diagonal and pads all remaining positions with zero. -/
lemma ofInjective_diag_conj {α : Type u} {β : Type v} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (f : α → β) (hf : Function.Injective f)
    (d : α → ℂ) (dFin : β → ℂ)
    (hd : ∀ i, dFin (f i) = d i)
    (hzero : ∀ y, (∀ i, f i ≠ y) → dFin y = 0) :
    let E := (ReferenceIsometry.ofInjective f hf).matrix
    E * Matrix.diagonal d * Matrix.conjTranspose E = Matrix.diagonal dFin := by
  classical
  let E : Matrix β α ℂ := (ReferenceIsometry.ofInjective f hf).matrix
  have hE : ∀ y i, E y i = if y = f i then 1 else 0 := fun y i => rfl
  ext y z
  change (E * Matrix.diagonal d * Matrix.conjTranspose E) y z =
    Matrix.diagonal dFin y z
  have hL : (E * Matrix.diagonal d * Matrix.conjTranspose E) y z =
      ∑ i : α, (if y = f i then (if z = f i then d i else 0) else 0) := by
    calc
      (E * Matrix.diagonal d * Matrix.conjTranspose E) y z =
          ∑ i : α, (E * Matrix.diagonal d) y i * (Matrix.conjTranspose E) i z :=
        Matrix.mul_apply ..
      _ = ∑ i : α, (E y i * d i) * (Matrix.conjTranspose E) i z := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [show (E * Matrix.diagonal d) y i = E y i * d i from Matrix.mul_diagonal d E y i]
      _ = ∑ i : α, (E y i * d i) * (if z = f i then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Matrix.conjTranspose_apply, hE z i]
        by_cases hzw : z = f i <;> simp [hzw]
      _ = ∑ i : α, (if y = f i then (if z = f i then d i else 0) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [hE y i]
        by_cases hyw : y = f i <;> by_cases hzw : z = f i <;> simp [hyw, hzw]
  rw [hL, Matrix.diagonal_apply]
  by_cases hy : ∃ i, f i = y
  · obtain ⟨i0, hi0⟩ := hy
    subst y
    rw [Finset.sum_eq_single i0]
    · rw [ite_eq_left rfl]
      by_cases hz : z = f i0
      · subst z
        simp [hd i0]
      · have hzf : f i0 ≠ z := fun h => hz h.symm
        simp [hz, hzf]
    · intro i _ hii0
      have hne : f i0 ≠ f i := fun h => hii0 (hf h).symm
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ i0) hnot
  · have hny : ∀ i, f i ≠ y := fun i h => hy ⟨i, h⟩
    have hsum0 : (∑ i : α, (if y = f i then (if z = f i then d i else 0) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [ite_eq_right (fun h => hny i h.symm)]
    rw [hsum0, hzero y hny]
    by_cases hyz : y = z <;> simp [hyz]
/-- Every reference isometry extends to a CPTP channel on the same system that
left-inverts the isometry on its image. -/
lemma exists_coisometry_channel {n : Type u} {N : Type v} [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N] (a0 : n) (V : ReferenceIsometry n N) :
    ∃ Φ : Channel N n, ∀ X : CMatrix n,
      Φ.map (V.matrix * X * Matrix.conjTranspose V.matrix) = X := by
  classical
  let Vm : Matrix N n ℂ := V.matrix
  let P : Matrix N N ℂ := Vm * Matrix.conjTranspose Vm
  have hPherm : P.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hVstarV : Matrix.conjTranspose Vm * Vm = 1 := by
    simpa [Vm] using V.isometry
  have hPidem : P * P = P := by
    calc
      P * P = Vm * (Matrix.conjTranspose Vm * Vm) * Matrix.conjTranspose Vm := by
        simp only [P, Matrix.mul_assoc]
      _ = Vm * (1 : CMatrix n) * Matrix.conjTranspose Vm := by rw [hVstarV]
      _ = P := by simp [P]
  let R : Matrix N N ℂ := 1 - P
  have hRherm : R.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp [R, Matrix.conjTranspose_sub, hPherm.eq]
  have hRmul : R * R = R := by
    have h : (1 - P) * (1 - P) = 1 - P := by
      calc
        (1 - P) * (1 - P) = (1 : CMatrix N) * (1 - P) - P * (1 - P) := by
          rw [Matrix.sub_mul]
        _ = (1 - P) - (P - P * P) := by
          rw [Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
        _ = 1 - P := by rw [hPidem]; abel
    simpa [R] using h
  have hRpsd : R.PosSemidef := by
    have hpos := Matrix.posSemidef_conjTranspose_mul_self R
    have hRR : Matrix.conjTranspose R * R = R := by
      rw [hRherm.eq, hRmul]
    rwa [hRR] at hpos
  let S : Matrix N N ℂ := psdSqrt R
  have hSherm : S.IsHermitian := psdSqrt_isHermitian R
  have hSsq : S * S = R := psdSqrt_mul_self_of_posSemidef hRpsd
  have hRV : R * Vm = 0 := by
    dsimp [R, P]
    calc
      (1 - Vm * Matrix.conjTranspose Vm) * Vm =
          (1 : CMatrix N) * Vm - (Vm * Matrix.conjTranspose Vm) * Vm := by
        rw [Matrix.sub_mul]
      _ = Vm - Vm * (Matrix.conjTranspose Vm * Vm) := by
        rw [Matrix.one_mul, Matrix.mul_assoc]
      _ = Vm - Vm * (1 : CMatrix n) := by rw [hVstarV]
      _ = 0 := by rw [Matrix.mul_one, sub_self]
  have hSV : S * Vm = 0 := by
    ext i k
    have hcol : R *ᵥ (fun y : N => Vm y k) = 0 := by
      funext y
      have h := congrFun (congrFun hRV y) k
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h
    have hdot0 : star (fun y : N => Vm y k) ⬝ᵥ
        (R *ᵥ (fun y : N => Vm y k)) = 0 := by
      rw [hcol]
      simp [dotProduct]
    have hSSv : star (fun y : N => Vm y k) ⬝ᵥ
        (S *ᵥ (S *ᵥ (fun y : N => Vm y k))) = 0 := by
      have hvec : S *ᵥ (S *ᵥ (fun y : N => Vm y k)) =
          R *ᵥ (fun y : N => Vm y k) := by
        rw [Matrix.mulVec_mulVec, hSsq]
      rw [hvec]
      exact hdot0
    have hss : star (S *ᵥ (fun y : N => Vm y k)) ⬝ᵥ
        (S *ᵥ (fun y : N => Vm y k)) = 0 := by
      have hcomm := hSherm.star_dotProduct_mulVec_comm
        (fun y : N => Vm y k) (S *ᵥ (fun y : N => Vm y k))
      rw [← hcomm]
      rw [show (star (fun y : N => Vm y k)) ⬝ᵥ
          (S *ᵥ (S *ᵥ (fun y : N => Vm y k))) = 0 from hSSv, star_zero]
    have hzero := (dotProduct_star_self_eq_zero).mp hss
    have hentry : (S * Vm) i k = (S *ᵥ (fun y : N => Vm y k)) i := rfl
    rw [hentry, hzero]
    rfl
  let K : Option N → Matrix n N ℂ
    | none => Matrix.conjTranspose Vm
    | some j => fun x y => if x = a0 then S j y else 0
  have hnone_mat : Matrix.conjTranspose (K none) * (1 : CMatrix n) * K none = P := by
    simp [K, P, Vm]
  have hsome_mat : (∑ j : N,
      Matrix.conjTranspose (K (some j)) * (1 : CMatrix n) * K (some j)) = R := by
    calc
      (∑ j : N, Matrix.conjTranspose (K (some j)) * (1 : CMatrix n) * K (some j)) =
          ∑ j : N, Matrix.conjTranspose (K (some j)) * K (some j) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [Matrix.mul_one]
      _ = Matrix.conjTranspose S * S := by
        ext y z
        rw [Matrix.sum_apply, Matrix.mul_apply]
        change (∑ j : N, (Matrix.conjTranspose (K (some j)) * K (some j)) y z) =
          ∑ j : N, star (S j y) * S j z
        refine Finset.sum_congr rfl ?_
        intro j _
        let Ksj : Matrix n N ℂ := fun x y => if x = a0 then S j y else 0
        have hKsj : K (some j) = Ksj := by
          funext x y
          simp [Ksj, K]
        rw [hKsj]
        have hprod : (Matrix.conjTranspose Ksj * Ksj) y z =
            ∑ x : n, (Matrix.conjTranspose Ksj) y x * Ksj x z :=
          Matrix.mul_apply ..
        rw [hprod]
        have hterm : ∀ x : n, (Matrix.conjTranspose Ksj) y x * Ksj x z =
            (if x = a0 then star (S j y) else 0) *
              (if x = a0 then S j z else 0) := by
          intro x
          rw [Matrix.conjTranspose_apply]
          by_cases hx : x = a0 <;> simp [Ksj, hx]
        calc
          (∑ x : n, (Matrix.conjTranspose Ksj) y x * Ksj x z) =
              ∑ x : n, (if x = a0 then star (S j y) else 0) *
                (if x = a0 then S j z else 0) :=
            Finset.sum_congr rfl fun x _ => hterm x
          _ = star (S j y) * S j z := by
            rw [Finset.sum_eq_single a0]
            · simp
            · intro x _ hx
              simp [hx]
            · intro hnot
              exact absurd (Finset.mem_univ a0) hnot
      _ = S * S := by rw [hSherm.eq]
      _ = R := hSsq
  have hTP : MatrixMap.krausAdjoint K (1 : CMatrix n) = 1 := by
    unfold MatrixMap.krausAdjoint
    rw [Fintype.sum_option]
    rw [hnone_mat, hsome_mat]
    simp [R, P]
  let Φ : Channel N n := channelOfKraus K hTP
  refine ⟨Φ, ?_⟩
  intro X
  let Y : CMatrix N := Vm * X * Matrix.conjTranspose Vm
  have hKjV : ∀ j : N, K (some j) * Vm = 0 := by
    intro j
    ext x k
    have h1 : K (some j) x = if x = a0 then fun y : N => S j y else 0 := by
      funext y
      simp only [K]
      split_ifs <;> simp
    rw [Matrix.mul_apply]
    by_cases hx : x = a0
    · have hsum : (∑ y : N, K (some j) x y * Vm y k) =
          ∑ y : N, S j y * Vm y k := by
        refine Finset.sum_congr rfl ?_
        intro y _
        simp [K, hx]
      rw [hsum]
      have hSVentry := congrFun (congrFun hSV j) k
      simpa [Matrix.mul_apply] using hSVentry
    · have hsum0 : (∑ y : N, K (some j) x y * Vm y k) = 0 := by
        apply Finset.sum_eq_zero
        intro y _
        simp [K, hx]
      rw [hsum0]
      simp
  have hKY : ∀ j : N, K (some j) * Y * Matrix.conjTranspose (K (some j)) = 0 := by
    intro j
    have hKY0 : K (some j) * Y = 0 := by
      calc
        K (some j) * Y = (K (some j) * Vm) * X * Matrix.conjTranspose Vm := by
          simp only [Y, Matrix.mul_assoc]
        _ = 0 := by rw [hKjV j]; simp
    calc
      K (some j) * Y * Matrix.conjTranspose (K (some j)) =
          (K (some j) * Y) * Matrix.conjTranspose (K (some j)) := rfl
      _ = 0 := by rw [hKY0]; simp
  change (∑ k : Option N, K k * Y * Matrix.conjTranspose (K k)) = X
  rw [Fintype.sum_option]
  have hnone : K none * Y * Matrix.conjTranspose (K none) = X := by
    dsimp [K, Y, Vm]
    calc
      Matrix.conjTranspose V.matrix *
            (V.matrix * X * Matrix.conjTranspose V.matrix) *
            Matrix.conjTranspose (Matrix.conjTranspose V.matrix) =
          (Matrix.conjTranspose V.matrix * V.matrix) * X *
            (Matrix.conjTranspose V.matrix * V.matrix) := by
        simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = X := by
        rw [show Matrix.conjTranspose V.matrix * V.matrix = 1 from V.isometry]
        simp
  simp only [hnone, hKY, Finset.sum_const_zero, add_zero]

/-- The canonical one-way protocol associated with any majorization of two
probability vectors on `Fin N`, realized on canonical diagonal pure amplitudes. -/
theorem exists_canonicalProtocol_of_majorizes {N : ℕ} {lam mu : Fin N → ℝ}
    (i0 : Fin N) (hlam0 : ∀ i, 0 ≤ lam i) (hmu0 : ∀ i, 0 ≤ mu i)
    (hmaj : QIT.Majorizes mu lam) :
    ∃ (w : Equiv.Perm (Fin N) → ℝ) (P : MultiRoundLOCC (Fin N) (Fin N) (Fin N) (Fin N)),
      (∀ π, 0 ≤ w π) ∧ (∑ π, w π = 1) ∧
        P.realization.map (rankOneMatrix (diagAmp lam)) = rankOneMatrix (diagAmp mu) := by
  obtain ⟨w, hw0, hw1, hlam⟩ := exists_perm_weights_of_majorizes hmaj
  exact ⟨w, canonicalProtocol i0 hw0 hmu0 hlam0 hlam, hw0, hw1,
    canonicalProtocol_realization_action i0 hw0 hw1 hmu0 hlam0 hlam⟩


/-- Any finite bipartite pure state can be transported by local isometries to
its canonical diagonal form on a sufficiently large square register `Fin N`,
with the padded sorted Schmidt probabilities as diagonal entries. -/
lemma exists_diag_transport {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : PureVector (Prod a b)) {N : ℕ}
    (ha : Fintype.card a ≤ N) (hb : Fintype.card b ≤ N) :
    ∃ (VA : ReferenceIsometry a (Fin N)) (VB : ReferenceIsometry b (Fin N)),
      (VA.applyPureVector (VB.applyPureVectorRight ψ)).amp =
        diagAmp (fun j : Fin N =>
          if j.val < Fintype.card b then schmidtProb ψ j.val else 0) := by
  classical
  let ρB : State b := ψ.state.marginalB
  let hB : ρB.matrix.IsHermitian := ρB.pos.isHermitian
  let e : b ≃ Fin (Fintype.card b) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card b))).symm
  let f : b → Fin N := fun i =>
    ⟨(e i).val, lt_of_lt_of_le (e i).isLt hb⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply e.injective
    apply Fin.ext
    exact congrArg (fun x : Fin N => x.val) hij
  let Eb : ReferenceIsometry b (Fin N) := ReferenceIsometry.ofInjective f hf
  let U : Matrix.unitaryGroup b ℂ := hB.eigenvectorUnitary
  let UB : ReferenceIsometry b b := referenceIsometryOfUnitary U
  let VB : ReferenceIsometry b (Fin N) := Eb.comp UB
  let lam : Fin N → ℝ := fun j =>
    if h : j.val < Fintype.card b then schmidtProb ψ j.val else 0
  let lamC : Fin N → ℂ := fun j => ((lam j : ℝ) : ℂ)
  let db : b → ℂ := fun i => ((hB.eigenvalues i : ℝ) : ℂ)
  have hlam0 : ∀ j : Fin N, 0 ≤ lam j := by
    intro j
    dsimp [lam]
    split_ifs with h
    · exact schmidtProb_nonneg ψ j.val
    · exact le_rfl
  have hd : ∀ i : b, lamC (f i) = db i := by
    intro i
    have hlt : (f i).val < Fintype.card b := (e i).isLt
    have hlam : lam (f i) = hB.eigenvalues i := by
      have hlamf : lam (f i) = schmidtProb ψ (f i).val := by
        unfold lam
        exact dite_eq_left hlt
      have hsch : schmidtProb ψ (f i).val =
          hB.eigenvalues₀ ⟨(f i).val, hlt⟩ := by
        unfold schmidtProb
        exact dite_eq_left hlt
      have hfin : (⟨(f i).val, hlt⟩ : Fin (Fintype.card b)) = e i := by
        apply Fin.ext
        rfl
      rw [hlamf, hsch, hfin]
      rfl
    dsimp [lamC, db]
    rw [hlam]
  have hzero : ∀ y : Fin N, (∀ i : b, f i ≠ y) → lamC y = 0 := by
    intro y hy
    dsimp [lamC, lam]
    by_cases hlt : y.val < Fintype.card b
    · exfalso
      let iy : b := e.symm ⟨y.val, hlt⟩
      have hfy : f iy = y := by
        apply Fin.ext
        dsimp [f, iy]
        simp
      exact hy iy hfy
    · simp [hlt]
  have hVBmat : VB.matrix = Eb.matrix * Matrix.conjTranspose (U : CMatrix b) := by
    simp [VB, ReferenceIsometry.comp, UB, referenceIsometryOfUnitary]
  have hdiagU : Matrix.conjTranspose (U : CMatrix b) * ρB.matrix * (U : CMatrix b) =
      Matrix.diagonal db := by
    dsimp [U, db, hB, ρB]
    exact conjTranspose_eigenvectorUnitary_mul_eq_diagonal (ψ.state.marginalB.pos.isHermitian)
  have hVB_spec : VB.matrix * ρB.matrix * Matrix.conjTranspose VB.matrix =
      Eb.matrix * Matrix.diagonal db * Matrix.conjTranspose Eb.matrix := by
    rw [hVBmat]
    have hconj : Matrix.conjTranspose
        (Eb.matrix * Matrix.conjTranspose (U : CMatrix b)) =
        (U : CMatrix b) * Matrix.conjTranspose Eb.matrix := by
      simp [Matrix.conjTranspose_mul]
    rw [hconj]
    calc
      (Eb.matrix * Matrix.conjTranspose (U : CMatrix b)) * ρB.matrix *
            ((U : CMatrix b) * Matrix.conjTranspose Eb.matrix) =
          Eb.matrix * (Matrix.conjTranspose (U : CMatrix b) * ρB.matrix *
            (U : CMatrix b)) * Matrix.conjTranspose Eb.matrix := by
        simp only [Matrix.mul_assoc]
      _ = Eb.matrix * Matrix.diagonal db * Matrix.conjTranspose Eb.matrix := by
        rw [hdiagU]
  have hEdiag := ofInjective_diag_conj (α := b) (β := Fin N) f hf db lamC hd hzero
  have hdiag : (VB.applyPureVectorRight ψ).state.marginalB.matrix =
      Matrix.diagonal lamC := by
    let ψB := VB.applyPureVectorRight ψ
    have hmarg : ψB.state.marginalB.matrix =
        VB.matrix * ρB.matrix * Matrix.conjTranspose VB.matrix := by
      have hψBmat : ψB.state.matrix =
          VB.applyMatrixRight ψ.state.matrix :=
        VB.rankOne_applyPureVectorRight ψ
      calc
        ψB.state.marginalB.matrix =
            partialTraceA (a := a) (b := Fin N) ψB.state.matrix := rfl
        _ = partialTraceA (a := a) (b := Fin N)
              (VB.applyMatrixRight ψ.state.matrix) := by rw [hψBmat]
        _ = VB.matrix * partialTraceA (a := a) (b := b) ψ.state.matrix *
              Matrix.conjTranspose VB.matrix := by
          rw [VB.partialTraceA_applyMatrixRight]
        _ = VB.matrix * ρB.matrix * Matrix.conjTranspose VB.matrix := rfl
    have hEdiag' : Eb.matrix * Matrix.diagonal db * Matrix.conjTranspose Eb.matrix =
        Matrix.diagonal lamC := by
      simpa [Eb] using hEdiag
    rw [hmarg, hVB_spec, hEdiag']
  let ψB : PureVector (Prod a (Fin N)) := VB.applyPureVectorRight ψ
  let Aamp : Matrix (Fin N) a ℂ := ψB.amplitudeMatrix
  let Dmat : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.diagonal (fun j => ((Real.sqrt (lam j) : ℝ) : ℂ))
  have hpurB : ψB.Purifies ψB.state.marginalB := by
    rw [PureVector.purifies_iff, State.marginalB_matrix]
  have hAgram : Aamp * Matrix.conjTranspose Aamp = ψB.state.marginalB.matrix :=
    PureVector.purifies_amplitudeMatrix_mul_conjTranspose_eq hpurB
  have hDgram : Dmat * Matrix.conjTranspose Dmat = Matrix.diagonal lamC := by
    dsimp [Dmat, lamC]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    have hc : ((Real.sqrt (lam j) : ℝ) : ℂ) *
        star (((Real.sqrt (lam j) : ℝ) : ℂ)) = ((lam j : ℝ) : ℂ) := by
      have hmul : Real.sqrt (lam j) * Real.sqrt (lam j) = lam j :=
        Real.mul_self_sqrt (hlam0 j)
      have := congrArg (fun r : ℝ => (r : ℂ)) hmul
      simpa [Complex.star_def, Complex.conj_ofReal] using this
    exact hc
  have hGram : Aamp * Matrix.conjTranspose Aamp = Dmat * Matrix.conjTranspose Dmat := by
    rw [hAgram, hdiag, hDgram]
  have hcardA : Fintype.card a ≤ Fintype.card (Fin N) := by simpa using ha
  obtain ⟨VA, hVA⟩ := ReferenceIsometry.exists_eq_mul_transpose_of_mul_conjTranspose_eq
    (A := Aamp) (B := Dmat) hGram hcardA
  refine ⟨VA, VB, ?_⟩
  let ψDiag : PureVector (Prod (Fin N) (Fin N)) := VA.applyPureVector ψB
  have hAmpMat : ∀ x i : Fin N, ψDiag.amp (i, x) = Dmat x i := by
    intro x i
    have hp := congrFun (congrFun hVA x) i
    rw [hp]
    simp [ψDiag, ψB, Aamp, PureVector.amplitudeMatrix,
      ReferenceIsometry.applyPureVector_amp, ReferenceIsometry.applyAmp, Matrix.mul_apply,
      Matrix.transpose, Matrix.mulVec, dotProduct, mul_comm]
  funext z
  change ψDiag.amp z = diagAmp lam z
  have hz : ψDiag.amp z = Dmat z.2 z.1 := by
    simpa using hAmpMat z.2 z.1
  rw [hz]
  simp [Dmat, diagAmp, Matrix.diagonal_apply]
  by_cases h : z.1 = z.2 <;> simp [h, eq_comm]


/-- A reference isometry regarded as a CPTP channel with a single Kraus
operator. -/
def isometryChannel {a : Type u} {b : Type v} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (V : ReferenceIsometry a b) : Channel a b :=
  channelOfKraus (fun _ : Unit => V.matrix) (by
    unfold MatrixMap.krausAdjoint
    simp [V.isometry])

lemma isometryChannel_map_eq_conj {a : Type u} {b : Type v}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (V : ReferenceIsometry a b) (X : CMatrix a) :
    (isometryChannel V).map X =
      V.matrix * X * Matrix.conjTranspose V.matrix := by
  simp [isometryChannel, channelOfKraus, MatrixMap.ofKraus]

lemma isometryChannel_prod_id_map_pure {r : Type u} {r' : Type v} {a : Type w}
    [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
    [Fintype a] [DecidableEq a]
    (V : ReferenceIsometry r r') (ψ : PureVector (Prod r a)) :
    ((isometryChannel V).prod (Channel.idChannel a)).map ψ.state.matrix =
      (V.applyPureVector ψ).state.matrix := by
  classical
  have h := FiniteInstrument.sum_rankOne_bilocalPostAmplitude_eq_kron_ofKraus
    (A := r) (A' := r') (B := a) (R := a)
    (κA := Unit) (κB := Unit)
    (KA := fun _ : Unit => V.matrix)
    (KB := fun _ : Unit => (1 : CMatrix a))
    (v := ψ.amp)
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.univ_unit, Finset.sum_singleton] at h
  have hfun : (fun x : Prod r' a => ∑ r0 : r, ∑ a0 : a,
        V.matrix x.1 r0 * (1 : CMatrix a) x.2 a0 * ψ.amp (r0, a0)) =
      V.applyAmp ψ.amp := by
    funext x
    simp [ReferenceIsometry.applyAmp, Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [hfun] at h
  calc
    ((isometryChannel V).prod (Channel.idChannel a)).map ψ.state.matrix =
        MatrixMap.kron (MatrixMap.ofKraus (fun _ : Unit => V.matrix))
          (MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix a)))
          (rankOneMatrix ψ.amp) := by
      simp [isometryChannel, channelOfKraus, Channel.prod, Channel.idChannel,
        PureVector.state_matrix]
    _ = rankOneMatrix (V.applyAmp ψ.amp) := h.symm
    _ = (V.applyPureVector ψ).state.matrix := by
      rw [PureVector.state_matrix]
      rfl

lemma idChannel_prod_isometryChannel_map_pure {a : Type w} {r : Type u} {r' : Type v}
    [Fintype a] [DecidableEq a] [Fintype r] [DecidableEq r]
    [Fintype r'] [DecidableEq r']
    (V : ReferenceIsometry r r') (ψ : PureVector (Prod a r)) :
    ((Channel.idChannel a).prod (isometryChannel V)).map ψ.state.matrix =
      (V.applyPureVectorRight ψ).state.matrix := by
  classical
  have h := FiniteInstrument.sum_rankOne_bilocalPostAmplitude_eq_kron_ofKraus
    (A := a) (A' := a) (B := r') (R := r)
    (κA := Unit) (κB := Unit)
    (KA := fun _ : Unit => (1 : CMatrix a))
    (KB := fun _ : Unit => V.matrix)
    (v := ψ.amp)
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.univ_unit, Finset.sum_singleton] at h
  have hfun : (fun x : Prod a r' => ∑ a0 : a, ∑ r0 : r,
        (1 : CMatrix a) x.1 a0 * V.matrix x.2 r0 * ψ.amp (a0, r0)) =
      V.applyAmpRight ψ.amp := by
    funext x
    simp [ReferenceIsometry.applyAmpRight, Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [hfun] at h
  calc
    ((Channel.idChannel a).prod (isometryChannel V)).map ψ.state.matrix =
        MatrixMap.kron (MatrixMap.ofKraus (fun _ : Unit => (1 : CMatrix a)))
          (MatrixMap.ofKraus (fun _ : Unit => V.matrix))
          (rankOneMatrix ψ.amp) := by
      simp [isometryChannel, channelOfKraus, Channel.prod, Channel.idChannel,
        PureVector.state_matrix]
    _ = rankOneMatrix (V.applyAmpRight ψ.amp) := h.symm
    _ = (V.applyPureVectorRight ψ).state.matrix := by
      rw [PureVector.state_matrix]
      rfl

lemma prod_apply_eq_sequential {a : Type u} {b : Type v} {c : Type w} {d : Type x}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : Channel a c) (Ψ : Channel b d) (X : CMatrix (Prod a b)) :
    (Φ.prod Ψ).map X =
      MatrixMap.kron Φ.map (Channel.idChannel d).map
        (MatrixMap.kron (Channel.idChannel a).map Ψ.map X) := by
  change MatrixMap.kron Φ.map Ψ.map X =
    MatrixMap.kron Φ.map (Channel.idChannel d).map
      (MatrixMap.kron (Channel.idChannel a).map Ψ.map X)
  rw [MatrixMap.kron_comp_apply_general Φ.map (Channel.idChannel d).map
    (Channel.idChannel a).map Ψ.map X]
  simp only [Channel.idChannel_map_eq_linearMap_id, LinearMap.comp_id,
    LinearMap.id_comp]

lemma kron_idChannel_idChannel_apply {c : Type u} {d : Type v}
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (X : CMatrix (Prod c d)) :
    MatrixMap.kron (Channel.idChannel c).map (Channel.idChannel d).map X = X := by
  ext x y
  rw [MatrixMap.kron_idChannel_apply_slice (Φ := (Channel.idChannel c).map) X x y]
  simp [Channel.idChannel, MatrixMap.ofKraus]


lemma prod_apply_eq_sequential_bob {a : Type u} {b : Type v} {c : Type w} {d : Type x}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : Channel a c) (Ψ : Channel b d) (X : CMatrix (Prod a b)) :
    (Φ.prod Ψ).map X =
      MatrixMap.kron (Channel.idChannel c).map Ψ.map
        (MatrixMap.kron Φ.map (Channel.idChannel b).map X) := by
  change MatrixMap.kron Φ.map Ψ.map X =
    MatrixMap.kron (Channel.idChannel c).map Ψ.map
      (MatrixMap.kron Φ.map (Channel.idChannel b).map X)
  rw [MatrixMap.kron_comp_apply_general (Channel.idChannel c).map Ψ.map
    Φ.map (Channel.idChannel b).map X]
  simp only [Channel.idChannel_map_eq_linearMap_id, LinearMap.comp_id,
    LinearMap.id_comp]

lemma coisometry_comp_isometryChannel_map {n : Type u} {N : Type v}
    [Fintype n] [DecidableEq n] [Fintype N] [DecidableEq N]
    (V : ReferenceIsometry n N) (Φ : Channel N n)
    (hΦ : ∀ X : CMatrix n,
      Φ.map (V.matrix * X * Matrix.conjTranspose V.matrix) = X) :
    Φ.map.comp (isometryChannel V).map = (Channel.idChannel n).map := by
  apply LinearMap.ext
  intro X
  change Φ.map ((isometryChannel V).map X) = (Channel.idChannel n).map X
  rw [isometryChannel_map_eq_conj V X, hΦ X]
  simp [Channel.idChannel, MatrixMap.ofKraus]

lemma prod_coisometry_inverse_apply {c : Type u} {d : Type v} {N : Type w}
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype N] [DecidableEq N]
    (WA : ReferenceIsometry c N) (WB : ReferenceIsometry d N)
    (Apost : Channel N c) (Bpost : Channel N d)
    (hA : ∀ X : CMatrix c,
      Apost.map (WA.matrix * X * Matrix.conjTranspose WA.matrix) = X)
    (hB : ∀ X : CMatrix d,
      Bpost.map (WB.matrix * X * Matrix.conjTranspose WB.matrix) = X)
    (X : CMatrix (Prod c d)) :
    (Apost.prod Bpost).map
      (((isometryChannel WA).prod (isometryChannel WB)).map X) = X := by
  have hAid := coisometry_comp_isometryChannel_map WA Apost hA
  have hBid := coisometry_comp_isometryChannel_map WB Bpost hB
  calc
    (Apost.prod Bpost).map
        (((isometryChannel WA).prod (isometryChannel WB)).map X) =
        MatrixMap.kron Apost.map Bpost.map
          (MatrixMap.kron (isometryChannel WA).map (isometryChannel WB).map X) := rfl
    _ = MatrixMap.kron (Apost.map.comp (isometryChannel WA).map)
          (Bpost.map.comp (isometryChannel WB).map) X := by
        rw [MatrixMap.kron_comp_apply_general]
    _ = MatrixMap.kron (Channel.idChannel c).map (Channel.idChannel d).map X := by
        rw [hAid, hBid]
    _ = X := kron_idChannel_idChannel_apply X

lemma transport_channels_forward {a : Type u} {b : Type v} {N : ℕ}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : PureVector (Prod a b))
    (VA : ReferenceIsometry a (Fin N)) (VB : ReferenceIsometry b (Fin N))
    {lam : Fin N → ℝ}
    (hAmp : (VA.applyPureVector (VB.applyPureVectorRight ψ)).amp = diagAmp lam) :
    ((isometryChannel VA).prod (isometryChannel VB)).map ψ.state.matrix =
      rankOneMatrix (diagAmp lam) := by
  let ψB := VB.applyPureVectorRight ψ
  have hseq := prod_apply_eq_sequential (isometryChannel VA) (isometryChannel VB)
    ψ.state.matrix
  have hright : MatrixMap.kron (Channel.idChannel a).map
      (isometryChannel VB).map ψ.state.matrix = ψB.state.matrix := by
    change ((Channel.idChannel a).prod (isometryChannel VB)).map ψ.state.matrix =
      (VB.applyPureVectorRight ψ).state.matrix
    exact idChannel_prod_isometryChannel_map_pure VB ψ
  have hleft : MatrixMap.kron (isometryChannel VA).map
      (Channel.idChannel (Fin N)).map ψB.state.matrix =
      (VA.applyPureVector ψB).state.matrix := by
    change ((isometryChannel VA).prod (Channel.idChannel (Fin N))).map
      (VB.applyPureVectorRight ψ).state.matrix =
        (VA.applyPureVector (VB.applyPureVectorRight ψ)).state.matrix
    exact isometryChannel_prod_id_map_pure VA ψB
  rw [hseq, hright, hleft, PureVector.state_matrix, hAmp]


/-- **Sufficiency of majorization for deterministic finite adaptive LOCC.**
Every majorization between finite bipartite pure states is realized by an
explicit finite multi-round LOCC protocol. -/
theorem exists_multiRoundLOCC_of_schmidtMajorizedBy {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (ψ : PureVector (Prod a b)) (φ : PureVector (Prod c d))
    (h : SchmidtMajorizedBy ψ φ) :
    ∃ P : MultiRoundLOCC a b c d,
      P.maxBellCost = 0 ∧ P.realization.applyState ψ.state = φ.state := by
  classical
  let N : ℕ := Fintype.card a + Fintype.card b + Fintype.card c +
    Fintype.card d + 1
  have ha : Fintype.card a ≤ N := by dsimp [N]; omega
  have hb : Fintype.card b ≤ N := by dsimp [N]; omega
  have hc : Fintype.card c ≤ N := by dsimp [N]; omega
  have hd : Fintype.card d ≤ N := by dsimp [N]; omega
  let lam : Fin N → ℝ := fun j =>
    if hj : j.val < Fintype.card b then schmidtProb ψ j.val else 0
  let mu : Fin N → ℝ := fun j =>
    if hj : j.val < Fintype.card d then schmidtProb φ j.val else 0
  have hlam_eq : lam = fun j : Fin N => schmidtProb ψ j.val := by
    funext j
    dsimp [lam]
    by_cases hj : j.val < Fintype.card b
    · simp [hj]
    · have hzero : schmidtProb ψ j.val = 0 :=
        schmidtProb_eq_zero_of_card_le ψ (Nat.le_of_not_lt hj)
      simp [hj, hzero]
  have hmu_eq : mu = fun j : Fin N => schmidtProb φ j.val := by
    funext j
    dsimp [mu]
    by_cases hj : j.val < Fintype.card d
    · simp [hj]
    · have hzero : schmidtProb φ j.val = 0 :=
        schmidtProb_eq_zero_of_card_le φ (Nat.le_of_not_lt hj)
      simp [hj, hzero]
  have hlam0 : ∀ j : Fin N, 0 ≤ lam j := by
    intro j
    dsimp [lam]
    split_ifs with hj
    · exact schmidtProb_nonneg ψ j.val
    · exact le_rfl
  have hmu0 : ∀ j : Fin N, 0 ≤ mu j := by
    intro j
    dsimp [mu]
    split_ifs with hj
    · exact schmidtProb_nonneg φ j.val
    · exact le_rfl
  have hmaj : QIT.Majorizes mu lam := by
    have h0 := (schmidtMajorizedBy_iff_majorizes_padded ψ φ hb hd).mp h
    rw [hlam_eq, hmu_eq]
    exact h0
  let i0 : Fin N := ⟨0, by dsimp [N]; omega⟩
  obtain ⟨w, hw0, hw1, hwlam⟩ := exists_perm_weights_of_majorizes hmaj
  let C : MultiRoundLOCC (Fin N) (Fin N) (Fin N) (Fin N) :=
    canonicalProtocol i0 hw0 hmu0 hlam0 hwlam
  have hC : C.realization.map (rankOneMatrix (diagAmp lam)) =
      rankOneMatrix (diagAmp mu) :=
    canonicalProtocol_realization_action i0 hw0 hw1 hmu0 hlam0 hwlam
  obtain ⟨VA, VB, hAmpψ⟩ := exists_diag_transport ψ ha hb
  obtain ⟨VA', VB', hAmpφ⟩ := exists_diag_transport φ hc hd
  have hAmpψ' : (VA.applyPureVector (VB.applyPureVectorRight ψ)).amp =
      diagAmp lam := by
    simpa [lam] using hAmpψ
  have hAmpφ' : (VA'.applyPureVector (VB'.applyPureVectorRight φ)).amp =
      diagAmp mu := by
    simpa [mu] using hAmpφ
  have hpreψ : ((isometryChannel VA).prod (isometryChannel VB)).map
      ψ.state.matrix = rankOneMatrix (diagAmp lam) :=
    transport_channels_forward ψ VA VB hAmpψ'
  have hpreφ : ((isometryChannel VA').prod (isometryChannel VB')).map
      φ.state.matrix = rankOneMatrix (diagAmp mu) :=
    transport_channels_forward φ VA' VB' hAmpφ'
  have hne_c : Nonempty c := φ.state.marginalA.nonempty
  have hne_d : Nonempty d := φ.state.marginalB.nonempty
  let a0c : c := Classical.choice hne_c
  let a0d : d := Classical.choice hne_d
  obtain ⟨Apost, hApost⟩ := exists_coisometry_channel a0c VA'
  obtain ⟨Bpost, hBpost⟩ := exists_coisometry_channel a0d VB'
  let Apre : Channel a (Fin N) := isometryChannel VA
  let Bpre : Channel b (Fin N) := isometryChannel VB
  let WApre : Channel c (Fin N) := isometryChannel VA'
  let WBpre : Channel d (Fin N) := isometryChannel VB'
  let P : MultiRoundLOCC a b c d :=
    (((C.prependAlice Apre).prependBob Bpre).postprocessAlice Apost).postprocessBob Bpost
  refine ⟨P, ?_, ?_⟩
  · simp [P, C, canonicalProtocol]
  · apply State.ext
    change P.realization.map ψ.state.matrix = φ.state.matrix
    dsimp only [P]
    rw [MultiRoundLOCC.postprocessBob_realization_map,
      MultiRoundLOCC.postprocessAlice_realization_map,
      MultiRoundLOCC.prependBob_realization_map,
      MultiRoundLOCC.prependAlice_realization_map]
    simp only [LinearMap.comp_apply]
    change MatrixMap.kron (Channel.idChannel c).map Bpost.map
      (MatrixMap.kron Apost.map (Channel.idChannel (Fin N)).map
        (C.realization.map
          (MatrixMap.kron Apre.map (Channel.idChannel (Fin N)).map
            (MatrixMap.kron (Channel.idChannel a).map Bpre.map ψ.state.matrix)))) =
      φ.state.matrix
    have hApre_seq : MatrixMap.kron Apre.map (Channel.idChannel (Fin N)).map
        (MatrixMap.kron (Channel.idChannel a).map Bpre.map ψ.state.matrix) =
        (Apre.prod Bpre).map ψ.state.matrix := by
      exact (prod_apply_eq_sequential Apre Bpre ψ.state.matrix).symm
    rw [hApre_seq]
    have hpre_eq : (Apre.prod Bpre).map ψ.state.matrix =
        rankOneMatrix (diagAmp lam) := by
      simpa [Apre, Bpre] using hpreψ
    rw [hpre_eq, hC]
    rw [← hpreφ]
    have hpost_seq := prod_apply_eq_sequential_bob Apost Bpost
      (((isometryChannel VA').prod (isometryChannel VB')).map φ.state.matrix)
    rw [← hpost_seq]
    exact prod_coisometry_inverse_apply VA' VB' Apost Bpost hApost hBpost φ.state.matrix


/-- Matrix form of sufficiency: an explicit finite adaptive LOCC realization
maps the input pure density matrix to the output pure density matrix. -/
theorem exists_multiRoundLOCC_map_of_schmidtMajorizedBy {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (ψ : PureVector (Prod a b)) (φ : PureVector (Prod c d))
    (h : SchmidtMajorizedBy ψ φ) :
    ∃ P : MultiRoundLOCC a b c d,
      P.maxBellCost = 0 ∧ P.realization.map ψ.state.matrix = φ.state.matrix := by
  obtain ⟨P, hP0, hP⟩ := exists_multiRoundLOCC_of_schmidtMajorizedBy ψ φ h
  refine ⟨P, hP0, ?_⟩
  simpa [Channel.applyState] using congrArg State.matrix hP

/-- **Nielsen's deterministic pure-state conversion theorem** for finite
adaptive multi-round LOCC without postselection or Bell resources: a pure state
`ψ` can be converted deterministically to a pure target `φ` by a zero-Bell-cost
finite adaptive LOCC tree if and only if the sorted Schmidt probability vector
of `ψ` is majorized by that of `φ`. -/
theorem nielsen_pureStateMajorization_iff {a b c d : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (ψ : PureVector (Prod a b)) (φ : PureVector (Prod c d)) :
    (∃ P : MultiRoundLOCC a b c d,
        P.maxBellCost = 0 ∧ P.realization.applyState ψ.state = φ.state) ↔
      SchmidtMajorizedBy ψ φ := by
  constructor
  · rintro ⟨P, _, hP⟩
    exact MultiRoundLOCC.schmidtMajorizedBy_of_applyState P ψ φ hP
  · intro h
    exact exists_multiRoundLOCC_of_schmidtMajorizedBy ψ φ h

end

end Decoupling.LOCC
