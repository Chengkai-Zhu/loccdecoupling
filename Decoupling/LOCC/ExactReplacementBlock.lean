import Decoupling.LOCC.ExactReplacement
import Decoupling.LOCC.EntanglementCost
import Decoupling.Converse.ForcedInsertion
import Mathlib.Basic.ENNReal.Inv

/-!
# Block repetitions and the exact Bell budget lower bound on entanglement cost

This file formalizes the block-repetition argument of Proposition
`sm:prop:exact` of the supplement, closing the remaining inequality of issue
#28:

* `schmidtNumber_reindex_prodCongr_le`: the Schmidt number is monotone under
  relabelling channels along product equivalences (proved by realizing the
  relabelling as a one-step adaptive LOCC protocol and applying the general
  LOCC monotonicity `schmidtNumber_realization_applyState_le`);
* `tensorPowerBipartite_add_reindex` and
  `schmidtNumber_tensorPowerBipartite_add_le`: the bipartite IID tensor power
  is, up to relabelling, the bipartite product of its blocks, so its Schmidt
  number is submultiplicative in the block length;
* `schmidtNumber_tensorPowerBipartite_zero` and
  `schmidtNumber_tensorPowerBipartite_mul_le`: the zeroth tensor power has
  Schmidt number one and equal block lengths multiply Schmidt numbers;
* `schmidtNumber_tensorPowerBipartite_le_two_pow_div_mul`: dividing `N` by a
  fixed block length `n` and rounding up gives the logarithmic upper bound
  `SN(ρ^⊗N) ≤ 2 ^ ((N / n) ⌈log₂ SN(ρ^⊗n)⌉ + ⌈log₂ SN(ρ^⊗(N % n))⌉)`;
* `entanglementCost_le_ceilLog2_schmidtNumber_div` and
  `n_mul_entanglementCost_le_ceilLog2_schmidtNumber`: for every `n ≥ 1`,
  `n · E_C(ρ) ≤ ⌈log₂ SN(ρ^⊗n)⌉`, by preparing each block exactly with
  `exists_compressedTeleportationProtocol` and absorbing the bounded remainder;
* `entanglementCost_le_exactBellBudget_div` and
  `n_mul_entanglementCost_le_exactBellBudget`: rewriting the ceiling by
  `exactBellBudget_eq_ceilLog2_schmidtNumber` yields the paper's bound
  `n E_C(ρ) ≤ b_n^exact` whenever the support of `ρ` contains a product
  vector.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix NNReal ENNReal Topology

open Filter QIT

namespace Decoupling.LOCC

noncomputable section

/-! ## Relabelling channels and Schmidt-number monotonicity -/

private theorem reindex_map_eq_submatrix
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (e : a ≃ b) (X : CMatrix a) :
    (Channel.reindex e).map X = X.submatrix e.symm e.symm := by
  ext i j
  have hmap : ((Channel.reindex e).map X) i j =
      ((ReferenceIsometry.ofEquiv e).matrix * X *
        Matrix.conjTranspose (ReferenceIsometry.ofEquiv e).matrix) i j :=
    congrFun (congrFun (MatrixMap.ofReferenceIsometry_apply
      (ReferenceIsometry.ofEquiv e) X) i) j
  refine hmap.trans ?_
  show (∑ y : a, (∑ x : a,
        (if i = e x then (1 : ℂ) else 0) * X x y) *
      (starRingEnd ℂ) (if j = e y then 1 else 0)) =
    X (e.symm i) (e.symm j)
  rw [Finset.sum_eq_single (e.symm j)]
  · rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro x _ hx
      have hne : i ≠ e x := by
        intro hi; apply hx; simp [hi]
      simp [hne]
    · simp
  · intro x _ hx
    have hne : j ≠ e x := by
      intro hj; apply hx; simp [hj]
    simp [hne]
  · simp

private theorem reindex_map_single
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (e : a ≃ b) (i j : a) :
    (Channel.reindex e).map (Matrix.single i j (1 : ℂ)) =
      Matrix.single (e i) (e j) (1 : ℂ) := by
  rw [reindex_map_eq_submatrix]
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

/-- The product of two relabelling channels is the relabelling along the
product equivalence. -/
theorem reindex_prod_eq_prodCongr
    {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (eA : a ≃ c) (eB : b ≃ d) :
    (Channel.reindex eA).prod (Channel.reindex eB) =
      Channel.reindex (Equiv.prodCongr eA eB) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single _ X, MatrixMap.map_eq_sum_single _ X]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rcases i with ⟨ia, ic⟩
  rcases j with ⟨ja, jc⟩
  change MatrixMap.kron (Channel.reindex eA).map (Channel.reindex eB).map
    (Matrix.single (ia, ic) (ja, jc) (1 : ℂ)) =
      (Channel.reindex (Equiv.prodCongr eA eB)).map
        (Matrix.single (ia, ic) (ja, jc) (1 : ℂ))
  rw [reindex_map_single]
  rw [show Matrix.single (ia, ic) (ja, jc) (1 : ℂ) =
      Matrix.kronecker (Matrix.single ia ja (1 : ℂ)) (Matrix.single ic jc (1 : ℂ)) by
    exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker, reindex_map_single,
    reindex_map_single]
  exact (single_prod_eq_kronecker_single _ _ _ _).symm

/-- The Schmidt number cannot increase under a relabelling along a product
equivalence. -/
theorem schmidtNumber_reindex_prodCongr_le
    {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (eA : a ≃ c) (eB : b ≃ d) (σ : State (Prod a b)) :
    schmidtNumber (σ.reindex (Equiv.prodCongr eA eB)) ≤ schmidtNumber σ := by
  have hreal :
      (MultiRoundLOCC.terminal (Channel.reindex eA) (Channel.reindex eB)).realization =
        Channel.reindex (Equiv.prodCongr eA eB) :=
    reindex_prod_eq_prodCongr eA eB
  have happly :
      (MultiRoundLOCC.terminal (Channel.reindex eA) (Channel.reindex eB)).realization.applyState σ =
        σ.reindex (Equiv.prodCongr eA eB) := by
    rw [hreal, Channel.reindex_applyState]
  rw [← happly]
  exact schmidtNumber_realization_applyState_le
    (MultiRoundLOCC.terminal (Channel.reindex eA) (Channel.reindex eB)) σ

/-! ## Entrywise form of the bipartite product -/

private lemma bipartiteProd_matrix_apply
    {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (ρ : State (Prod a b)) (τ : State (Prod c d))
    (x y : Prod (Prod a c) (Prod b d)) :
    (bipartiteProd ρ τ).matrix x y =
      ρ.matrix (x.1.1, x.2.1) (y.1.1, y.2.1) *
        τ.matrix (x.1.2, x.2.2) (y.1.2, y.2.2) := by
  simp [bipartiteProd, State.reindex_matrix, Matrix.submatrix_apply, State.prod,
    Matrix.kronecker, Matrix.kroneckerMap_apply, swapFactorsEquiv]

/-! ## Block additivity of the bipartite tensor power -/

/-- Appending two blocks of a bipartite IID tensor power, transported back to
the single `(m + k)`-block register, is the bipartite product of the blocks. -/
theorem tensorPowerBipartite_add_reindex
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (m k : ℕ) :
    (bipartiteProd (ρ.tensorPowerBipartite m) (ρ.tensorPowerBipartite k)).reindex
        (Equiv.prodCongr (TensorPower.appendEquiv a m k) (TensorPower.appendEquiv b m k))
      = ρ.tensorPowerBipartite (m + k) := by
  classical
  apply State.ext
  ext x y
  have hL :
      ((bipartiteProd (ρ.tensorPowerBipartite m) (ρ.tensorPowerBipartite k)).reindex
        (Equiv.prodCongr (TensorPower.appendEquiv a m k) (TensorPower.appendEquiv b m k))).matrix x y =
      (ρ.tensorPowerBipartite m).matrix
          (((TensorPower.takeDropEquiv a m k) x.1).1,
            ((TensorPower.takeDropEquiv b m k) x.2).1)
          (((TensorPower.takeDropEquiv a m k) y.1).1,
            ((TensorPower.takeDropEquiv b m k) y.2).1) *
        (ρ.tensorPowerBipartite k).matrix
          (((TensorPower.takeDropEquiv a m k) x.1).2,
            ((TensorPower.takeDropEquiv b m k) x.2).2)
          (((TensorPower.takeDropEquiv a m k) y.1).2,
            ((TensorPower.takeDropEquiv b m k) y.2).2) := by
    rw [State.reindex_matrix, Matrix.submatrix_apply]
    change (bipartiteProd (ρ.tensorPowerBipartite m) (ρ.tensorPowerBipartite k)).matrix
      ((TensorPower.appendEquiv a m k).symm x.1,
        (TensorPower.appendEquiv b m k).symm x.2)
      ((TensorPower.appendEquiv a m k).symm y.1,
        (TensorPower.appendEquiv b m k).symm y.2) = _
    rw [bipartiteProd_matrix_apply]
    rfl
  rw [hL]
  rw [Decoupling.Converse.tensorPowerBipartite_matrix_apply (ρ := ρ) (n := m + k) x y]
  rw [Decoupling.Converse.tensorPowerBipartite_matrix_apply (ρ := ρ) (n := m)
      (((TensorPower.takeDropEquiv a m k) x.1).1,
        ((TensorPower.takeDropEquiv b m k) x.2).1)
      (((TensorPower.takeDropEquiv a m k) y.1).1,
        ((TensorPower.takeDropEquiv b m k) y.2).1)]
  rw [Decoupling.Converse.tensorPowerBipartite_matrix_apply (ρ := ρ) (n := k)
      (((TensorPower.takeDropEquiv a m k) x.1).2,
        ((TensorPower.takeDropEquiv b m k) x.2).2)
      (((TensorPower.takeDropEquiv a m k) y.1).2,
        ((TensorPower.takeDropEquiv b m k) y.2).2)]
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    have hf := Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_fst
      (α := a) m k x.1 j
    have hf' := Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_fst
      (α := a) m k y.1 j
    have hg := Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_fst
      (α := b) m k x.2 j
    have hg' := Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_fst
      (α := b) m k y.2 j
    rw [hf, hf', hg, hg']
  · apply Finset.prod_congr rfl
    intro j _
    have hf := Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_snd
      (α := a) m k x.1 j
    have hf' := Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_snd
      (α := a) m k y.1 j
    have hg := Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_snd
      (α := b) m k x.2 j
    have hg' := Decoupling.Converse.tensorPowerEquiv_takeDropEquiv_snd
      (α := b) m k y.2 j
    rw [hf, hf', hg, hg']

/-- Submultiplicativity of the Schmidt number in the block length. -/
theorem schmidtNumber_tensorPowerBipartite_add_le
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (m k : ℕ) :
    schmidtNumber (ρ.tensorPowerBipartite (m + k)) ≤
      schmidtNumber (ρ.tensorPowerBipartite m) *
        schmidtNumber (ρ.tensorPowerBipartite k) := by
  calc
    schmidtNumber (ρ.tensorPowerBipartite (m + k))
        = schmidtNumber
            ((bipartiteProd (ρ.tensorPowerBipartite m) (ρ.tensorPowerBipartite k)).reindex
              (Equiv.prodCongr (TensorPower.appendEquiv a m k)
                (TensorPower.appendEquiv b m k))) :=
          congrArg schmidtNumber (tensorPowerBipartite_add_reindex ρ m k).symm
    _ ≤ schmidtNumber
          (bipartiteProd (ρ.tensorPowerBipartite m) (ρ.tensorPowerBipartite k)) :=
        schmidtNumber_reindex_prodCongr_le
          (TensorPower.appendEquiv a m k) (TensorPower.appendEquiv b m k) _
    _ ≤ schmidtNumber (ρ.tensorPowerBipartite m) *
          schmidtNumber (ρ.tensorPowerBipartite k) :=
        schmidtNumber_bipartiteProd_le _ _

/-- The zeroth bipartite tensor power has Schmidt number one. -/
theorem schmidtNumber_tensorPowerBipartite_zero
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) :
    schmidtNumber (ρ.tensorPowerBipartite 0) = 1 := by
  apply le_antisymm
  · apply schmidtNumber_le_of_schmidtClass
    apply posSemidef_mem_schmidtClass (ρ.tensorPowerBipartite 0).pos
    rw [tensorPower_card]
    simp
  · exact one_le_schmidtNumber _

/-- Equal blocks multiply the Schmidt number up to a power. -/
theorem schmidtNumber_tensorPowerBipartite_mul_le
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (n q : ℕ) :
    schmidtNumber (ρ.tensorPowerBipartite (q * n)) ≤
      (schmidtNumber (ρ.tensorPowerBipartite n)) ^ q := by
  induction q with
  | zero =>
      rw [Nat.zero_mul, schmidtNumber_tensorPowerBipartite_zero]
      simp
  | succ q ih =>
      have hidx : (q + 1) * n = q * n + n := by ring
      calc
        schmidtNumber (ρ.tensorPowerBipartite ((q + 1) * n))
            ≤ schmidtNumber (ρ.tensorPowerBipartite (q * n + n)) := by rw [hidx]
        _ ≤ schmidtNumber (ρ.tensorPowerBipartite (q * n)) *
              schmidtNumber (ρ.tensorPowerBipartite n) :=
            schmidtNumber_tensorPowerBipartite_add_le ρ (q * n) n
        _ ≤ (schmidtNumber (ρ.tensorPowerBipartite n)) ^ q *
              schmidtNumber (ρ.tensorPowerBipartite n) :=
            Nat.mul_le_mul_right _ ih
        _ = (schmidtNumber (ρ.tensorPowerBipartite n)) ^ (q + 1) := by
            rw [pow_succ]

/-- Block-decomposition bound on the Schmidt number of an `N`-fold tensor
power in terms of the block length `n` and the remainder `N % n`. -/
theorem schmidtNumber_tensorPowerBipartite_le_two_pow_div_mul
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (n N : ℕ) (hn : 1 ≤ n) :
    schmidtNumber (ρ.tensorPowerBipartite N) ≤
      2 ^ ((N / n) * ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n)) +
           ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite (N % n)))) := by
  have hnpos : 0 < n := by omega
  have hN : (N / n) * n + N % n = N := by
    rw [mul_comm (N / n) n]
    exact Nat.div_add_mod N n
  let Dn := schmidtNumber (ρ.tensorPowerBipartite n)
  let Dr := schmidtNumber (ρ.tensorPowerBipartite (N % n))
  calc
    schmidtNumber (ρ.tensorPowerBipartite N)
        ≤ schmidtNumber (ρ.tensorPowerBipartite ((N / n) * n)) * Dr := by
          conv_lhs => rw [← hN]
          simpa [Dr] using
            schmidtNumber_tensorPowerBipartite_add_le ρ ((N / n) * n) (N % n)
    _ ≤ Dn ^ (N / n) * Dr :=
          Nat.mul_le_mul_right Dr (by
            simpa [Dn] using
              schmidtNumber_tensorPowerBipartite_mul_le ρ n (N / n))
    _ ≤ (2 ^ ceilLog2 Dn) ^ (N / n) * 2 ^ ceilLog2 Dr :=
          Nat.mul_le_mul
            (Nat.pow_le_pow_left (le_two_pow_ceilLog2 Dn) (N / n))
            (le_two_pow_ceilLog2 Dr)
    _ = 2 ^ (ceilLog2 Dn * (N / n)) * 2 ^ ceilLog2 Dr := by
          rw [pow_mul]
    _ = 2 ^ (ceilLog2 Dn * (N / n) + ceilLog2 Dr) := by
          rw [← pow_add]
    _ = 2 ^ ((N / n) * ceilLog2 Dn + ceilLog2 Dr) := by
          rw [mul_comm (ceilLog2 Dn) (N / n)]

/-! ## Entanglement cost and the exact Bell budget -/

/-- For every block length `n ≥ 1`, the entanglement cost is at most
`⌈log₂ SN(ρ^⊗n)⌉ / n`. -/
theorem entanglementCost_le_ceilLog2_schmidtNumber_div
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (n : ℕ) (hn : 1 ≤ n) :
    entanglementCost ρ ≤
      (ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n)) : ℝ≥0∞) / (n : ℝ≥0∞) := by
  classical
  let b0 : ℕ := ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n))
  let d0 : ℕ → ℕ := fun r => ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite r))
  let budget : ℕ → ℕ := fun N => (N / n) * b0 + d0 (N % n)
  let M : ℕ := ∑ r ∈ Finset.range n, d0 r
  change entanglementCost ρ ≤ (b0 : ℝ≥0∞) / (n : ℝ≥0∞)
  have hD : ∀ N : ℕ, schmidtNumber (ρ.tensorPowerBipartite N) ≤ 2 ^ budget N := by
    intro N
    exact schmidtNumber_tensorPowerBipartite_le_two_pow_div_mul ρ n N hn
  have hPexists : ∀ N : ℕ, ∃ P : MultiRoundLOCC
      (Prod (TensorPower a N) (BellHalf (budget N)))
      (Prod (TensorPower b N) (BellHalf (budget N)))
      (TensorPower a N) (TensorPower b N),
      effectiveChannel (budget N) P = Channel.replacer (ρ.tensorPowerBipartite N) := by
    intro N
    exact exists_compressedTeleportationProtocol (budget N)
      (ρ.tensorPowerBipartite N) (hD N)
  let P : ∀ N : ℕ, MultiRoundLOCC
      (Prod (TensorPower a N) (BellHalf (budget N)))
      (Prod (TensorPower b N) (BellHalf (budget N)))
      (TensorPower a N) (TensorPower b N) :=
    fun N => Classical.choose (hPexists N)
  have hPeff : ∀ N : ℕ, effectiveChannel (budget N) (P N) =
      Channel.replacer (ρ.tensorPowerBipartite N) :=
    fun N => Classical.choose_spec (hPexists N)
  have herrN : ∀ N : ℕ,
      preparationError (budget N) (P N) (ρ.tensorPowerBipartite N) = 0 := by
    intro N
    exact preparationError_eq_zero_of_effectiveChannel_eq_replacer
      (budget N) (P N) (ρ.tensorPowerBipartite N) (hPeff N)
  have herr : Tendsto (fun N : ℕ =>
      preparationError (budget N) (P N) (ρ.tensorPowerBipartite N)) atTop (𝓝 0) := by
    have hfun : (fun N : ℕ => preparationError (budget N) (P N)
        (ρ.tensorPowerBipartite N)) = fun _ : ℕ => (0 : ℝ) := by
      funext N
      exact herrN N
    rw [hfun]
    exact tendsto_const_nhds
  have hnpos : 0 < n := by omega
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hboundEv : ∀ ε : ℝ≥0, 0 < ε →
      entanglementCost ρ ≤ ENNReal.ofReal ((b0 : ℝ) / (n : ℝ) + (ε : ℝ)) := by
    intro ε hε
    apply entanglementCost_le_of_protocols_ofReal (budget := budget) (P := P) herr
    · have hb0 : (0 : ℝ) ≤ (b0 : ℝ) := Nat.cast_nonneg b0
      exact add_nonneg (div_nonneg hb0 hnRpos.le) (ε.coe_nonneg)
    · have hεpos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      obtain ⟨K, hK⟩ := exists_nat_gt ((M : ℝ) / (ε : ℝ))
      filter_upwards [eventually_ge_atTop K] with N hN
      have hmod : N % n ∈ Finset.range n := Finset.mem_range.mpr (Nat.mod_lt N hnpos)
      have hd_le : d0 (N % n) ≤ M := by
        dsimp [M]
        exact Finset.single_le_sum (fun r _ => Nat.zero_le (d0 r)) hmod
      have hbudget_le : budget N ≤ (N / n) * b0 + M := by
        dsimp [budget]
        exact Nat.add_le_add_left hd_le ((N / n) * b0)
      have hbudget_leR : (budget N : ℝ) ≤
          ((N / n : ℕ) : ℝ) * (b0 : ℝ) + (M : ℝ) := by
        exact_mod_cast hbudget_le
      have hfloor : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hnRpos]
        exact_mod_cast Nat.div_mul_le_self N n
      have hMle : (M : ℝ) ≤ (ε : ℝ) * (N : ℝ) := by
        have hKlt : (M : ℝ) / (ε : ℝ) < (K : ℝ) := hK
        have hK' : (M : ℝ) < (K : ℝ) * (ε : ℝ) := (div_lt_iff₀ hεpos).mp hKlt
        have hK'' : (M : ℝ) < (ε : ℝ) * (K : ℝ) := by rwa [mul_comm] at hK'
        have hNK : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        exact le_of_lt (hK''.trans_le (mul_le_mul_of_nonneg_left hNK hεpos.le))
      have hrate : ((N / n : ℕ) : ℝ) * (b0 : ℝ) + (M : ℝ) ≤
          ((b0 : ℝ) / (n : ℝ) + (ε : ℝ)) * (N : ℝ) := by
        have h1 : ((N / n : ℕ) : ℝ) * (b0 : ℝ) ≤
            ((N : ℝ) / (n : ℝ)) * (b0 : ℝ) :=
          mul_le_mul_of_nonneg_right hfloor (Nat.cast_nonneg b0)
        have h2 : ((N : ℝ) / (n : ℝ)) * (b0 : ℝ) =
            ((b0 : ℝ) / (n : ℝ)) * (N : ℝ) := by
          ring
        calc
          ((N / n : ℕ) : ℝ) * (b0 : ℝ) + (M : ℝ)
              ≤ ((N : ℝ) / (n : ℝ)) * (b0 : ℝ) + (M : ℝ) := by linarith
          _ = ((b0 : ℝ) / (n : ℝ)) * (N : ℝ) + (M : ℝ) := by rw [h2]
          _ ≤ ((b0 : ℝ) / (n : ℝ)) * (N : ℝ) + (ε : ℝ) * (N : ℝ) := by linarith
          _ = ((b0 : ℝ) / (n : ℝ) + (ε : ℝ)) * (N : ℝ) := by ring
      calc
        (budget N : ℝ) ≤ ((N / n : ℕ) : ℝ) * (b0 : ℝ) + (M : ℝ) := hbudget_leR
        _ ≤ ((b0 : ℝ) / (n : ℝ) + (ε : ℝ)) * (N : ℝ) := hrate
  have hle_ofReal : entanglementCost ρ ≤ ENNReal.ofReal ((b0 : ℝ) / (n : ℝ)) := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have hx0 : 0 ≤ (b0 : ℝ) / (n : ℝ) :=
      div_nonneg (Nat.cast_nonneg b0) hnRpos.le
    have hε0 : 0 ≤ (ε : ℝ) := ε.coe_nonneg
    have hsplit : ENNReal.ofReal ((b0 : ℝ) / (n : ℝ) + (ε : ℝ)) =
        ENNReal.ofReal ((b0 : ℝ) / (n : ℝ)) + (ε : ℝ≥0∞) := by
      rw [ENNReal.ofReal_add hx0 hε0]
      simp
    rw [← hsplit]
    exact hboundEv ε hε
  have hdiv : ENNReal.ofReal ((b0 : ℝ) / (n : ℝ)) =
      (b0 : ℝ≥0∞) / (n : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos hnRpos]
    simp
  rw [← hdiv]
  exact hle_ofReal

/-- Multiplied form of the block bound: `n E_C(ρ) ≤ ⌈log₂ SN(ρ^⊗n)⌉`. -/
theorem n_mul_entanglementCost_le_ceilLog2_schmidtNumber
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ≥0∞) * entanglementCost ρ ≤
      (ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n)) : ℝ≥0∞) := by
  have h := entanglementCost_le_ceilLog2_schmidtNumber_div ρ n hn
  calc
    (n : ℝ≥0∞) * entanglementCost ρ
        ≤ (n : ℝ≥0∞) *
            ((ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n)) : ℝ≥0∞) /
              (n : ℝ≥0∞)) :=
          mul_le_mul_of_nonneg_left h (zero_le : (0 : ℝ≥0∞) ≤ (n : ℝ≥0∞))
    _ = (ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n)) : ℝ≥0∞) := by
          exact ENNReal.mul_div_cancel (by exact_mod_cast (show n ≠ 0 by omega))
            (ENNReal.natCast_ne_top n)

/-- The entanglement cost is at most the exact Bell budget per copy, when the
support of `ρ` contains a product vector. -/
theorem entanglementCost_le_exactBellBudget_div
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (n : ℕ) (hn : 1 ≤ n)
    (hprod : HasProductVectorInSupport ρ) :
    entanglementCost ρ ≤ (exactBellBudget ρ n : ℝ≥0∞) / (n : ℝ≥0∞) := by
  rw [exactBellBudget_eq_ceilLog2_schmidtNumber ρ n hprod]
  exact entanglementCost_le_ceilLog2_schmidtNumber_div ρ n hn

/-- **Block-repetition bound of the exact Bell budget.**  For every `n ≥ 1`,
`n · E_C(ρ) ≤ b_n^exact` whenever the support of `ρ` contains a product
vector. -/
theorem n_mul_entanglementCost_le_exactBellBudget
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (n : ℕ) (hn : 1 ≤ n)
    (hprod : HasProductVectorInSupport ρ) :
    (n : ℝ≥0∞) * entanglementCost ρ ≤ (exactBellBudget ρ n : ℝ≥0∞) := by
  have h := entanglementCost_le_exactBellBudget_div ρ n hn hprod
  calc
    (n : ℝ≥0∞) * entanglementCost ρ
        ≤ (n : ℝ≥0∞) * ((exactBellBudget ρ n : ℝ≥0∞) / (n : ℝ≥0∞)) :=
          mul_le_mul_of_nonneg_left h (zero_le : (0 : ℝ≥0∞) ≤ (n : ℝ≥0∞))
    _ = (exactBellBudget ρ n : ℝ≥0∞) := by
          exact ENNReal.mul_div_cancel (by exact_mod_cast (show n ≠ 0 by omega))
            (ENNReal.natCast_ne_top n)

/-- At the exact Bell budget there is a zero-error protocol whose effective
channel is exactly the replacer channel of `ρ^⊗n`. -/
theorem exists_effectiveChannel_replacer_exactBellBudget
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (n : ℕ)
    (hprod : HasProductVectorInSupport ρ) :
    ∃ P : MultiRoundLOCC
      (Prod (TensorPower a n) (BellHalf (exactBellBudget ρ n)))
      (Prod (TensorPower b n) (BellHalf (exactBellBudget ρ n)))
      (TensorPower a n) (TensorPower b n),
      effectiveChannel (exactBellBudget ρ n) P =
        Channel.replacer (ρ.tensorPowerBipartite n) := by
  classical
  rw [exactBellBudget_eq_ceilLog2_schmidtNumber ρ n hprod]
  exact exists_compressedTeleportationProtocol
    (ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n)))
    (ρ.tensorPowerBipartite n)
    (le_two_pow_ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n)))

end

end Decoupling.LOCC
