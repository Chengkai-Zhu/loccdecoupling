import Decoupling.LOCC.DistillableEntanglement
import Decoupling.Converse.ForcedInsertion

/-!
# Asymptotic conversion rates to a fixed target state

This module begins the formalization of Supplement S10: the operational
conversion rates `R`, `R_m`, `R_c`, `R_mc` of the paper's Theorem
`sm:thm:convert` and the marginal preparation cost `C_m` of Corollary
`sm:cor:cm`.

The rates are defined purely operationally, following the paper's lines
1675–1690: a protocol takes `m` independent copies of a source state `α` to
`q` pairs with joint state `τ`; the global error is
`‖τ − σ^{⊗q}‖₁` and the marginal error is
`max_i ‖τ_{X_i} − σ‖₁`.  The rates are suprema of achievable `liminf q/m`
over protocol sequences with `m → ∞` and the respective error tending to
zero.  No entropy formula enters any definition.
-/

open scoped BigOperators ComplexOrder MatrixOrder ENNReal Topology

open Filter QIT

namespace Decoupling.LOCC

noncomputable section

universe u v w x y z

/-! ## Pair marginals of a `q`-pair output -/

/-- The matrix-level identity for a Kronecker product of two partial-trace
maps: tracing out the two trailing systems entrywise. -/
private lemma kron_partialTraceB_apply_conversion
    {a b ea eb : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype ea] [DecidableEq ea] [Fintype eb] [DecidableEq eb]
    (X : CMatrix (Prod (Prod a ea) (Prod b eb))) (x y : Prod a b) :
    MatrixMap.kron (MatrixMap.partialTraceB a ea) (MatrixMap.partialTraceB b eb) X x y =
      ∑ u : ea, ∑ v : eb, X ((x.1, u), (x.2, v)) ((y.1, u), (y.2, v)) := by
  have hid : (MatrixMap.partialTraceB a ea).comp (Channel.idChannel (Prod a ea)).map =
      MatrixMap.partialTraceB a ea := by
    ext M i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  have hid2 : (Channel.idChannel b).map.comp (MatrixMap.partialTraceB b eb) =
      MatrixMap.partialTraceB b eb := by
    ext M i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  calc
    _ = MatrixMap.kron
        ((MatrixMap.partialTraceB a ea).comp (Channel.idChannel (Prod a ea)).map)
        ((Channel.idChannel b).map.comp (MatrixMap.partialTraceB b eb)) X x y := by
      rw [hid, hid2]
    _ = MatrixMap.kron (MatrixMap.partialTraceB a ea) (Channel.idChannel b).map
        (MatrixMap.kron (Channel.idChannel (Prod a ea)).map
          (MatrixMap.partialTraceB b eb) X) x y :=
      congrFun (congrFun (MatrixMap.kron_comp_apply_general _ _ _ _ X).symm x) y
    _ = (MatrixMap.partialTraceB a ea)
        (fun i i' => MatrixMap.kron (Channel.idChannel (Prod a ea)).map
          (MatrixMap.partialTraceB b eb) X (i, x.2) (i', y.2)) x.1 y.1 :=
      MatrixMap.kron_idChannel_apply_slice _ _ _ _
    _ = ∑ u : ea, MatrixMap.kron (Channel.idChannel (Prod a ea)).map
        (MatrixMap.partialTraceB b eb) X ((x.1, u), x.2) ((y.1, u), y.2) := rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      rw [MatrixMap.kron_idChannel_left_apply_slice]
      rfl

/-- A tensor-factor permutation leaves an IID tensor-power state invariant. -/
theorem tensorPowerBipartite_reindex_permEquiv
    {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (σ : State (Prod c d)) (q : ℕ) (π : Equiv.Perm (Fin q)) :
    (σ.tensorPowerBipartite q).reindex
      (Equiv.prodCongr (permEquiv (a := c) q π) (permEquiv (a := d) q π)) =
      σ.tensorPowerBipartite q := by
  let E := tensorPowerProdEquiv c d q
  let P := Equiv.prodCongr (permEquiv (a := c) q π) (permEquiv (a := d) q π)
  let Q := permEquiv (a := Prod c d) q π
  have htrans : E.trans P = Q.trans E := by
    apply Equiv.ext
    intro z
    exact (Decoupling.Converse.tensorPowerProdEquiv_permEquiv q π z).symm
  have hperm : (σ.tensorPower q).reindex Q = σ.tensorPower q := by
    apply State.ext
    ext x y
    rw [State.reindex_matrix]
    simp only [Matrix.submatrix_apply]
    rw [State.tensorPower_matrix_apply, State.tensorPower_matrix_apply]
    have hQ : Q.symm = permEquiv (a := Prod c d) q π.symm := by
      dsimp only [Q]
      exact (permEquiv_symm (n := q) π).symm
    rw [hQ, tensorPowerEquiv_permEquiv, tensorPowerEquiv_permEquiv]
    have hidx : (π.symm)⁻¹ = π := by
      rw [Equiv.Perm.inv_def]
      exact Equiv.symm_symm π
    rw [hidx]
    exact Equiv.prod_comp π
      (fun i => (σ.matrix
        ((tensorPowerEquiv (a := Prod c d) q x) i)
        ((tensorPowerEquiv (a := Prod c d) q y) i)))
  calc
    (σ.tensorPowerBipartite q).reindex P
        = ((σ.tensorPower q).reindex E).reindex P := rfl
    _ = (σ.tensorPower q).reindex (E.trans P) := by
        apply State.ext
        ext x y
        simp [State.reindex]
    _ = (σ.tensorPower q).reindex (Q.trans E) := by rw [htrans]
    _ = ((σ.tensorPower q).reindex Q).reindex E := by
        apply State.ext
        ext x y
        simp [State.reindex]
    _ = (σ.tensorPower q).reindex E := by rw [hperm]
    _ = σ.tensorPowerBipartite q := rfl

/-- The diagonal-entry product sum over `n` copies of a bipartite state is one. -/
private lemma sum_diag_prod_eq_one
    {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (σ : State (Prod c d)) (n : ℕ) :
    (∑ rC : TensorPower c n, ∑ rD : TensorPower d n,
      ∏ j : Fin n,
        σ.matrix
          (tensorPowerEquiv (a := c) n rC j, tensorPowerEquiv (a := d) n rD j)
          (tensorPowerEquiv (a := c) n rC j, tensorPowerEquiv (a := d) n rD j)) = 1 := by
  let F : (Fin n → c) → (Fin n → d) → ℂ := fun x y =>
    ∏ j : Fin n, σ.matrix (x j, y j) (x j, y j)
  have h1 : (∑ rC : TensorPower c n, ∑ rD : TensorPower d n,
      ∏ j : Fin n,
        σ.matrix
          (tensorPowerEquiv (a := c) n rC j, tensorPowerEquiv (a := d) n rD j)
          (tensorPowerEquiv (a := c) n rC j, tensorPowerEquiv (a := d) n rD j)) =
      ∑ x : Fin n → c, ∑ y : Fin n → d, F x y := by
    rw [← Equiv.sum_comp (tensorPowerEquiv (a := c) n) (fun x : Fin n → c =>
      ∑ y : Fin n → d, F x y)]
    apply Finset.sum_congr rfl
    intro rC _
    rw [← Equiv.sum_comp (tensorPowerEquiv (a := d) n) (fun y : Fin n → d => F
      (tensorPowerEquiv (a := c) n rC) y)]
  rw [h1]
  have h2 : (∑ x : Fin n → c, ∑ y : Fin n → d, F x y) =
      ∑ z : Fin n → Prod c d, ∏ j : Fin n, σ.matrix (z j) (z j) := by
    let e := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ : Fin n => c)
      (fun _ : Fin n => d)).symm
    rw [← Equiv.sum_comp e (fun z : Fin n → Prod c d =>
      ∏ j : Fin n, σ.matrix (z j) (z j))]
    rw [Fintype.sum_prod_type]
    rfl
  rw [h2]
  rw [← Fintype.prod_sum (fun _ (z : Prod c d) => σ.matrix z z)]
  have htrace : (∑ z : Prod c d, σ.matrix z z) = 1 := by
    have h := σ.trace_eq_one
    simpa [Matrix.trace, Matrix.diag] using h
  simp [htrace]

/-- Head-splitting equivalence for a successor tensor power. -/
def tensorPowerHeadEquiv (c : Type) [DecidableEq c] (n : ℕ) :
    TensorPower c (n + 1) ≃ Prod c (TensorPower c n) :=
  ((tensorPowerEquiv (a := c) (n + 1)).trans
    (Fin.consEquiv (fun _ : Fin (n + 1) => c)).symm).trans
    (Equiv.prodCongr (Equiv.refl c) (tensorPowerEquiv (a := c) n).symm)

/-- Coordinate reading of the inverse head-splitting equivalence. -/
@[simp] theorem tensorPowerEquiv_tensorPowerHeadEquiv_symm
    {c : Type} [DecidableEq c] (n : ℕ) (p : Prod c (TensorPower c n)) :
    tensorPowerEquiv (a := c) (n + 1) ((tensorPowerHeadEquiv c n).symm p) =
      Fin.cons p.1 (tensorPowerEquiv (a := c) n p.2) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [tensorPowerHeadEquiv]
  | succ j => simp [tensorPowerHeadEquiv]

/-- Reindexing a successor-pair state into a distinguished pair and the
remaining `n` pairs. -/
def pairSplitEquiv (c d : Type) [DecidableEq c] [DecidableEq d]
    (n : ℕ) (i : Fin (n + 1)) :
    Prod (TensorPower c (n + 1)) (TensorPower d (n + 1)) ≃
      Prod (Prod c (TensorPower c n)) (Prod d (TensorPower d n)) :=
  (Equiv.prodCongr (permEquiv (a := c) (n + 1) (Equiv.swap i 0))
      (permEquiv (a := d) (n + 1) (Equiv.swap i 0))).trans
    (Equiv.prodCongr (tensorPowerHeadEquiv c n) (tensorPowerHeadEquiv d n))

/-- The channel extracting the `i`-th pair marginal of a `q`-pair state. -/
def pairMarginalChannel (c d : Type) [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] :
    (q : ℕ) → (i : Fin q) →
      Channel (Prod (TensorPower c q) (TensorPower d q)) (Prod c d)
  | 0, i => i.elim0
  | n + 1, i =>
      ((Channel.traceOutRight c (TensorPower c n)).prod
        (Channel.traceOutRight d (TensorPower d n))).comp
        (Channel.reindex (pairSplitEquiv c d n i))

/-- The `i`-th pair marginal of a joint state on `q` pairs. -/
def pairMarginal (c d : Type) [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] {q : ℕ} (i : Fin q)
    (τ : State (Prod (TensorPower c q) (TensorPower d q))) : State (Prod c d) :=
  (pairMarginalChannel c d q i).applyState τ

/-- The matrix entry formula for the `i`-th pair marginal on `n + 1` pairs. -/
theorem pairMarginal_succ_matrix {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] {n : ℕ} (i : Fin (n + 1))
    (τ : State (Prod (TensorPower c (n + 1)) (TensorPower d (n + 1))))
    (x y : Prod c d) :
    (pairMarginal (c := c) (d := d) i τ).matrix x y =
      ∑ u : TensorPower c n, ∑ v : TensorPower d n,
        (τ.reindex (pairSplitEquiv c d n i)).matrix
          ((x.1, u), (x.2, v)) ((y.1, u), (y.2, v)) := by
  unfold pairMarginal
  dsimp only [pairMarginalChannel]
  rw [Channel.applyState_comp, Channel.reindex_applyState]
  change MatrixMap.kron (MatrixMap.partialTraceB c (TensorPower c n))
      (MatrixMap.partialTraceB d (TensorPower d n))
      (τ.reindex (pairSplitEquiv c d n i)).matrix x y = _
  rw [State.reindex_matrix]
  rw [kron_partialTraceB_apply_conversion]

/-- The `i`-th marginal of an `(n + 1)`-fold IID tensor power is the base state. -/
theorem pairMarginal_tensorPowerBipartite_succ
    {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (σ : State (Prod c d)) {n : ℕ} (i : Fin (n + 1)) :
    pairMarginal (c := c) (d := d) i (σ.tensorPowerBipartite (n + 1)) = σ := by
  apply State.ext
  ext x y
  rw [pairMarginal_succ_matrix]
  have hinv := tensorPowerBipartite_reindex_permEquiv σ (n + 1) (Equiv.swap i 0)
  have hsplit : (σ.tensorPowerBipartite (n + 1)).reindex (pairSplitEquiv c d n i) =
      ((σ.tensorPowerBipartite (n + 1)).reindex
        (Equiv.prodCongr (permEquiv (a := c) (n + 1) (Equiv.swap i 0))
          (permEquiv (a := d) (n + 1) (Equiv.swap i 0)))).reindex
        (Equiv.prodCongr (tensorPowerHeadEquiv c n) (tensorPowerHeadEquiv d n)) := by
    apply State.ext
    ext a b
    simp [pairSplitEquiv, State.reindex]
  rw [hsplit, hinv]
  have hcard : ∀ (u : TensorPower c n) (v : TensorPower d n),
      (((σ.tensorPowerBipartite (n + 1)).reindex
        (Equiv.prodCongr (tensorPowerHeadEquiv c n) (tensorPowerHeadEquiv d n))).matrix
          ((x.1, u), (x.2, v)) ((y.1, u), (y.2, v))) =
      (σ.tensorPowerBipartite (n + 1)).matrix
        (((tensorPowerHeadEquiv c n).symm (x.1, u)),
          ((tensorPowerHeadEquiv d n).symm (x.2, v)))
        (((tensorPowerHeadEquiv c n).symm (y.1, u)),
          ((tensorPowerHeadEquiv d n).symm (y.2, v))) := by
    intro u v
    rw [State.reindex_matrix]
    rfl
  simp only [hcard]
  have hpoint : ∀ (u u' : TensorPower c n) (v v' : TensorPower d n),
      (σ.tensorPowerBipartite (n + 1)).matrix
        (Prod.mk ((tensorPowerHeadEquiv c n).symm (Prod.mk x.1 u))
          ((tensorPowerHeadEquiv d n).symm (Prod.mk x.2 v)))
        (Prod.mk ((tensorPowerHeadEquiv c n).symm (Prod.mk y.1 u'))
          ((tensorPowerHeadEquiv d n).symm (Prod.mk y.2 v'))) =
      ∏ t : Fin (n + 1),
        σ.matrix
          (tensorPowerEquiv (a := c) (n + 1)
              ((tensorPowerHeadEquiv c n).symm (Prod.mk x.1 u)) t,
            tensorPowerEquiv (a := d) (n + 1)
              ((tensorPowerHeadEquiv d n).symm (Prod.mk x.2 v)) t)
          (tensorPowerEquiv (a := c) (n + 1)
              ((tensorPowerHeadEquiv c n).symm (Prod.mk y.1 u')) t,
            tensorPowerEquiv (a := d) (n + 1)
              ((tensorPowerHeadEquiv d n).symm (Prod.mk y.2 v')) t) := by
    intro u u' v v'
    exact Decoupling.Converse.tensorPowerBipartite_matrix_apply (ρ := σ) (n := n + 1)
      (Prod.mk ((tensorPowerHeadEquiv c n).symm (Prod.mk x.1 u))
        ((tensorPowerHeadEquiv d n).symm (Prod.mk x.2 v)))
      (Prod.mk ((tensorPowerHeadEquiv c n).symm (Prod.mk y.1 u'))
        ((tensorPowerHeadEquiv d n).symm (Prod.mk y.2 v')))
  have hrewrite :
      (∑ u : TensorPower c n, ∑ v : TensorPower d n,
        (σ.tensorPowerBipartite (n + 1)).matrix
          (((tensorPowerHeadEquiv c n).symm (x.1, u)),
            ((tensorPowerHeadEquiv d n).symm (x.2, v)))
          (((tensorPowerHeadEquiv c n).symm (y.1, u)),
            ((tensorPowerHeadEquiv d n).symm (y.2, v)))) =
      (∑ u : TensorPower c n, ∑ v : TensorPower d n,
        ∏ t : Fin (n + 1),
          σ.matrix
            (tensorPowerEquiv (a := c) (n + 1)
                ((tensorPowerHeadEquiv c n).symm (x.1, u)) t,
              tensorPowerEquiv (a := d) (n + 1)
                ((tensorPowerHeadEquiv d n).symm (x.2, v)) t)
            (tensorPowerEquiv (a := c) (n + 1)
                ((tensorPowerHeadEquiv c n).symm (y.1, u)) t,
              tensorPowerEquiv (a := d) (n + 1)
                ((tensorPowerHeadEquiv d n).symm (y.2, v)) t)) := by
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    exact hpoint u u v v
  rw [hrewrite]
  have hprod : ∀ (u : TensorPower c n) (v : TensorPower d n),
      (∏ t : Fin (n + 1),
        σ.matrix
          (tensorPowerEquiv (a := c) (n + 1)
              ((tensorPowerHeadEquiv c n).symm (x.1, u)) t,
            tensorPowerEquiv (a := d) (n + 1)
              ((tensorPowerHeadEquiv d n).symm (x.2, v)) t)
          (tensorPowerEquiv (a := c) (n + 1)
              ((tensorPowerHeadEquiv c n).symm (y.1, u)) t,
            tensorPowerEquiv (a := d) (n + 1)
              ((tensorPowerHeadEquiv d n).symm (y.2, v)) t)) =
        σ.matrix x y *
          ∏ j : Fin n,
            σ.matrix
              (tensorPowerEquiv (a := c) n u j, tensorPowerEquiv (a := d) n v j)
              (tensorPowerEquiv (a := c) n u j, tensorPowerEquiv (a := d) n v j) := by
    intro u v
    simp only [tensorPowerEquiv_tensorPowerHeadEquiv_symm]
    rw [Fin.prod_univ_succ]
    simp [Fin.cons]
  simp only [hprod]
  simp only [← Finset.mul_sum]
  rw [sum_diag_prod_eq_one σ n, mul_one]

/-- The `i`-th marginal of a `q`-fold IID tensor power is the base state. -/
theorem pairMarginal_tensorPowerBipartite
    {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (σ : State (Prod c d)) : (q : ℕ) → (i : Fin q) →
    pairMarginal (c := c) (d := d) i (σ.tensorPowerBipartite q) = σ
  | 0, i => i.elim0
  | _ + 1, i => pairMarginal_tensorPowerBipartite_succ σ i

/-! ## Output errors of conversion protocols -/

/-- The joint trace-norm error `‖τ − σ^{⊗q}‖₁` of a `q`-pair output state. -/
def jointError {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (σ : State (Prod c d)) {q : ℕ}
    (τ : State (Prod (TensorPower c q) (TensorPower d q))) : ℝ :=
  τ.traceNormDistance (σ.tensorPowerBipartite q)

/-- The joint error is nonnegative. -/
theorem jointError_nonneg {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (σ : State (Prod c d)) {q : ℕ}
    (τ : State (Prod (TensorPower c q) (TensorPower d q))) :
    0 ≤ jointError σ τ :=
  State.traceNormDistance_nonneg _ _

/-- The joint error is at most two. -/
theorem jointError_le_two {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (σ : State (Prod c d)) {q : ℕ}
    (τ : State (Prod (TensorPower c q) (TensorPower d q))) :
    jointError σ τ ≤ 2 :=
  State.traceNormDistance_le_two _ _

/-- The marginal error `max_i ‖τ_{X_i} − σ‖₁`, defined as the supremum of the
pair-marginal trace-norm distances (zero for `q = 0`). -/
def marginalError {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (σ : State (Prod c d)) {q : ℕ}
    (τ : State (Prod (TensorPower c q) (TensorPower d q))) : ℝ :=
  sSup (Set.range fun i : Fin q =>
    (pairMarginal (c := c) (d := d) i τ).traceNormDistance σ)

private lemma marginalError_bddAbove {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (σ : State (Prod c d)) {q : ℕ}
    (τ : State (Prod (TensorPower c q) (TensorPower d q))) :
    BddAbove (Set.range fun i : Fin q =>
      (pairMarginal (c := c) (d := d) i τ).traceNormDistance σ) := by
  refine ⟨2, ?_⟩
  rintro e ⟨i, rfl⟩
  exact State.traceNormDistance_le_two _ _

/-- The marginal error is nonnegative. -/
theorem marginalError_nonneg {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (σ : State (Prod c d)) {q : ℕ}
    (τ : State (Prod (TensorPower c q) (TensorPower d q))) :
    0 ≤ marginalError σ τ := by
  unfold marginalError
  by_cases hne : (Set.range fun i : Fin q =>
      (pairMarginal (c := c) (d := d) i τ).traceNormDistance σ).Nonempty
  · obtain ⟨e, ⟨i, rfl⟩⟩ := hne
    exact (State.traceNormDistance_nonneg _ _).trans
      (le_csSup (marginalError_bddAbove σ τ) ⟨i, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- The marginal error is at most two. -/
theorem marginalError_le_two {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (σ : State (Prod c d)) {q : ℕ}
    (τ : State (Prod (TensorPower c q) (TensorPower d q))) :
    marginalError σ τ ≤ 2 := by
  unfold marginalError
  by_cases hne : (Set.range fun i : Fin q =>
      (pairMarginal (c := c) (d := d) i τ).traceNormDistance σ).Nonempty
  · apply csSup_le hne
    rintro e ⟨i, rfl⟩
    exact State.traceNormDistance_le_two _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    norm_num

/-- A channel contracts the trace-norm distance of states. -/
private lemma state_traceNormDistance_applyState_le
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Φ : Channel α β) (ρ σ : State α) :
    (Φ.applyState ρ).traceNormDistance (Φ.applyState σ) ≤ ρ.traceNormDistance σ := by
  have h := Channel.normalizedTraceDistance_applyState_le Φ ρ σ
  have h1 : (Φ.applyState ρ).normalizedTraceDistance (Φ.applyState σ) =
      (1 / 2 : ℝ) * (Φ.applyState ρ).traceNormDistance (Φ.applyState σ) := rfl
  have h2 : ρ.normalizedTraceDistance σ = (1 / 2 : ℝ) * ρ.traceNormDistance σ := rfl
  linarith

/-- The marginal error never exceeds the joint error (partial trace is
trace-norm contractive). -/
theorem marginalError_le_jointError {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (σ : State (Prod c d)) {q : ℕ}
    (τ : State (Prod (TensorPower c q) (TensorPower d q))) :
    marginalError σ τ ≤ jointError σ τ := by
  unfold marginalError jointError
  by_cases hne : (Set.range fun i : Fin q =>
      (pairMarginal (c := c) (d := d) i τ).traceNormDistance σ).Nonempty
  · apply csSup_le hne
    rintro e ⟨i, rfl⟩
    have hch := state_traceNormDistance_applyState_le
      (pairMarginalChannel c d q i) τ (σ.tensorPowerBipartite q)
    have hm : (pairMarginalChannel c d q i).applyState (σ.tensorPowerBipartite q) = σ :=
      pairMarginal_tensorPowerBipartite σ q i
    rw [hm] at hch
    exact hch
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact State.traceNormDistance_nonneg _ _

/-! ## Operational conversion rates -/

/-- Effective channel of an LOCC protocol with a deterministic physical Bell
cap `B`, mapping an `A × B` register to a `C × D` register. -/
def protocolEffectiveChannel {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (B : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf B)) (Prod b (BellHalf B)) c d) :
    Channel (Prod a b) (Prod c d) :=
  P.realization.comp (appendBellResource (a := a) (b := b) B)

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

/-- Global error of a conversion protocol taking `m` copies of `α` to `q`
pairs and using no external Bell pairs. -/
def conversionJointError (α : State (Prod a b)) (σ : State (Prod c d)) {m q : ℕ}
    (P : MultiRoundLOCC (Prod (TensorPower a m) (BellHalf 0))
      (Prod (TensorPower b m) (BellHalf 0))
      (TensorPower c q) (TensorPower d q)) : ℝ :=
  jointError σ ((protocolEffectiveChannel 0 P).applyState (α.tensorPowerBipartite m))

/-- Marginal error of a conversion protocol taking `m` copies of `α` to `q`
pairs and using no external Bell pairs. -/
def conversionMarginalError (α : State (Prod a b)) (σ : State (Prod c d)) {m q : ℕ}
    (P : MultiRoundLOCC (Prod (TensorPower a m) (BellHalf 0))
      (Prod (TensorPower b m) (BellHalf 0))
      (TensorPower c q) (TensorPower d q)) : ℝ :=
  marginalError σ ((protocolEffectiveChannel 0 P).applyState (α.tensorPowerBipartite m))

/-- Achievability of a conversion rate `r` under the global error criterion
(line 1677–1681). -/
def achievableConversionRate (α : State (Prod a b)) (σ : State (Prod c d))
    (r : ℝ≥0∞) : Prop :=
  ∃ (m q : ℕ → ℕ)
    (P : ∀ n : ℕ, MultiRoundLOCC
      (Prod (TensorPower a (m n)) (BellHalf 0))
      (Prod (TensorPower b (m n)) (BellHalf 0))
      (TensorPower c (q n)) (TensorPower d (q n))),
    Tendsto m atTop atTop ∧
    Tendsto (fun n => conversionJointError α σ (P n) (m := m n) (q := q n))
      atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, r * (m n : ℝ≥0∞) ≤ (q n : ℝ≥0∞)

/-- Achievability of a conversion rate `r` under the marginal error criterion
(line 1677–1681). -/
def achievableMarginalConversionRate (α : State (Prod a b)) (σ : State (Prod c d))
    (r : ℝ≥0∞) : Prop :=
  ∃ (m q : ℕ → ℕ)
    (P : ∀ n : ℕ, MultiRoundLOCC
      (Prod (TensorPower a (m n)) (BellHalf 0))
      (Prod (TensorPower b (m n)) (BellHalf 0))
      (TensorPower c (q n)) (TensorPower d (q n))),
    Tendsto m atTop atTop ∧
    Tendsto (fun n => conversionMarginalError α σ (P n) (m := m n) (q := q n))
      atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, r * (m n : ℝ≥0∞) ≤ (q n : ℝ≥0∞)

/-- The ordinary conversion rate `R(α → σ)` (line 1680). -/
def conversionRate (α : State (Prod a b)) (σ : State (Prod c d)) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | achievableConversionRate α σ r}

/-- The marginal conversion rate `R_m(α → σ)` (line 1680). -/
def conversionRateMarginal (α : State (Prod a b)) (σ : State (Prod c d)) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | achievableMarginalConversionRate α σ r}

/-- Regroup a source-catalyst product into a product of local source-catalyst
registers. -/
def catalystInputEquiv (a b kA kB : Type) :
    Prod (Prod a b) (Prod kA kB) ≃ Prod (Prod a kA) (Prod b kB) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
  left_inv := by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

/-- Output register (traced over the catalyst) of a catalytic protocol. -/
def catalyticOutputs {c d kA kB : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] [Fintype kA] [DecidableEq kA]
    [Fintype kB] [DecidableEq kB] {q : ℕ}
    (Ω : State (Prod (Prod (TensorPower c q) kA) (Prod (TensorPower d q) kB))) :
    State (Prod (TensorPower c q) (TensorPower d q)) :=
  (Ω.reindex (catalystInputEquiv (TensorPower c q) (TensorPower d q) kA kB).symm).marginalA

/-- Catalyst marginal of a catalytic protocol output. -/
def catalyticCatalyst {c d kA kB : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] [Fintype kA] [DecidableEq kA]
    [Fintype kB] [DecidableEq kB] {q : ℕ}
    (Ω : State (Prod (Prod (TensorPower c q) kA) (Prod (TensorPower d q) kB))) :
    State (Prod kA kB) :=
  (Ω.reindex (catalystInputEquiv (TensorPower c q) (TensorPower d q) kA kB).symm).marginalB

/-- Joint input state (source copies, unit Bell resource and catalyst) of a
catalytic protocol. -/
def catalyticInput {a b kA kB : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype kA] [DecidableEq kA]
    [Fintype kB] [DecidableEq kB] {m : ℕ}
    (α : State (Prod a b)) (κ : State (Prod kA kB)) :
    State (Prod (Prod (Prod (TensorPower a m) (BellHalf 0)) kA)
                (Prod (Prod (TensorPower b m) (BellHalf 0)) kB)) :=
  ((((appendBellResource (a := TensorPower a m) (b := TensorPower b m) 0).applyState
      (α.tensorPowerBipartite m)).prod κ).reindex
    (catalystInputEquiv (Prod (TensorPower a m) (BellHalf 0))
      (Prod (TensorPower b m) (BellHalf 0)) kA kB))

/-- Achievability of a catalytic conversion rate `r` under the global error
criterion, using a catalyst returned exactly in its marginal (Eq.
`sm:eq:return`).  The catalyst dimensions may grow with the block length and
may be correlated with the outputs. -/
def achievableCatalyticConversionRate (α : State (Prod a b)) (σ : State (Prod c d))
    (r : ℝ≥0∞) : Prop :=
  ∃ (m q : ℕ → ℕ) (kA kB : ℕ → ℕ)
    (κ : ∀ n : ℕ, State (Prod (Fin (kA n)) (Fin (kB n))))
    (P : ∀ n : ℕ, MultiRoundLOCC
      (Prod (Prod (TensorPower a (m n)) (BellHalf 0)) (Fin (kA n)))
      (Prod (Prod (TensorPower b (m n)) (BellHalf 0)) (Fin (kB n)))
      (Prod (TensorPower c (q n)) (Fin (kA n)))
      (Prod (TensorPower d (q n)) (Fin (kB n)))),
    Tendsto m atTop atTop ∧
    Tendsto (fun n =>
      jointError σ (catalyticOutputs
        ((P n).realization.applyState
          (catalyticInput α (κ n) (m := m n))))) atTop (𝓝 0) ∧
    (∀ n, catalyticCatalyst
      ((P n).realization.applyState
        (catalyticInput α (κ n) (m := m n))) = κ n) ∧
    ∀ᶠ n : ℕ in atTop, r * (m n : ℝ≥0∞) ≤ (q n : ℝ≥0∞)

/-- Achievability of a catalytic conversion rate `r` under the marginal error
criterion. -/
def achievableCatalyticMarginalConversionRate (α : State (Prod a b))
    (σ : State (Prod c d)) (r : ℝ≥0∞) : Prop :=
  ∃ (m q : ℕ → ℕ) (kA kB : ℕ → ℕ)
    (κ : ∀ n : ℕ, State (Prod (Fin (kA n)) (Fin (kB n))))
    (P : ∀ n : ℕ, MultiRoundLOCC
      (Prod (Prod (TensorPower a (m n)) (BellHalf 0)) (Fin (kA n)))
      (Prod (Prod (TensorPower b (m n)) (BellHalf 0)) (Fin (kB n)))
      (Prod (TensorPower c (q n)) (Fin (kA n)))
      (Prod (TensorPower d (q n)) (Fin (kB n)))),
    Tendsto m atTop atTop ∧
    Tendsto (fun n =>
      marginalError σ (catalyticOutputs
        ((P n).realization.applyState
          (catalyticInput α (κ n) (m := m n))))) atTop (𝓝 0) ∧
    (∀ n, catalyticCatalyst
      ((P n).realization.applyState
        (catalyticInput α (κ n) (m := m n))) = κ n) ∧
    ∀ᶠ n : ℕ in atTop, r * (m n : ℝ≥0∞) ≤ (q n : ℝ≥0∞)

/-- The catalytic conversion rate `R_c(α → σ)`. -/
def conversionRateCatalytic (α : State (Prod a b)) (σ : State (Prod c d)) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | achievableCatalyticConversionRate α σ r}

/-- The marginal catalytic conversion rate `R_mc(α → σ)`. -/
def conversionRateCatalyticMarginal (α : State (Prod a b))
    (σ : State (Prod c d)) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | achievableCatalyticMarginalConversionRate α σ r}

/-! ## Elementary inequalities between the rates -/

/-- `R ≤ R_m`: every globally accurate conversion sequence is marginally
accurate. -/
theorem conversionRate_le_conversionRateMarginal (α : State (Prod a b))
    (σ : State (Prod c d)) :
    conversionRate α σ ≤ conversionRateMarginal α σ := by
  unfold conversionRate conversionRateMarginal
  apply sSup_le
  rintro r ⟨m, q, P, hm, herr, hrate⟩
  apply le_sSup
  refine ⟨m, q, P, hm, ?_, hrate⟩
  apply squeeze_zero
  · intro n
    exact marginalError_nonneg σ _
  · intro n
    exact marginalError_le_jointError σ _
  · exact herr

/-- `R_c ≤ R_mc`: globally accurate catalytic conversion implies marginally
accurate catalytic conversion. -/
theorem conversionRateCatalytic_le_conversionRateCatalyticMarginal
    (α : State (Prod a b)) (σ : State (Prod c d)) :
    conversionRateCatalytic α σ ≤ conversionRateCatalyticMarginal α σ := by
  unfold conversionRateCatalytic conversionRateCatalyticMarginal
  apply sSup_le
  rintro r ⟨m, q, kA, kB, κ, P, hm, herr, hret, hrate⟩
  apply le_sSup
  refine ⟨m, q, kA, kB, κ, P, hm, ?_, hret, hrate⟩
  apply squeeze_zero
  · intro n
    exact marginalError_nonneg σ _
  · intro n
    exact marginalError_le_jointError σ _
  · exact herr

/-! ## Marginal preparation cost `C_m` -/

/-- Worst-case marginal preparation error of a fixed protocol. -/
def marginalPreparationError {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (n budget : ℕ) (σ : State (Prod c d))
    (P : MultiRoundLOCC (Prod (TensorPower c n) (BellHalf budget))
      (Prod (TensorPower d n) (BellHalf budget))
      (TensorPower c n) (TensorPower d n)) : ℝ :=
  sSup {e | ∃ τ : State (Prod (TensorPower c n) (TensorPower d n)),
    e = marginalError σ ((effectiveChannel budget P).applyState τ)}

/-- The marginal preparation error is nonnegative. -/
theorem marginalPreparationError_nonneg {c d : Type} [Fintype c]
    [DecidableEq c] [Fintype d] [DecidableEq d] (n budget : ℕ)
    (σ : State (Prod c d))
    (P : MultiRoundLOCC (Prod (TensorPower c n) (BellHalf budget))
      (Prod (TensorPower d n) (BellHalf budget))
      (TensorPower c n) (TensorPower d n)) :
    0 ≤ marginalPreparationError n budget σ P := by
  unfold marginalPreparationError
  by_cases hne : {e | ∃ τ : State (Prod (TensorPower c n) (TensorPower d n)),
      e = marginalError σ ((effectiveChannel budget P).applyState τ)}.Nonempty
  · obtain ⟨e, ⟨τ, rfl⟩⟩ := hne
    exact (marginalError_nonneg σ _).trans
      (le_csSup ⟨2, by rintro e ⟨τ, rfl⟩; exact marginalError_le_two σ _⟩
        ⟨τ, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- The marginal preparation error is bounded by the global preparation
error of `Decoupling.LOCC.EntanglementCost`. -/
theorem marginalPreparationError_le_preparationError {c d : Type} [Fintype c]
    [DecidableEq c] [Fintype d] [DecidableEq d] (n budget : ℕ)
    (σ : State (Prod c d))
    (P : MultiRoundLOCC (Prod (TensorPower c n) (BellHalf budget))
      (Prod (TensorPower d n) (BellHalf budget))
      (TensorPower c n) (TensorPower d n)) :
    marginalPreparationError n budget σ P ≤
      preparationError budget P (σ.tensorPowerBipartite n) := by
  unfold marginalPreparationError
  by_cases hne : {e | ∃ τ : State (Prod (TensorPower c n) (TensorPower d n)),
      e = marginalError σ ((effectiveChannel budget P).applyState τ)}.Nonempty
  · apply csSup_le hne
    rintro e ⟨τ, rfl⟩
    have h1 : marginalError σ ((effectiveChannel budget P).applyState τ) ≤
        jointError σ ((effectiveChannel budget P).applyState τ) :=
      marginalError_le_jointError σ _
    have h2 : jointError σ ((effectiveChannel budget P).applyState τ) =
        preparationErrorAt budget P (σ.tensorPowerBipartite n) τ := rfl
    have h3 := preparationErrorAt_le_preparationError budget P
      (σ.tensorPowerBipartite n) τ
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact preparationError_nonneg budget P (σ.tensorPowerBipartite n)

/-- Achievability of a marginal preparation rate (Corollary `sm:cor:cm`). -/
def achievableMarginalPrepRate {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (σ : State (Prod c d)) (r : ℝ≥0∞) : Prop :=
  ∃ (budget : ℕ → ℕ)
    (P : ∀ n : ℕ, MultiRoundLOCC
      (Prod (TensorPower c n) (BellHalf (budget n)))
      (Prod (TensorPower d n) (BellHalf (budget n)))
      (TensorPower c n) (TensorPower d n)),
    Tendsto (fun n => marginalPreparationError n (budget n) σ (P n))
      atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, (budget n : ℝ≥0∞) ≤ r * (n : ℝ≥0∞)

/-- The marginal preparation cost `C_m(σ)` (line 1872). -/
def marginalPreparationCost {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (σ : State (Prod c d)) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | achievableMarginalPrepRate σ r}

/-- `C_m(σ) ≤ E_C(σ)`: global preparation implies marginal preparation. -/
theorem marginalPreparationCost_le_entanglementCost {c d : Type} [Fintype c]
    [DecidableEq c] [Fintype d] [DecidableEq d] (σ : State (Prod c d)) :
    marginalPreparationCost σ ≤ entanglementCost σ := by
  unfold entanglementCost marginalPreparationCost
  apply le_sInf
  intro r hr
  apply sInf_le
  rcases hr with ⟨budget, P, herr, hrate⟩
  refine ⟨budget, P, ?_, hrate⟩
  apply squeeze_zero
  · intro n
    exact marginalPreparationError_nonneg n (budget n) σ (P n)
  · intro n
    exact marginalPreparationError_le_preparationError n (budget n) σ (P n)
  · exact herr

/-! ## Statements of the paper's conclusions and conditional reductions -/

/-- The conclusion of Theorem `sm:thm:convert` (Eq. `sm:eq:conversion`),
recorded as a predicate. -/
def ConversionTheoremConclusion {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (α : State (Prod a b)) (σ : State (Prod c d)) : Prop :=
  conversionRate α σ = conversionRateMarginal α σ ∧
    conversionRate α σ = conversionRateCatalytic α σ ∧
    conversionRate α σ = conversionRateCatalyticMarginal α σ

/-- The conclusion of Corollary `sm:cor:cm`: `C_m(σ) = E_C(σ)`. -/
def MarginalCostCorollaryConclusion {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (σ : State (Prod c d)) : Prop :=
  marginalPreparationCost σ = entanglementCost σ

/-- Reciprocal-rate identification: given the equality `R(Φ₂ → σ) = R_m(Φ₂ → σ)`
(from Theorem `sm:thm:convert` applied to a maximally entangled source) and the
reciprocal identifications `R(Φ₂ → σ) = E_C(σ)⁻¹` and
`R_m(Φ₂ → σ) = C_m(σ)⁻¹`, the marginal cost equals the ordinary entanglement
cost.  In `ℝ≥0∞` the convention `1/∞ = 0` is built into inversion. -/
theorem marginalPreparationCost_eq_entanglementCost_of_reciprocal
    {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (φ : State (Prod (Fin 2) (Fin 2))) (σ : State (Prod c d))
    (hconv : conversionRate φ σ = conversionRateMarginal φ σ)
    (hrecE : conversionRate φ σ = (entanglementCost σ)⁻¹)
    (hrecC : conversionRateMarginal φ σ = (marginalPreparationCost σ)⁻¹) :
    MarginalCostCorollaryConclusion σ := by
  have hinv : (conversionRate φ σ)⁻¹ = (conversionRateMarginal φ σ)⁻¹ := by
    rw [hconv]
  rw [hrecE, hrecC] at hinv
  unfold MarginalCostCorollaryConclusion
  simpa using hinv.symm

/-- The maximally entangled two-qubit state `Φ₂`. -/
def phi2State : State (Prod (Fin 2) (Fin 2)) :=
  State.maximallyEntangled (Equiv.refl (Fin 2))

/-- `E_D(Φ₂) ≥ 1`: the identity protocol distills one Bell pair per copy with
zero error. -/
theorem distillableEntanglement_phi2_ge_one :
    (1 : ℝ≥0∞) ≤ distillableEntanglement phi2State := by
  apply le_distillableEntanglement
  refine ⟨fun n => n,
    fun n => identityProtocol (a := BellHalf n) (b := BellHalf n) 0, ?_, ?_⟩
  · have hzero : (fun n : ℕ =>
        distillError 0 n (identityProtocol (a := BellHalf n) (b := BellHalf n) 0)
          (phi2State.tensorPowerBipartite n)) = fun _ : ℕ => (0 : ℝ) := by
      funext n
      unfold distillError
      have hch : distillChannel 0 n
          (identityProtocol (a := BellHalf n) (b := BellHalf n) 0) =
          effectiveChannel 0 (identityProtocol (a := BellHalf n) (b := BellHalf n) 0) := by
        unfold distillChannel effectiveChannel
        rfl
      rw [hch, identityProtocol_effectiveChannel_applyState]
      change traceNorm ((bellResource n).matrix - (bellResource n).matrix) = 0
      simp
    rw [hzero]
    exact tendsto_const_nhds
  · filter_upwards with n
    simp

/-- `E_D(Φ₂) > 0`. -/
theorem distillableEntanglement_phi2_pos :
    0 < distillableEntanglement phi2State :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1) distillableEntanglement_phi2_ge_one

/-- The reciprocal-rate identifications used by Corollary `sm:cor:cm`:
`R(Φ₂ → σ) = E_C(σ)⁻¹` and `R_m(Φ₂ → σ) = C_m(σ)⁻¹`, with `1/∞ = 0`
built into inversion in `ℝ≥0∞`. -/
def ReciprocalRateIdentifications {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (σ : State (Prod c d)) : Prop :=
  conversionRate phi2State σ = (entanglementCost σ)⁻¹ ∧
    conversionRateMarginal phi2State σ = (marginalPreparationCost σ)⁻¹

/-- Corollary `sm:cor:cm` from Theorem `sm:thm:convert` at `α = Φ₂` and the
reciprocal-rate identifications. -/
theorem marginalPreparationCost_eq_entanglementCost_of_reciprocal_identifications
    {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (σ : State (Prod c d))
    (hconv : conversionRate phi2State σ = conversionRateMarginal phi2State σ)
    (hrec : ReciprocalRateIdentifications σ) :
    MarginalCostCorollaryConclusion σ :=
  marginalPreparationCost_eq_entanglementCost_of_reciprocal phi2State σ hconv
    hrec.1 hrec.2

/-- Named interface predicate for the main direction `R_m ≤ R` of Theorem
`sm:thm:convert` (lines 1822–1856), which is not proved in this repository:
the paper's argument symmetrizes a marginal block, repeats it `N` times,
applies the column protocol and repair, and feeds the repair with distilled
Bell pairs.  The present definition records the resulting inequality as an
explicit hypothesis, separately from the GKS catalyst step, so that the
conditional assembly is explicit. -/
def MarginalConversionHypothesis {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (α : State (Prod a b)) (σ : State (Prod c d)) : Prop :=
  conversionRateMarginal α σ ≤ conversionRate α σ

/-- Named interface predicate for the catalyst-amortization step
`R_mc ≤ R_m` of lines 1857–1868, which is not proved in this repository.
The paper's argument (an amortization of Ganardi–Kondra–Streltsov) reuses a
marginal catalytic block `k` times on fresh inputs after preparing the
catalyst to error `≤ ε` on `l_ε` extra source copies; each output pair then
has error at most `ε_m`, and discarding the final catalyst gives an ordinary
marginal protocol with rate `k q / (k m + l_ε)` and marginal error at most
`ε_m + ε`, so `k → ∞` followed by `ε ↓ 0` would yield `R_mc ≤ R_m`.  The
present definition simply records the resulting inequality as an explicit
hypothesis. -/
def GKSAmortizationHypothesis {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (α : State (Prod a b)) (σ : State (Prod c d)) : Prop :=
  conversionRateCatalyticMarginal α σ ≤ conversionRateMarginal α σ

end

end Decoupling.LOCC
