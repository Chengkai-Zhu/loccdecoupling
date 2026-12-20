import Decoupling.LOCC.Core
import Decoupling.LOCC.Operational
import Decoupling.LOCC.AppendMatrix
import Decoupling.LOCC.SignCorrectionStage
import QIT.Information.Renyi.RenyiDPI.Domain

/-!
# Tree combinators and channel algebra (hSim design, task T0)

Issues #39–#41, task T0 of the third revision of the design for discharging
the hypothesis `hSim` of `Decoupling.LOCC.simulation_by_LOCC`.

It contains the tree combinators and channel algebra of that design:

* `MultiRoundLOCC.seq'`, the public verbatim copy of the private `g39b_seq` of
  `Decoupling/LOCC/HighAngleBranch.lean`, with `seq'_realization_map` and
  `seq'_maxBellCost_le`;
* `MultiRoundLOCC.withIdle` with `withIdle_realization_map` and
  `withIdle_maxBellCost`;
* `MultiRoundLOCC.reindex` with `reindex_realization_map` and
  `reindex_maxBellCost`;
* `MultiRoundLOCC.aliceBob_realization_map`;
* `MultiRoundLOCC.realization_map_kronecker`;
* `traceNorm_channel_map_le'`;
* `appendBellResource_map`;
* `inputEquiv`, `inOf`, `inOf_reindex_slots`, `inOf_reindex_slots_whole`;
* file-local regression checks of `seq'`, `withIdle`, `reindex` and
  `aliceBob_realization_map` on `oneSignStageProtocol`.

Four names carry a prime because §4.1's names are already taken by public
declarations of the certified project, which this module must be importable
alongside (the root `Decoupling.lean` imports both of them):

* `Decoupling.LOCC.MultiRoundLOCC.seq`, `.seq_realization_map` and
  `.seq_maxBellCost_le` exist in `Decoupling/Converse/ForcedInsertion.lean`
  (namespace `Decoupling.LOCC.MultiRoundLOCC`).  That public `seq` is **not** a
  substitute for the copy of `g39b_seq`: its terminal leaf is
  `(Q.prependBob B).prependAlice A`, the constructor order reversed from
  `g39b_seq`, so `rfl` against the `g39b_seq` order (which T2's
  `highAngleProtocol_maxBellCost` needs; D9) fails.  Hence `seq'` here.
* `Decoupling.LOCC.traceNorm_channel_map_le` exists in
  `Decoupling/LOCC/ReliabilityConverse.lean` for an endomorphic `Channel X X`
  only.  The general `Channel a b` form that T6 needs (R5) is `…_le'` here.

Two further deviations from the text the design printed for this module:

* the printed statement of `withIdle_realization_map` is ill-typed: the double
  `MatrixMap.kron` on its right-hand side acts on `((a × b) × a₂) × b₂`,
  while the printed `X` lives on `(a × a₂) × (b × b₂)`.  The statement is
  corrected by conjugating with the layout equivalence `idleEquiv`, which is
  therefore a public auxiliary definition;
* `realization_map_kronecker` is a direct corollary of
  `Channel.prod_map_kronecker`, so no induction on the tree is needed.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix

open QIT

namespace Decoupling.LOCC

noncomputable section

/-! ### Private helpers -/

private theorem id_comp_left_t0
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : MatrixMap a b) : (Channel.idChannel b).map.comp Φ = Φ := by
  rw [Channel.idChannel_map_eq_linearMap_id, LinearMap.id_comp]

private theorem comp_id_right_t0
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (Φ : MatrixMap a b) : Φ.comp (Channel.idChannel a).map = Φ := by
  rw [Channel.idChannel_map_eq_linearMap_id, LinearMap.comp_id]

private theorem idChannel_map_t0 {a : Type} [Fintype a] [DecidableEq a] (X : CMatrix a) :
    (Channel.idChannel a).map X = X := by
  rw [Channel.idChannel_map_eq_linearMap_id, LinearMap.id_apply]

/-- Entrywise form of a relabelling channel, as an equality of matrices. -/
private theorem reindex_map_eq_submatrix
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (e : a ≃ b) (X : CMatrix a) :
    (Channel.reindex e).map X = X.submatrix e.symm e.symm := by
  ext i j
  exact reindex_map_apply e X i j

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
private theorem reindex_prod
    {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (e : a ≃ b) (f : c ≃ d) :
    (Channel.reindex e).prod (Channel.reindex f) =
      Channel.reindex (Equiv.prodCongr e f) := by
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
  change MatrixMap.kron (Channel.reindex e).map (Channel.reindex f).map
    (Matrix.single (ia, ic) (ja, jc) (1 : ℂ)) =
      (Channel.reindex (Equiv.prodCongr e f)).map
        (Matrix.single (ia, ic) (ja, jc) (1 : ℂ))
  rw [reindex_map_single]
  rw [show Matrix.single (ia, ic) (ja, jc) (1 : ℂ) =
      Matrix.kronecker (Matrix.single ia ja (1 : ℂ)) (Matrix.single ic jc (1 : ℂ)) by
    exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker, reindex_map_single,
    reindex_map_single]
  exact (single_prod_eq_kronecker_single _ _ _ _).symm

/-- Composing two relabelling channels composes the equivalences. -/
private theorem reindex_comp
    {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] (e : a ≃ b) (f : b ≃ c) :
    (Channel.reindex f).comp (Channel.reindex e) = Channel.reindex (e.trans f) := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  simp only [Channel.comp, LinearMap.comp_apply, reindex_map_eq_submatrix]
  rfl

/-- Relabelling along the identity is the identity channel. -/
private theorem reindex_refl {a : Type} [Fintype a] [DecidableEq a] :
    Channel.reindex (Equiv.refl a) = Channel.idChannel a := by
  rw [Channel.mk.injEq]
  apply LinearMap.ext
  intro X
  rw [reindex_map_eq_submatrix]
  ext i j
  simp [Channel.idChannel, MatrixMap.ofKraus]

private theorem kron_add_left_t0
    {α β γ δ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (Φ Γ : MatrixMap α β) (Ψ : MatrixMap γ δ) :
    MatrixMap.kron (Φ + Γ) Ψ = MatrixMap.kron Φ Ψ + MatrixMap.kron Γ Ψ := by
  apply LinearMap.ext
  intro X
  ext i j
  simp only [MatrixMap.kron]
  show (∑ jc : γ, ∑ jc' : γ, ∑ ia : α, ∑ ia' : α,
      X (ia, jc) (ia', jc') * (Φ (Matrix.single ia ia' 1) i.1 j.1 +
        Γ (Matrix.single ia ia' 1) i.1 j.1) *
        Ψ (Matrix.single jc jc' 1) i.2 j.2) =
    ((∑ jc : γ, ∑ jc' : γ, ∑ ia : α, ∑ ia' : α,
        X (ia, jc) (ia', jc') * Φ (Matrix.single ia ia' 1) i.1 j.1 *
          Ψ (Matrix.single jc jc' 1) i.2 j.2) +
    (∑ jc : γ, ∑ jc' : γ, ∑ ia : α, ∑ ia' : α,
        X (ia, jc) (ia', jc') * Γ (Matrix.single ia ia' 1) i.1 j.1 *
          Ψ (Matrix.single jc jc' 1) i.2 j.2))
  simp only [mul_add, add_mul, Finset.sum_add_distrib]

private theorem kron_sum_left_t0
    {α β γ δ ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] [Fintype ι]
    (Φ : ι → MatrixMap α β) (Ψ : MatrixMap γ δ) :
    MatrixMap.kron (∑ i, Φ i) Ψ = ∑ i, MatrixMap.kron (Φ i) Ψ := by
  classical
  have hsum : ∀ s : Finset ι,
      MatrixMap.kron (∑ i ∈ s, Φ i) Ψ = ∑ i ∈ s, MatrixMap.kron (Φ i) Ψ := by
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
        rw [kron_add_left_t0, ih]
  simpa using hsum Finset.univ

private theorem kron_comp_t0
    {α β γ δ η θ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    [Fintype η] [DecidableEq η] [Fintype θ] [DecidableEq θ]
    (Φ₁ : MatrixMap α β) (Ψ₁ : MatrixMap γ δ) (Φ₂ : MatrixMap η α) (Ψ₂ : MatrixMap θ γ) :
    (MatrixMap.kron Φ₁ Ψ₁).comp (MatrixMap.kron Φ₂ Ψ₂) =
      MatrixMap.kron (Φ₁.comp Φ₂) (Ψ₁.comp Ψ₂) := by
  apply LinearMap.ext
  intro X
  exact MatrixMap.kron_comp_apply_general Φ₁ Ψ₁ Φ₂ Ψ₂ X

private theorem submatrix_submatrix_t0
    {α β : Type} (M : CMatrix β) (e : α ≃ β) :
    (M.submatrix e e).submatrix e.symm e.symm = M := by
  ext i j
  simp [Matrix.submatrix, e.apply_symm_apply]

private theorem submatrix_sum_t0
    {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
    (A : ι → CMatrix α) (f g : β → α) :
    (∑ i, A i).submatrix f g = ∑ i, (A i).submatrix f g := by
  ext x y
  simp [Matrix.submatrix, Matrix.sum_apply]

private theorem idChannel_prod_map
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    (Channel.idChannel (Prod A B)).map =
      MatrixMap.kron (Channel.idChannel A).map (Channel.idChannel B).map := by
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single (Channel.idChannel (Prod A B)).map X]
  rw [MatrixMap.map_eq_sum_single
    (MatrixMap.kron (Channel.idChannel A).map (Channel.idChannel B).map) X]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [show Matrix.single i j (1 : ℂ) =
      Matrix.kronecker (Matrix.single i.1 j.1 (1 : ℂ))
        (Matrix.single i.2 j.2 (1 : ℂ)) by
    exact single_prod_eq_kronecker_single _ _ _ _]
  rw [MatrixMap.kron_apply_kronecker]
  rw [Channel.idChannel_map_eq_linearMap_id (α := A),
    Channel.idChannel_map_eq_linearMap_id (α := B),
    Channel.idChannel_map_eq_linearMap_id (α := Prod A B)]
  rfl

/-! ### Sequential composition -/

/-- Sequential composition; **verbatim** public copy of the private `g39b_seq` of
    `HighAngleBranch` (same signature, same `induction P` body, so that `MultiRoundLOCC.seq' P Q`
    and `g39b_seq P Q` are definitionally equal; D9).

    Named `seq'` because `Decoupling.LOCC.MultiRoundLOCC.seq` is already public in
    `Decoupling/Converse/ForcedInsertion.lean`; that one builds the terminal leaf as
    `(Q.prependBob B).prependAlice A`, which is *not* definitionally equal to `g39b_seq`. -/
def MultiRoundLOCC.seq' {a b c d e f : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    [Fintype f] [DecidableEq f] (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d e f) :
    MultiRoundLOCC a b e f := by
  induction P with
  | terminal A B => exact (Q.prependAlice A).prependBob B
  | alice M cost next ih => exact .alice M cost (fun result => ih result Q)
  | bob M cost next ih => exact .bob M cost (fun result => ih result Q)

/-- The realization of a sequential composition is the composition of the
realizations. -/
theorem MultiRoundLOCC.seq'_realization_map {a b c d e f : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e] [Fintype f] [DecidableEq f]
    (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d e f) :
    (P.seq' Q).realization.map = Q.realization.map.comp P.realization.map := by
  induction P with
  | terminal A B =>
      change ((Q.prependAlice A).prependBob B).realization.map =
        Q.realization.map.comp (A.prod B).map
      rw [MultiRoundLOCC.prependBob_realization_map,
        MultiRoundLOCC.prependAlice_realization_map]
      apply LinearMap.ext
      intro X
      simp only [LinearMap.comp_apply]
      congr 1
      change MatrixMap.kron A.map (Channel.idChannel _).map
        (MatrixMap.kron (Channel.idChannel _).map B.map X) =
          MatrixMap.kron A.map B.map X
      rw [MatrixMap.kron_comp_apply_general, id_comp_left_t0, comp_id_right_t0]
  | alice M cost next ih =>
      apply LinearMap.ext
      intro X
      simp only [MultiRoundLOCC.seq', MultiRoundLOCC.realization, instrumentChannel,
        LinearMap.comp_apply, LinearMap.sum_apply]
      change (∑ result, ((next result).seq' Q).realization.map
        (MatrixMap.kron (M.branch result) (Channel.idChannel _).map X)) =
          Q.realization.map (∑ result, (next result).realization.map
            (MatrixMap.kron (M.branch result) (Channel.idChannel _).map X))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro result _
      exact LinearMap.congr_fun (ih result Q) _
  | bob M cost next ih =>
      apply LinearMap.ext
      intro X
      simp only [MultiRoundLOCC.seq', MultiRoundLOCC.realization, instrumentChannel,
        LinearMap.comp_apply, LinearMap.sum_apply]
      change (∑ result, ((next result).seq' Q).realization.map
        (MatrixMap.kron (Channel.idChannel _).map (M.branch result) X)) =
          Q.realization.map (∑ result, (next result).realization.map
            (MatrixMap.kron (Channel.idChannel _).map (M.branch result) X))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro result _
      exact LinearMap.congr_fun (ih result Q) _

/-- The Bell cost of a sequential composition is at most the sum of the two
costs. -/
theorem MultiRoundLOCC.seq'_maxBellCost_le {a b c d e f : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e] [Fintype f] [DecidableEq f]
    (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d e f) :
    (P.seq' Q).maxBellCost ≤ P.maxBellCost + Q.maxBellCost := by
  induction P with
  | terminal A B => simp [MultiRoundLOCC.seq']
  | alice M cost next ih =>
      change (Finset.univ.sup fun result =>
        cost result + ((next result).seq' Q).maxBellCost) ≤
          (Finset.univ.sup fun result => cost result + (next result).maxBellCost) +
            Q.maxBellCost
      apply Finset.sup_le
      intro result
      have hhead := Finset.le_sup
        (f := fun result => cost result + (next result).maxBellCost)
        (Finset.mem_univ result)
      have htail := ih result Q
      omega
  | bob M cost next ih =>
      change (Finset.univ.sup fun result =>
        cost result + ((next result).seq' Q).maxBellCost) ≤
          (Finset.univ.sup fun result => cost result + (next result).maxBellCost) +
            Q.maxBellCost
      apply Finset.sup_le
      intro result
      have hhead := Finset.le_sup
        (f := fun result => cost result + (next result).maxBellCost)
        (Finset.mem_univ result)
      have htail := ih result Q
      omega

/-! ### Idle spectators -/

/-- Layout equivalence between the register order of `withIdle` (data and
spectator on each side) and the data-first order of the double
`MatrixMap.kron`.  It corrects the ill-typed statement of `withIdle_realization_map`
that the design printed (see the module docstring). -/
def idleEquiv (a b a₂ b₂ : Type) : (a × a₂) × (b × b₂) ≃ ((a × b) × a₂) × b₂ where
  toFun x := (((x.1.1, x.2.1), x.1.2), x.2.2)
  invFun x := ((x.1.1.1, x.1.2), (x.1.1.2, x.2))
  left_inv x := by
    rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    rfl
  right_inv x := by
    rcases x with ⟨⟨⟨_, _⟩, _⟩, _⟩
    rfl

/-- Regrouping a four-factor Kronecker product of matrix maps: the map acting on
the data factor of Alice's and Bob's registers with two idle spectators equals
the data-first double `MatrixMap.kron`, up to the layout equivalence. -/
private theorem kron_idle_rearrange
    {α β γ δ α₂ β₂ γ₂ δ₂ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    [Fintype α₂] [DecidableEq α₂] [Fintype β₂] [DecidableEq β₂]
    [Fintype γ₂] [DecidableEq γ₂] [Fintype δ₂] [DecidableEq δ₂]
    (Φ : MatrixMap α β) (Ψ : MatrixMap γ δ) (Φ₂ : MatrixMap α₂ β₂) (Ψ₂ : MatrixMap γ₂ δ₂) :
    MatrixMap.kron (MatrixMap.kron Φ Φ₂) (MatrixMap.kron Ψ Ψ₂) =
      (Channel.reindex (idleEquiv β δ β₂ δ₂).symm).map.comp
        ((MatrixMap.kron (MatrixMap.kron (MatrixMap.kron Φ Ψ) Φ₂) Ψ₂).comp
          (Channel.reindex (idleEquiv α γ α₂ γ₂)).map) := by
  apply LinearMap.ext
  intro X
  rw [MatrixMap.map_eq_sum_single (MatrixMap.kron (MatrixMap.kron Φ Φ₂) (MatrixMap.kron Ψ Ψ₂)) X]
  rw [MatrixMap.map_eq_sum_single
    ((Channel.reindex (idleEquiv β δ β₂ δ₂).symm).map.comp
      ((MatrixMap.kron (MatrixMap.kron (MatrixMap.kron Φ Ψ) Φ₂) Ψ₂).comp
        (Channel.reindex (idleEquiv α γ α₂ γ₂)).map)) X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [LinearMap.comp_apply]
  rw [reindex_map_single]
  have hsingleL : Matrix.single (idleEquiv α γ α₂ γ₂ i) (idleEquiv α γ α₂ γ₂ j) (1 : ℂ) =
      Matrix.kronecker
        (Matrix.kronecker
          (Matrix.kronecker (Matrix.single i.1.1 j.1.1 (1 : ℂ))
            (Matrix.single i.2.1 j.2.1 (1 : ℂ)))
          (Matrix.single i.1.2 j.1.2 (1 : ℂ)))
        (Matrix.single i.2.2 j.2.2 (1 : ℂ)) := by
    change Matrix.single (((i.1.1, i.2.1), i.1.2), i.2.2)
        (((j.1.1, j.2.1), j.1.2), j.2.2) (1 : ℂ) = _
    rw [single_prod_eq_kronecker_single ((i.1.1, i.2.1), i.1.2)
        ((j.1.1, j.2.1), j.1.2) i.2.2 j.2.2,
      single_prod_eq_kronecker_single (i.1.1, i.2.1) (j.1.1, j.2.1) i.1.2 j.1.2,
      single_prod_eq_kronecker_single i.1.1 j.1.1 i.2.1 j.2.1]
  have hsingleR : Matrix.single i j (1 : ℂ) =
      Matrix.kronecker
        (Matrix.kronecker (Matrix.single i.1.1 j.1.1 (1 : ℂ))
          (Matrix.single i.1.2 j.1.2 (1 : ℂ)))
        (Matrix.kronecker (Matrix.single i.2.1 j.2.1 (1 : ℂ))
          (Matrix.single i.2.2 j.2.2 (1 : ℂ))) := by
    rw [single_prod_eq_kronecker_single i.1 j.1 i.2 j.2,
      single_prod_eq_kronecker_single i.1.1 j.1.1 i.1.2 j.1.2,
      single_prod_eq_kronecker_single i.2.1 j.2.1 i.2.2 j.2.2]
  rw [hsingleL, hsingleR]
  simp only [MatrixMap.kron_apply_kronecker]
  rw [reindex_map_eq_submatrix]
  ext ⟨⟨p, r⟩, ⟨s, q⟩⟩ ⟨⟨p', r'⟩, ⟨s', q'⟩⟩
  simp only [Equiv.symm_symm, idleEquiv, Equiv.coe_fn_mk, Matrix.submatrix_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply]
  ring

/-- The applied form of `kron_idle_rearrange`. -/
private theorem kron_idle_rearrange_apply
    {α β γ δ α₂ β₂ γ₂ δ₂ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    [Fintype α₂] [DecidableEq α₂] [Fintype β₂] [DecidableEq β₂]
    [Fintype γ₂] [DecidableEq γ₂] [Fintype δ₂] [DecidableEq δ₂]
    (Φ : MatrixMap α β) (Ψ : MatrixMap γ δ) (Φ₂ : MatrixMap α₂ β₂) (Ψ₂ : MatrixMap γ₂ δ₂)
    (X : CMatrix ((α × α₂) × (γ × γ₂))) :
    MatrixMap.kron (MatrixMap.kron Φ Φ₂) (MatrixMap.kron Ψ Ψ₂) X =
      (MatrixMap.kron (MatrixMap.kron (MatrixMap.kron Φ Ψ) Φ₂) Ψ₂
        (X.submatrix (idleEquiv α γ α₂ γ₂).symm (idleEquiv α γ α₂ γ₂).symm)).submatrix
        (idleEquiv β δ β₂ δ₂) (idleEquiv β δ β₂ δ₂) := by
  rw [kron_idle_rearrange Φ Ψ Φ₂ Ψ₂]
  simp only [LinearMap.comp_apply, reindex_map_eq_submatrix, Equiv.symm_symm]

/-- Tensor a tree with untouched spectators `a₂` (Alice) and `b₂` (Bob). -/
def MultiRoundLOCC.withIdle {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] (P : MultiRoundLOCC a b c d)
    (a₂ b₂ : Type) [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂] :
    MultiRoundLOCC (a × a₂) (b × b₂) (c × a₂) (d × b₂) := by
  induction P with
  | terminal A B =>
      exact .terminal (A.prod (Channel.idChannel a₂)) (B.prod (Channel.idChannel b₂))
  | alice M cost next ih => exact .alice (M.prodIdRight (R := a₂)) cost (fun result => ih result)
  | bob M cost next ih => exact .bob (M.prodIdRight (R := b₂)) cost (fun result => ih result)

/-- The realization of a tree with idle spectators is the double
`MatrixMap.kron` of the tree's realization with the two identity channels, in
the data-first register order `((a × b) × a₂) × b₂`, conjugated by the layout
equivalence `idleEquiv`.  (The printed statement of §4.1 omits the two
conjugations and is ill-typed; see the report.) -/
theorem MultiRoundLOCC.withIdle_realization_map {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (P : MultiRoundLOCC a b c d) (a₂ b₂ : Type) [Fintype a₂] [DecidableEq a₂]
    [Fintype b₂] [DecidableEq b₂] (X : CMatrix ((a × a₂) × (b × b₂))) :
    (P.withIdle a₂ b₂).realization.map X =
      (MatrixMap.kron (MatrixMap.kron P.realization.map (Channel.idChannel a₂).map)
        (Channel.idChannel b₂).map
        (X.submatrix (idleEquiv a b a₂ b₂).symm (idleEquiv a b a₂ b₂).symm)).submatrix
        (idleEquiv c d a₂ b₂) (idleEquiv c d a₂ b₂) := by
  induction P with
  | @terminal a b c d _ _ _ _ _ _ _ _ A B =>
      exact kron_idle_rearrange_apply A.map B.map (Channel.idChannel a₂).map
        (Channel.idChannel b₂).map X
  | @alice a b c d a' o _ _ _ _ _ _ _ _ _ _ _ M cost next ih =>
      simp only [MultiRoundLOCC.withIdle, MultiRoundLOCC.realization, instrumentChannel,
        FiniteInstrument.prodIdRight_branch, idChannel_prod_map,
        LinearMap.sum_apply, LinearMap.comp_apply]
      change (∑ result : o, ((next result).withIdle a₂ b₂).realization.map
          (MatrixMap.kron (MatrixMap.kron (M.branch result) (Channel.idChannel a₂).map)
            (MatrixMap.kron (Channel.idChannel b).map (Channel.idChannel b₂).map) X)) =
        (MatrixMap.kron (MatrixMap.kron (MultiRoundLOCC.alice M cost next).realization.map
            (Channel.idChannel a₂).map) (Channel.idChannel b₂).map
          (X.submatrix (idleEquiv a b a₂ b₂).symm (idleEquiv a b a₂ b₂).symm)).submatrix
          (idleEquiv c d a₂ b₂) (idleEquiv c d a₂ b₂)
      have hstep : ∀ result : o, ((next result).withIdle a₂ b₂).realization.map
          (MatrixMap.kron (MatrixMap.kron (M.branch result) (Channel.idChannel a₂).map)
            (MatrixMap.kron (Channel.idChannel b).map (Channel.idChannel b₂).map) X) =
          (MatrixMap.kron (MatrixMap.kron ((next result).realization.map.comp
              (MatrixMap.kron (M.branch result) (Channel.idChannel b).map))
            (Channel.idChannel a₂).map) (Channel.idChannel b₂).map
            (X.submatrix (idleEquiv a b a₂ b₂).symm (idleEquiv a b a₂ b₂).symm)).submatrix
            (idleEquiv c d a₂ b₂) (idleEquiv c d a₂ b₂) := by
        intro result
        rw [kron_idle_rearrange_apply (M.branch result) (Channel.idChannel b).map
          (Channel.idChannel a₂).map (Channel.idChannel b₂).map X]
        rw [ih result _]
        rw [submatrix_submatrix_t0]
        congr 1
        simp only [MatrixMap.kron_comp_apply_general, kron_comp_t0, comp_id_right_t0]
      rw [Finset.sum_congr rfl fun result _ => hstep result]
      rw [← submatrix_sum_t0, ← LinearMap.sum_apply]
      have hsum : (∑ result, MatrixMap.kron (MatrixMap.kron ((next result).realization.map.comp
            (MatrixMap.kron (M.branch result) (Channel.idChannel b).map))
          (Channel.idChannel a₂).map) (Channel.idChannel b₂).map) =
        MatrixMap.kron (MatrixMap.kron (MultiRoundLOCC.alice M cost next).realization.map
          (Channel.idChannel a₂).map) (Channel.idChannel b₂).map := by
        rw [← kron_sum_left_t0, ← kron_sum_left_t0]
        rfl
      rw [hsum]
  | @bob a b c d b' o _ _ _ _ _ _ _ _ _ _ _ M cost next ih =>
      simp only [MultiRoundLOCC.withIdle, MultiRoundLOCC.realization, instrumentChannel,
        FiniteInstrument.prodIdRight_branch, prodIdLeft_branch, idChannel_prod_map,
        LinearMap.sum_apply, LinearMap.comp_apply]
      change (∑ result : o, ((next result).withIdle a₂ b₂).realization.map
          (MatrixMap.kron (MatrixMap.kron (Channel.idChannel a).map (Channel.idChannel a₂).map)
            (MatrixMap.kron (M.branch result) (Channel.idChannel b₂).map) X)) =
        (MatrixMap.kron (MatrixMap.kron (MultiRoundLOCC.bob M cost next).realization.map
            (Channel.idChannel a₂).map) (Channel.idChannel b₂).map
          (X.submatrix (idleEquiv a b a₂ b₂).symm (idleEquiv a b a₂ b₂).symm)).submatrix
          (idleEquiv c d a₂ b₂) (idleEquiv c d a₂ b₂)
      have hstep : ∀ result : o, ((next result).withIdle a₂ b₂).realization.map
          (MatrixMap.kron (MatrixMap.kron (Channel.idChannel a).map (Channel.idChannel a₂).map)
            (MatrixMap.kron (M.branch result) (Channel.idChannel b₂).map) X) =
          (MatrixMap.kron (MatrixMap.kron ((next result).realization.map.comp
              (MatrixMap.kron (Channel.idChannel a).map (M.branch result)))
            (Channel.idChannel a₂).map) (Channel.idChannel b₂).map
            (X.submatrix (idleEquiv a b a₂ b₂).symm (idleEquiv a b a₂ b₂).symm)).submatrix
            (idleEquiv c d a₂ b₂) (idleEquiv c d a₂ b₂) := by
        intro result
        rw [kron_idle_rearrange_apply (Channel.idChannel a).map (M.branch result)
          (Channel.idChannel a₂).map (Channel.idChannel b₂).map X]
        rw [ih result _]
        rw [submatrix_submatrix_t0]
        congr 1
        simp only [MatrixMap.kron_comp_apply_general, kron_comp_t0, comp_id_right_t0]
      rw [Finset.sum_congr rfl fun result _ => hstep result]
      rw [← submatrix_sum_t0, ← LinearMap.sum_apply]
      have hsum : (∑ result, MatrixMap.kron (MatrixMap.kron ((next result).realization.map.comp
            (MatrixMap.kron (Channel.idChannel a).map (M.branch result)))
          (Channel.idChannel a₂).map) (Channel.idChannel b₂).map) =
        MatrixMap.kron (MatrixMap.kron (MultiRoundLOCC.bob M cost next).realization.map
          (Channel.idChannel a₂).map) (Channel.idChannel b₂).map := by
        rw [← kron_sum_left_t0, ← kron_sum_left_t0]
        rfl
      rw [hsum]

/-- Idle spectators do not change the Bell cost. -/
theorem MultiRoundLOCC.withIdle_maxBellCost {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (P : MultiRoundLOCC a b c d) (a₂ b₂ : Type) [Fintype a₂] [DecidableEq a₂]
    [Fintype b₂] [DecidableEq b₂] :
    (P.withIdle a₂ b₂).maxBellCost = P.maxBellCost := by
  induction P with
  | terminal A B => rfl
  | alice M cost next ih =>
      simp only [MultiRoundLOCC.withIdle, MultiRoundLOCC.maxBellCost]
      apply Finset.sup_congr rfl
      intro result _
      exact congrArg (fun n => cost result + n) (ih result)
  | bob M cost next ih =>
      simp only [MultiRoundLOCC.withIdle, MultiRoundLOCC.maxBellCost]
      apply Finset.sup_congr rfl
      intro result _
      exact congrArg (fun n => cost result + n) (ih result)

/-! ### Relabelling along equivalences -/

/-- Transport along equivalences, built from the existing `prependAlice/Bob`,
`postprocessAlice/Bob` and `Channel.reindex` (no new recursion). -/
def MultiRoundLOCC.reindex {a b c d a' b' c' d' : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b'] [Fintype c'] [DecidableEq c']
    [Fintype d'] [DecidableEq d'] (P : MultiRoundLOCC a b c d)
    (eA : a' ≃ a) (eB : b' ≃ b) (eC : c ≃ c') (eD : d ≃ d') : MultiRoundLOCC a' b' c' d' :=
  ((P.postprocessAlice (Channel.reindex eC)).postprocessBob (Channel.reindex eD)).prependAlice
    (Channel.reindex eA) |>.prependBob (Channel.reindex eB)

theorem MultiRoundLOCC.reindex_realization_map {a b c d a' b' c' d' : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d]
    [DecidableEq d] [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b'] [Fintype c']
    [DecidableEq c'] [Fintype d'] [DecidableEq d'] (P : MultiRoundLOCC a b c d)
    (eA : a' ≃ a) (eB : b' ≃ b) (eC : c ≃ c') (eD : d ≃ d') :
    (P.reindex eA eB eC eD).realization.map =
      ((Channel.reindex (Equiv.prodCongr eC eD)).map).comp
        (P.realization.map.comp ((Channel.reindex (Equiv.prodCongr eA eB)).map)) := by
  have hpre : ((Channel.reindex eA).prod (Channel.idChannel b)).comp
      ((Channel.idChannel a').prod (Channel.reindex eB)) =
      Channel.reindex (Equiv.prodCongr eA eB) := by
    rw [← reindex_refl (a := b), ← reindex_refl (a := a'), reindex_prod, reindex_prod,
      reindex_comp]
    exact congrArg Channel.reindex (Equiv.ext fun _ => rfl)
  have hpost : ((Channel.idChannel c').prod (Channel.reindex eD)).comp
      ((Channel.reindex eC).prod (Channel.idChannel d)) =
      Channel.reindex (Equiv.prodCongr eC eD) := by
    rw [← reindex_refl (a := c'), ← reindex_refl (a := d), reindex_prod, reindex_prod,
      reindex_comp]
    exact congrArg Channel.reindex (Equiv.ext fun _ => rfl)
  simp only [MultiRoundLOCC.reindex, MultiRoundLOCC.prependBob_realization_map,
    MultiRoundLOCC.prependAlice_realization_map, MultiRoundLOCC.postprocessBob_realization_map,
    MultiRoundLOCC.postprocessAlice_realization_map, LinearMap.comp_assoc]
  rw [show ((Channel.reindex eA).prod (Channel.idChannel b)).map.comp
      ((Channel.idChannel a').prod (Channel.reindex eB)).map =
      (Channel.reindex (Equiv.prodCongr eA eB)).map from congrArg Channel.map hpre]
  rw [← LinearMap.comp_assoc
      (f := P.realization.map.comp (Channel.reindex (Equiv.prodCongr eA eB)).map)
      (g := ((Channel.reindex eC).prod (Channel.idChannel d)).map)
      (h := ((Channel.idChannel c').prod (Channel.reindex eD)).map)]
  rw [show ((Channel.idChannel c').prod (Channel.reindex eD)).map.comp
      ((Channel.reindex eC).prod (Channel.idChannel d)).map =
      (Channel.reindex (Equiv.prodCongr eC eD)).map from congrArg Channel.map hpost]

theorem MultiRoundLOCC.reindex_maxBellCost {a b c d a' b' c' d' : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b'] [Fintype c'] [DecidableEq c']
    [Fintype d'] [DecidableEq d'] (P : MultiRoundLOCC a b c d)
    (eA : a' ≃ a) (eB : b' ≃ b) (eC : c ≃ c') (eD : d ≃ d') :
    (P.reindex eA eB eC eD).maxBellCost = P.maxBellCost := by
  simp [MultiRoundLOCC.reindex]

/-! ### Alice-then-Bob nodes -/

/-- An Alice instrument followed by a Bob instrument whose continuation depends on both. -/
theorem MultiRoundLOCC.aliceBob_realization_map {a b c d a' b' o₁ o₂ : Type} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d]
    [DecidableEq d] [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b'] [Fintype o₁]
    [Fintype o₂]
    (M : FiniteInstrument a a' o₁) (N : FiniteInstrument b b' o₂) (c₁ : o₁ → ℕ) (c₂ : o₂ → ℕ)
    (next : o₁ → o₂ → MultiRoundLOCC a' b' c d) (X : CMatrix (a × b)) :
    (MultiRoundLOCC.alice M c₁ (fun r₁ => MultiRoundLOCC.bob N c₂ (fun r₂ => next r₁ r₂))).realization.map X =
      ∑ r₁ : o₁, ∑ r₂ : o₂, (next r₁ r₂).realization.map (MatrixMap.kron (M.branch r₁) (N.branch r₂) X) := by
  simp only [MultiRoundLOCC.realization, instrumentChannel, FiniteInstrument.prodIdRight_branch,
    prodIdLeft_branch, LinearMap.sum_apply, LinearMap.comp_apply]
  have hstep : ∀ r₁ : o₁, ∀ r₂ : o₂,
      MatrixMap.kron (Channel.idChannel a').map (N.branch r₂)
        (MatrixMap.kron (M.branch r₁) (Channel.idChannel b).map X) =
        MatrixMap.kron (M.branch r₁) (N.branch r₂) X := by
    intro r₁ r₂
    rw [MatrixMap.kron_comp_apply_general, id_comp_left_t0, comp_id_right_t0]
  rw [Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by
    rw [hstep r₁ r₂]]

/-! ### Reference registers -/

/-- **NEW.** A tree commutes with an untouched reference register. -/
theorem MultiRoundLOCC.realization_map_kronecker {a b c d r : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype r] [DecidableEq r] (P : MultiRoundLOCC a b c d)
    (Y : CMatrix r) (Z : CMatrix (Prod a b)) :
    ((Channel.idChannel r).prod P.realization).map (Matrix.kronecker Y Z) =
      Matrix.kronecker Y (P.realization.map Z) := by
  rw [Channel.prod_map_kronecker, idChannel_map_t0]

/-- Every channel is trace-norm contractive (general `Channel a b` form).

    Named `…_le'` because `Decoupling.LOCC.traceNorm_channel_map_le` is already public
    in `Decoupling/LOCC/ReliabilityConverse.lean` for an endomorphic `Channel X X`
    only; the channel `S ↦ (id_r ⊗ loopTree)(τ ⊗ S)` of R5 is not endomorphic. -/
theorem traceNorm_channel_map_le' {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (Φ : Channel a b) (X : CMatrix a) :
    traceNorm (Φ.map X) ≤ traceNorm X := by
  obtain ⟨K, hK⟩ := MatrixMap.exists_kraus_of_choi_psd Φ.map Φ.completelyPositive
  have hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K) := by
    rw [← hK]
    exact Φ.tracePreserving
  rw [hK]
  exact MatrixMap.traceNorm_contract_ofKraus_of_tracePreserving K hTP X

/-! ### The Bell-resource append on arbitrary matrices -/

/-- **NEW (M4).** The Bell-resource append on arbitrary matrices, in `map` form. -/
theorem appendBellResource_map {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (budget : ℕ) (X : CMatrix (Prod a b)) :
    (appendBellResource (a := a) (b := b) budget).map X =
      (Matrix.kronecker X (bellResource budget).matrix).submatrix
        (resourceInputEquiv a b (BellHalf budget)).symm
        (resourceInputEquiv a b (BellHalf budget)).symm := by
  ext p p'
  rw [appendBellResource_apply budget X p p']
  simp only [Matrix.submatrix_apply, resourceInputEquiv, Equiv.coe_fn_symm_mk,
    Matrix.kronecker, Matrix.kroneckerMap_apply]

/-! ### The node input layout -/

/-- The input layout used by every node lemma: reference, data, and the two slot registers. -/
def inputEquiv (r a b e : Type) : (r × (a × b)) × (e × e) ≃ r × ((a × e) × (b × e)) where
  toFun x := (x.1.1, ((x.1.2.1, x.2.1), (x.1.2.2, x.2.2)))
  invFun y := ((y.1, (y.2.1.1, y.2.2.1)), (y.2.1.2, y.2.2.2))
  left_inv x := by
    rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    rfl
  right_inv y := by
    rcases y with ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    rfl

/-- Insert two slot registers `e` (one per party) after the data registers, with
the reference register left untouched. -/
def inOf {r a b : Type} {e : Type} [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (X : CMatrix (r × (a × b))) (S : CMatrix (e × e)) :
    CMatrix (r × ((a × e) × (b × e))) :=
  (Matrix.kronecker X S).submatrix (inputEquiv r a b e).symm (inputEquiv r a b e).symm

/-- Entrywise form of `inOf`. -/
private theorem inOf_apply {r a b e : Type} [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (X : CMatrix (r × (a × b))) (S : CMatrix (e × e))
    (ρ ρ' : r) (α α' : a) (β β' : b) (σ σ' τ τ' : e) :
    inOf X S (ρ, ((α, σ), (β, τ))) (ρ', ((α', σ'), (β', τ'))) =
      X (ρ, (α, β)) (ρ', (α', β')) * S (σ, τ) (σ', τ') := by
  simp only [inOf, Matrix.submatrix_apply, inputEquiv, Equiv.coe_fn_symm_mk,
    Matrix.kronecker, Matrix.kroneckerMap_apply]

/-- **D13.** Naturality of `inOf` under a reindexing `ε : e' ≃ e` of the slot register, which
reindexes the data registers with it; the reference is an idler. -/
theorem inOf_reindex_slots {r a b e e' : Type} [Fintype r] [DecidableEq r] [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e] [Fintype e']
    [DecidableEq e'] (ε : e' ≃ e) (X : CMatrix (r × (a × b))) (S : CMatrix (e' × e')) :
    ((Channel.idChannel r).prod (Channel.reindex
        (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl a) ε) (Equiv.prodCongr (Equiv.refl b) ε)))).map
        (inOf X S) = inOf X (S.submatrix (Equiv.prodCongr ε ε).symm (Equiv.prodCongr ε ε).symm) := by
  rw [← reindex_refl (a := r), reindex_prod]
  ext ⟨ρ, w⟩ ⟨ρ', w'⟩
  rw [reindex_map_apply]
  rcases w with ⟨⟨α, σ⟩, ⟨β, τ⟩⟩
  rcases w' with ⟨⟨α', σ'⟩, ⟨β', τ'⟩⟩
  show inOf X S (ρ, ((α, ε.symm σ), (β, ε.symm τ))) (ρ', ((α', ε.symm σ'), (β', ε.symm τ'))) =
    inOf X (S.submatrix (Equiv.prodCongr ε ε).symm (Equiv.prodCongr ε ε).symm)
      (ρ, ((α, σ), (β, τ))) (ρ', ((α', σ'), (β', τ')))
  rw [inOf_apply, inOf_apply, Matrix.submatrix_apply]
  rfl

/-- **D13.** The mirror: the same reindexing applied to the whole register, reference included. -/
theorem inOf_reindex_slots_whole {r a b e e' : Type} [Fintype r] [DecidableEq r] [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e] [Fintype e']
    [DecidableEq e'] (ε : e' ≃ e) (X : CMatrix (r × (a × b))) (S : CMatrix (e' × e')) :
    (Channel.reindex (Equiv.prodCongr (Equiv.refl r)
        (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl a) ε)
          (Equiv.prodCongr (Equiv.refl b) ε)))).map (inOf X S) =
      inOf X (S.submatrix (Equiv.prodCongr ε ε).symm (Equiv.prodCongr ε ε).symm) := by
  ext ⟨ρ, w⟩ ⟨ρ', w'⟩
  rw [reindex_map_apply]
  rcases w with ⟨⟨α, σ⟩, ⟨β, τ⟩⟩
  rcases w' with ⟨⟨α', σ'⟩, ⟨β', τ'⟩⟩
  show inOf X S (ρ, ((α, ε.symm σ), (β, ε.symm τ))) (ρ', ((α', ε.symm σ'), (β', ε.symm τ'))) =
    inOf X (S.submatrix (Equiv.prodCongr ε ε).symm (Equiv.prodCongr ε ε).symm)
      (ρ, ((α, σ), (β, τ))) (ρ', ((α', σ'), (β', τ')))
  rw [inOf_apply, inOf_apply, Matrix.submatrix_apply]
  rfl

/-! ### File-local regression checks on `oneSignStageProtocol` -/

/-- `aliceBob_realization_map` recovers the transcript expansion of the integrated
one-stage protocol, which is also the double sum of the transcript maps of
`SignCorrectionStage` (cross-check against that module). -/
private theorem reg_aliceBob_oneSignStage {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b]
    (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1) (X : CMatrix ((a × Fin 2) × (b × Fin 2))) :
    (oneSignStageProtocol A B hA hA2 hB hB2).realization.map X =
      ∑ m : Fin 2, ∑ n : Fin 2, MatrixMap.kron ((controlledXInstrument A hA hA2).branch m)
        ((controlledXInstrument B hB hB2).branch n) X ∧
    ∑ m : Fin 2, ∑ n : Fin 2, MatrixMap.kron ((controlledXInstrument A hA hA2).branch m)
        ((controlledXInstrument B hB hB2).branch n) X =
      ∑ mn : Fin 2 × Fin 2, oneSignStageTranscriptMap A B hA hA2 hB hB2 mn X := by
  refine ⟨?_, ?_⟩
  · simp only [oneSignStageProtocol]
    have h := MultiRoundLOCC.aliceBob_realization_map (controlledXInstrument A hA hA2)
      (controlledXInstrument B hB hB2) (fun _ => 0) (fun _ => 0)
      (fun _ _ => MultiRoundLOCC.terminal (Channel.idChannel a) (Channel.idChannel b)) X
    rw [h]
    rw [show (MultiRoundLOCC.terminal (Channel.idChannel a) (Channel.idChannel b)).realization.map =
      MatrixMap.kron (Channel.idChannel a).map (Channel.idChannel b).map from rfl]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    simp only [MatrixMap.kron_comp_apply_general, id_comp_left_t0]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    rw [oneSignStageTranscriptMap_apply]

/-- A one-stage protocol with an idle qubit on each side, followed by a second one-stage
protocol that measures the idle qubits; the input of the composite is regrouped with
`reindex`.  The realization is the composition of the reindexed realizations and the
Bell cost stays zero. -/
private theorem reg_seq_withIdle_reindex_oneSignStage {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b]
    (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1)
    (A' : CMatrix a) (B' : CMatrix b)
    (hA' : A'.IsHermitian) (hA'2 : A' * A' = 1) (hB' : B'.IsHermitian) (hB'2 : B' * B' = 1) :
    ((((oneSignStageProtocol A B hA hA2 hB hB2).withIdle (Fin 2) (Fin 2)).seq'
        (oneSignStageProtocol A' B' hA' hA'2 hB' hB'2)).reindex
      (Equiv.prodAssoc a (Fin 2) (Fin 2)).symm (Equiv.prodAssoc b (Fin 2) (Fin 2)).symm
      (Equiv.refl a) (Equiv.refl b)).realization.map =
      (stageInstrument A' B' hA' hA'2 hB' hB'2).total.map.comp
        (((oneSignStageProtocol A B hA hA2 hB hB2).withIdle (Fin 2) (Fin 2)).realization.map.comp
        (Channel.reindex (Equiv.prodCongr (Equiv.prodAssoc a (Fin 2) (Fin 2)).symm
          (Equiv.prodAssoc b (Fin 2) (Fin 2)).symm)).map) ∧
    ((((oneSignStageProtocol A B hA hA2 hB hB2).withIdle (Fin 2) (Fin 2)).seq'
        (oneSignStageProtocol A' B' hA' hA'2 hB' hB'2)).reindex
      (Equiv.prodAssoc a (Fin 2) (Fin 2)).symm (Equiv.prodAssoc b (Fin 2) (Fin 2)).symm
      (Equiv.refl a) (Equiv.refl b)).maxBellCost = 0 := by
  refine ⟨?_, ?_⟩
  · rw [MultiRoundLOCC.reindex_realization_map,
      show Equiv.prodCongr (Equiv.refl a) (Equiv.refl b) = Equiv.refl (a × b) from
        Equiv.ext fun _ => rfl,
      reindex_refl, Channel.idChannel_map_eq_linearMap_id, LinearMap.id_comp,
      MultiRoundLOCC.seq'_realization_map,
      oneSignStageProtocol_realization_map_eq_stageInstrument_total, LinearMap.comp_assoc]
  · refine le_antisymm ?_ (Nat.zero_le _)
    rw [MultiRoundLOCC.reindex_maxBellCost]
    exact le_trans (MultiRoundLOCC.seq'_maxBellCost_le _ _)
      (by rw [MultiRoundLOCC.withIdle_maxBellCost, oneSignStageProtocol_maxBellCost,
        oneSignStageProtocol_maxBellCost])

/-- The one-stage protocol with idle spectators: unchanged Bell cost, and the
realization is the conjugated double `MatrixMap.kron` with the stage channel. -/
private theorem reg_withIdle_oneSignStage {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (a₂ b₂ : Type) [Fintype a₂] [DecidableEq a₂]
    [Fintype b₂] [DecidableEq b₂]
    (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1)
    (X : CMatrix (((a × Fin 2) × a₂) × ((b × Fin 2) × b₂))) :
    ((oneSignStageProtocol A B hA hA2 hB hB2).withIdle a₂ b₂).realization.map X =
      (MatrixMap.kron (MatrixMap.kron (stageInstrument A B hA hA2 hB hB2).total.map
          (Channel.idChannel a₂).map) (Channel.idChannel b₂).map
        (X.submatrix (idleEquiv (a × Fin 2) (b × Fin 2) a₂ b₂).symm
          (idleEquiv (a × Fin 2) (b × Fin 2) a₂ b₂).symm)).submatrix
        (idleEquiv a b a₂ b₂) (idleEquiv a b a₂ b₂) ∧
    ((oneSignStageProtocol A B hA hA2 hB hB2).withIdle a₂ b₂).maxBellCost = 0 := by
  refine ⟨?_, ?_⟩
  · rw [MultiRoundLOCC.withIdle_realization_map,
      oneSignStageProtocol_realization_map_eq_stageInstrument_total]
  · rw [MultiRoundLOCC.withIdle_maxBellCost, oneSignStageProtocol_maxBellCost]

/-- `reindex` along the identity equivalences is the identity on the realization. -/
private theorem reg_reindex_refl {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (P : MultiRoundLOCC a b c d) :
    (P.reindex (Equiv.refl a) (Equiv.refl b) (Equiv.refl c) (Equiv.refl d)).realization.map =
      P.realization.map := by
  rw [MultiRoundLOCC.reindex_realization_map,
    show Equiv.prodCongr (Equiv.refl c) (Equiv.refl d) = Equiv.refl (c × d) from
      Equiv.ext fun _ => rfl,
    show Equiv.prodCongr (Equiv.refl a) (Equiv.refl b) = Equiv.refl (a × b) from
      Equiv.ext fun _ => rfl]
  simp only [reindex_refl, Channel.idChannel_map_eq_linearMap_id, LinearMap.id_comp,
    LinearMap.comp_id]

end

end Decoupling.LOCC
