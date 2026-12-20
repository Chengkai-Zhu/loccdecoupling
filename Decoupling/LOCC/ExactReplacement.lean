import Decoupling.LOCC.SchmidtNumber
import Decoupling.LOCC.Preparation
import Decoupling.LOCC.TeleportationPreparationProtocol

/-!
# Exact replacement on the support and the exact Bell budget

This file formalizes the exact-replacement part of Proposition `sm:prop:exact`
of the supplement.

* If an adaptive multi-round LOCC protocol with `b` supplied Bell pairs has zero
  worst-case extension error on a state `ρ`, then its effective channel replaces
  every operator `L` supported on the support of `ρ`:
  `(effectiveChannel b P).map L = L.trace • ρ.matrix`.
* From this replacement identity and LOCC monotonicity of the Schmidt number,
  any zero-error protocol with budget `b` on `ρ^⊗n` forces
  `SN(ρ^⊗n) ≤ 2^b` whenever the support of `ρ` contains a product vector.
-/

open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace

open QIT

namespace Decoupling.LOCC

noncomputable section

universe u v w x

section Support

variable {T : Type u} [Fintype T] [DecidableEq T]

/-- An operator is supported on the support of `ρ` when it vanishes on the
orthogonal complement of the support on both sides, equivalently when it is of
the form `√ρ · X · √ρ`. -/
def supportedOn (ρ : State T) (L : CMatrix T) : Prop :=
  ∃ X : CMatrix T, L = ρ.sqrtMatrix * X * ρ.sqrtMatrix

/-- The trace norm vanishes only on the zero matrix. -/
theorem traceNorm_eq_zero_iff (M : CMatrix T) :
    traceNorm M = 0 ↔ M = 0 := by
  constructor
  · intro h
    have hpos : (psdSqrt (Matrix.conjTranspose M * M)).PosSemidef := psdSqrt_pos _
    have hre : (psdSqrt (Matrix.conjTranspose M * M)).trace.re = 0 := h
    have htrace : (psdSqrt (Matrix.conjTranspose M * M)).trace = 0 := by
      apply Complex.ext
      · exact hre
      · exact (Matrix.PosSemidef.trace_nonneg hpos).2.symm
    have hsqrt0 : psdSqrt (Matrix.conjTranspose M * M) = 0 :=
      (Matrix.PosSemidef.trace_eq_zero_iff hpos).mp htrace
    have hsq := psdSqrt_mul_self_of_posSemidef
      (Matrix.posSemidef_conjTranspose_mul_self M)
    have hgram : Matrix.conjTranspose M * M = 0 := by
      rw [← hsq, hsqrt0, Matrix.zero_mul]
    exact Matrix.conjTranspose_mul_self_eq_zero.mp hgram
  · intro h
    rw [h]
    simp

private lemma sandwich_single_apply (S : CMatrix T) (i i' j j' : T) :
    (S * Matrix.single i i' (1 : ℂ) * S) j j' = S j i * S i' j' := by
  have hES : ∀ p : T, (Matrix.single i i' (1 : ℂ) * S) p j' =
      if p = i then S i' j' else 0 := by
    intro p
    rw [Matrix.mul_apply]
    by_cases hp : p = i
    · subst hp
      rw [ite_eq_left rfl, Finset.sum_eq_single i']
      · simp [Matrix.single]
      · intro q _ hq
        simp [Matrix.single, Ne.symm hq]
      · intro h; exact absurd (Finset.mem_univ i') h
    · rw [ite_eq_right hp]
      apply Finset.sum_eq_zero
      intro q _
      have hip : i ≠ p := fun h => hp h.symm
      simp [Matrix.single, hip]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [hES]
  rw [Finset.sum_eq_single i]
  · simp
  · intro p _ hp
    simp [hp]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma sandwich_eq_sum_single (S X : CMatrix T) :
    S * X * S = ∑ i : T, ∑ i' : T,
      X i i' • (S * Matrix.single i i' (1 : ℂ) * S) := by
  ext j j'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sandwich_single_apply]
  calc
    (S * X * S) j j' = ∑ p : T, (S * X) j p * S p j' := by
      rw [Matrix.mul_apply]
    _ = ∑ p : T, (∑ q : T, S j q * X q p) * S p j' := by
      simp [Matrix.mul_apply]
    _ = ∑ p : T, ∑ q : T, S j q * X q p * S p j' := by
      simp [Finset.sum_mul]
    _ = ∑ q : T, ∑ p : T, S j q * X q p * S p j' := Finset.sum_comm
    _ = ∑ q : T, ∑ p : T, X q p * (S j q * S p j') := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro p _
      ring

private lemma trace_sandwich_eq_sum (ρ : State T) (S X : CMatrix T)
    (hSsq : S * S = ρ.matrix) :
    (S * X * S).trace = ∑ i : T, ∑ i' : T, X i i' * ρ.matrix i' i := by
  rw [Matrix.trace_mul_cycle S X S, hSsq, Matrix.trace_mul_comm ρ.matrix X]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

private lemma canonicalPurification_marginalA_matrix_eq (ρ : State T) :
    ρ.canonicalPurification.state.marginalA.matrix = ρ.matrix.transpose := by
  ext i i'
  change (∑ j : T,
      rankOneMatrix (ρ.canonicalPurification.amp) (i, j) (i', j)) = ρ.matrix i' i
  rw [← ρ.sqrtMatrix_mul_self, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [rankOneMatrix_apply, State.canonicalPurification,
    State.canonicalPurificationAmp]
  rw [show star (ρ.sqrtMatrix j i') = ρ.sqrtMatrix i' j from
    (ρ.sqrtMatrix_isHermitian.apply i' j)]
  ring

private lemma canonicalPurification_state_entry (ρ : State T)
    (i j i' j' : T) :
    ρ.canonicalPurification.state.matrix (i, j) (i', j') =
      ρ.sqrtMatrix j i * ρ.sqrtMatrix i' j' := by
  simp only [PureVector.state_matrix_apply, State.canonicalPurification,
    State.canonicalPurificationAmp]
  rw [show star (ρ.sqrtMatrix j' i') = ρ.sqrtMatrix i' j' from
    ρ.sqrtMatrix_isHermitian.apply i' j']

end Support

section Replacement

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Exact replacement on the support** (Proposition `sm:prop:exact`, first
part).  A zero-error adaptive LOCC protocol with budget `b` necessarily replaces
every operator supported on the support of `ρ` by its trace times `ρ`. -/
theorem effectiveChannel_map_eq_trace_smul_of_protocolError_eq_zero
    (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b))
    (hzero : protocolError budget P ρ = 0)
    {L : CMatrix (Prod a b)} (hL : supportedOn ρ L) :
    (effectiveChannel budget P).map L = L.trace • ρ.matrix := by
  classical
  let T := Prod a b
  let R := effectiveChannel budget P
  let S := ρ.sqrtMatrix
  let τ := ρ.canonicalPurification.state
  have hSsq : S * S = ρ.matrix := ρ.sqrtMatrix_mul_self
  have hmarg : τ.marginalA.matrix = ρ.matrix.transpose :=
    canonicalPurification_marginalA_matrix_eq ρ
  have hDelta : (((Channel.idChannel T).prod R).applyState τ).matrix =
      (τ.marginalA.prod ρ).matrix := by
    have h0 : traceNorm ((((Channel.idChannel T).prod R).applyState τ).matrix -
        (τ.marginalA.prod ρ).matrix) = 0 := by
      simpa [protocolError, canonicalPurificationError, extensionError, R, τ, T]
        using hzero
    exact sub_eq_zero.mp ((traceNorm_eq_zero_iff _).mp h0)
  have hsingle : ∀ i i' : T,
      R.map (S * Matrix.single i i' (1 : ℂ) * S) =
        ρ.matrix i' i • ρ.matrix := by
    intro i i'
    ext j j'
    have h := congrFun (congrFun hDelta (i, j)) (i', j')
    have hLHS : (((Channel.idChannel T).prod R).applyState τ).matrix (i, j) (i', j') =
        R.map (fun j j' : T => S j i * S i' j') j j' := by
      change MatrixMap.kron (Channel.idChannel T).map R.map τ.matrix (i, j) (i', j') = _
      rw [MatrixMap.kron_idChannel_left_apply_slice R.map τ.matrix (i, j) (i', j')]
      have hfunτ : (fun jj jj' : T => τ.matrix (i, jj) (i', jj')) =
          (fun jj jj' : T => S jj i * S i' jj') := by
        funext jj jj'
        exact canonicalPurification_state_entry ρ i jj i' jj'
      rw [hfunτ]
    rw [hLHS] at h
    have hRHS : (τ.marginalA.prod ρ).matrix (i, j) (i', j') =
        ρ.matrix i' i * ρ.matrix j j' := by
      have hkr : (τ.marginalA.prod ρ).matrix (i, j) (i', j') =
          τ.marginalA.matrix i i' * ρ.matrix j j' := by
        change Matrix.kronecker τ.marginalA.matrix ρ.matrix (i, j) (i', j') = _
        simp only [Matrix.kronecker, Matrix.kroneckerMap_apply]
      rw [hkr, hmarg]
      rfl
    rw [hRHS] at h
    have hfun : (fun j j' : T => S j i * S i' j') =
        (S * Matrix.single i i' (1 : ℂ) * S) := by
      funext jj jj'
      exact (sandwich_single_apply S i i' jj jj').symm
    rw [hfun] at h
    rw [h]
    simp [Matrix.smul_apply]
  obtain ⟨X, rfl⟩ := hL
  change R.map (S * X * S) = (S * X * S).trace • ρ.matrix
  have htrace := trace_sandwich_eq_sum ρ S X hSsq
  rw [htrace, sandwich_eq_sum_single S X, map_sum]
  simp_rw [map_sum, map_smul]
  have h1 : ∀ i : T, ∀ i' : T,
      X i i' • R.map (S * Matrix.single i i' (1 : ℂ) * S) =
        (X i i' * ρ.matrix i' i) • ρ.matrix := by
    intro i i'
    rw [hsingle i i', smul_smul]
  have hLHS : (∑ i : T, ∑ i' : T,
        X i i' • R.map (S * Matrix.single i i' (1 : ℂ) * S)) =
      ∑ i : T, ∑ i' : T, (X i i' * ρ.matrix i' i) • ρ.matrix := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro i' _
    exact h1 i i'
  rw [hLHS, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_smul]

/-- Tensor-power form of the replacement theorem, in the exact notation of the
paper: a zero-error protocol on `ρ^⊗n` with budget `b` acts as
`L ↦ tr(L) ρ^⊗n` on every operator supported on the support of `ρ^⊗n`. -/
theorem iid_effectiveChannel_map_eq_trace_smul_of_protocolError_eq_zero
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n budget : ℕ)
    (P : MultiRoundLOCC
      (Prod (TensorPower a n) (BellHalf budget))
      (Prod (TensorPower b n) (BellHalf budget))
      (TensorPower a n) (TensorPower b n))
    (ρ : State (Prod a b))
    (hzero : protocolError budget P (ρ.tensorPowerBipartite n) = 0)
    {L : CMatrix (Prod (TensorPower a n) (TensorPower b n))}
    (hL : supportedOn (ρ.tensorPowerBipartite n) L) :
    (effectiveChannel budget P).map L =
      L.trace • (ρ.tensorPowerBipartite n).matrix :=
  effectiveChannel_map_eq_trace_smul_of_protocolError_eq_zero
    budget P (ρ.tensorPowerBipartite n) hzero hL


section ProductVector

/-- The support of `ρ` contains a nonzero product vector. -/
def HasProductVectorInSupport {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) : Prop :=
  ∃ (u : a → ℂ) (w : b → ℂ) (v : Prod a b → ℂ),
    u ≠ 0 ∧ w ≠ 0 ∧ ρ.matrix.mulVec v = fun x => u x.1 * w x.2

/-- Tensor power of an amplitude on a recursive tensor-power label type. -/
def vectorTensorPower {a : Type} [Fintype a] [DecidableEq a] (u : a → ℂ) :
    (n : ℕ) → TensorPower a n → ℂ
  | 0 => fun _ => 1
  | n + 1 => fun x => u x.1 * vectorTensorPower u n x.2

private def constTensorPower {a : Type} [Fintype a] [DecidableEq a] (a₀ : a) :
    (n : ℕ) → TensorPower a n
  | 0 => PUnit.unit
  | n + 1 => (a₀, constTensorPower a₀ n)

private lemma vectorTensorPower_const {a : Type} [Fintype a] [DecidableEq a]
    (u : a → ℂ) (a₀ : a) :
    ∀ n : ℕ, vectorTensorPower u n (constTensorPower a₀ n) = (u a₀) ^ n
  | 0 => by simp [vectorTensorPower]
  | n + 1 => by
      change u a₀ * vectorTensorPower u n (constTensorPower a₀ n) = u a₀ ^ (n + 1)
      rw [vectorTensorPower_const u a₀ n, pow_succ]
      ring

private lemma vectorTensorPower_ne_zero {a : Type} [Fintype a] [DecidableEq a]
    {u : a → ℂ} (hu : u ≠ 0) (n : ℕ) : vectorTensorPower u n ≠ 0 := by
  classical
  have hex : ∃ a₀ : a, u a₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨a₀, ha₀⟩ := hex
  intro hzero
  have hval := congrFun hzero (constTensorPower a₀ n)
  rw [vectorTensorPower_const u a₀ n] at hval
  exact pow_ne_zero n ha₀ hval

private lemma kronecker_mulVec_prodVec {m n p q : Type}
    [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) (v : n → ℂ) (w : q → ℂ) :
    (Matrix.kronecker A B).mulVec (fun x : Prod n q => v x.1 * w x.2) =
      fun y : Prod m p => (A.mulVec v) y.1 * (B.mulVec w) y.2 := by
  ext y
  rcases y with ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro z _
  ring

private lemma tensorPower_mulVec_product {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (Prod a b)) (n : ℕ)
    (u : a → ℂ) (w : b → ℂ) (v : Prod a b → ℂ)
    (hv : ρ.matrix.mulVec v = fun x => u x.1 * w x.2) :
    (ρ.tensorPower n).matrix.mulVec (vectorTensorPower v n) =
      vectorTensorPower (fun x : Prod a b => u x.1 * w x.2) n := by
  induction n with
  | zero =>
      funext x
      cases x
      change Matrix.mulVec (1 : CMatrix PUnit) (fun _ => (1 : ℂ)) PUnit.unit = 1
      rw [Matrix.one_mulVec]
  | succ n ih =>
      rw [State.tensorPower_succ]
      change (Matrix.kronecker ρ.matrix (ρ.tensorPower n).matrix).mulVec
        (fun x : Prod (Prod a b) (TensorPower (Prod a b) n) =>
          v x.1 * vectorTensorPower v n x.2) =
        vectorTensorPower (fun x : Prod a b => u x.1 * w x.2) (n + 1)
      rw [kronecker_mulVec_prodVec ρ.matrix (ρ.tensorPower n).matrix
        v (vectorTensorPower v n), hv, ih]
      rfl

private lemma submatrix_mulVec_reindex {U V : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (M : CMatrix U) (e : U ≃ V) (v : U → ℂ) :
    (M.submatrix e.symm e.symm).mulVec (fun x : V => v (e.symm x)) =
      fun y : V => (M.mulVec v) (e.symm y) := by
  funext y
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm
    (fun z : V => M (e.symm y) (e.symm z) * v (e.symm z))
    (fun u : U => M (e.symm y) u * v u)
    (fun _ => rfl)

private lemma vectorTensorPower_prod_comp {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (u : a → ℂ) (w : b → ℂ) :
    ∀ (n : ℕ) (x : Prod (TensorPower a n) (TensorPower b n)),
      vectorTensorPower (fun z : Prod a b => u z.1 * w z.2) n
          ((tensorPowerProdEquiv a b n).symm x) =
        vectorTensorPower u n x.1 * vectorTensorPower w n x.2
  | 0, x => by
      rcases x with ⟨⟨⟩, ⟨⟩⟩
      simp [vectorTensorPower]
  | n + 1, x => by
      rcases x with ⟨⟨xa0, xas⟩, ⟨xb0, xbs⟩⟩
      have hsymm : (tensorPowerProdEquiv a b (n + 1)).symm ((xa0, xas), (xb0, xbs)) =
          ((xa0, xb0), (tensorPowerProdEquiv a b n).symm (xas, xbs)) := rfl
      rw [hsymm]
      simp only [vectorTensorPower]
      rw [vectorTensorPower_prod_comp u w n (xas, xbs)]
      ring

/-- **Schmidt-number lower bound.**  If the support of `ρ` contains a product
vector, then any zero-error adaptive LOCC protocol on `ρ^⊗n` with budget `b`
forces `SN(ρ^⊗n) ≤ 2 ^ b`. -/
theorem schmidtNumber_tensorPowerBipartite_le_two_pow_of_protocolError_eq_zero
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n budget : ℕ)
    (P : MultiRoundLOCC
      (Prod (TensorPower a n) (BellHalf budget))
      (Prod (TensorPower b n) (BellHalf budget))
      (TensorPower a n) (TensorPower b n))
    (ρ : State (Prod a b))
    (hprod : HasProductVectorInSupport ρ)
    (hzero : protocolError budget P (ρ.tensorPowerBipartite n) = 0) :
    schmidtNumber (ρ.tensorPowerBipartite n) ≤ 2 ^ budget := by
  classical
  obtain ⟨u, w, v, hu, hw, hv⟩ := hprod
  let e := tensorPowerProdEquiv a b n
  let ρn := ρ.tensorPowerBipartite n
  let ψ : Prod (TensorPower a n) (TensorPower b n) → ℂ := fun x =>
    vectorTensorPower u n x.1 * vectorTensorPower w n x.2
  have hψrange : ρn.matrix.mulVec (fun x => vectorTensorPower v n (e.symm x)) = ψ := by
    change ((ρ.tensorPower n).matrix.submatrix e.symm e.symm).mulVec
      (fun x => vectorTensorPower v n (e.symm x)) = ψ
    rw [submatrix_mulVec_reindex (ρ.tensorPower n).matrix e (vectorTensorPower v n)]
    funext x
    have h1 := congrFun (tensorPower_mulVec_product ρ n u w v hv) (e.symm x)
    have h2 := vectorTensorPower_prod_comp u w n x
    simpa [ψ, e] using h1.trans h2
  have hex_u : ∃ a₀ : a, u a₀ ≠ 0 := by
    by_contra h
    apply hu
    funext x
    by_contra hx
    exact h ⟨x, hx⟩
  have hex_w : ∃ b₀ : b, w b₀ ≠ 0 := by
    by_contra h
    apply hw
    funext x
    by_contra hx
    exact h ⟨x, hx⟩
  obtain ⟨a₀, ha₀⟩ := hex_u
  obtain ⟨b₀, hb₀⟩ := hex_w
  have hψne : ψ ≠ 0 := by
    intro hzero'
    have hval := congrFun hzero' (constTensorPower a₀ n, constTensorPower b₀ n)
    simp only [ψ, vectorTensorPower_const] at hval
    exact mul_ne_zero (pow_ne_zero n ha₀) (pow_ne_zero n hb₀) hval
  have hψrank : schmidtRank ψ ≤ 1 := schmidtRank_product_le_one _ _
  have hpos : 0 < (rankOneMatrix ψ).trace.re :=
    rankOneMatrix_trace_re_pos_of_ne_zero hψne
  let ψnorm : PureVector (Prod (TensorPower a n) (TensorPower b n)) :=
    PureVector.normalize ψ hpos
  have hnorm_rank : schmidtRank ψnorm.amp ≤ 1 := by
    have hc : (((Real.sqrt (rankOneMatrix ψ).trace.re)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      have hsqrt : Real.sqrt (rankOneMatrix ψ).trace.re ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hpos)
      have hinv : (Real.sqrt (rankOneMatrix ψ).trace.re)⁻¹ ≠ 0 := inv_ne_zero hsqrt
      exact_mod_cast hinv
    change schmidtRank (fun x => (((Real.sqrt (rankOneMatrix ψ).trace.re)⁻¹ : ℝ) : ℂ) * ψ x) ≤ 1
    rw [schmidtRank_cmul_ne_zero hc]
    exact hψrank
  have hnorm_class : SchmidtClass 1 ψnorm.state.matrix := by
    have h := SchmidtClass.smul_rankOne 1 (1 : ℝ) ψnorm.amp (by norm_num) hnorm_rank
    simpa using h
  have hnorm_SN : schmidtNumber ψnorm.state ≤ 1 :=
    schmidtNumber_le_of_schmidtClass hnorm_class
  let S := ρn.sqrtMatrix
  have hsupport : supportedOn ρn (rankOneMatrix ψ) := by
    refine ⟨rankOneMatrix (S.mulVec (fun x => vectorTensorPower v n (e.symm x))), ?_⟩
    have hψS : ψ = S.mulVec (S.mulVec (fun x => vectorTensorPower v n (e.symm x))) := by
      rw [← hψrange, ← ρn.sqrtMatrix_mul_self, Matrix.mulVec_mulVec]
    rw [hψS, rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose]
    rw [ρn.sqrtMatrix_isHermitian.eq]
  have hrep := effectiveChannel_map_eq_trace_smul_of_protocolError_eq_zero
    budget P ρn hzero hsupport
  have htrace_real : (rankOneMatrix ψ).trace = (((rankOneMatrix ψ).trace.re : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Matrix.PosSemidef.trace_nonneg (rankOneMatrix_pos ψ)).2.symm
  have hscalar : ((((rankOneMatrix ψ).trace.re)⁻¹ : ℝ) : ℂ) *
      (rankOneMatrix ψ).trace = 1 := by
    have h1 : ((((rankOneMatrix ψ).trace.re)⁻¹ : ℝ) : ℂ) * (rankOneMatrix ψ).trace =
        ((((rankOneMatrix ψ).trace.re)⁻¹ : ℝ) : ℂ) *
          (((rankOneMatrix ψ).trace.re : ℝ) : ℂ) :=
      congrArg (fun z => ((((rankOneMatrix ψ).trace.re)⁻¹ : ℝ) : ℂ) * z) htrace_real
    rw [h1, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  have hmap_norm : (effectiveChannel budget P).map ψnorm.state.matrix = ρn.matrix := by
    have hlin : (effectiveChannel budget P).map ψnorm.state.matrix =
        ((((rankOneMatrix ψ).trace.re)⁻¹ : ℝ) : ℂ) •
          (effectiveChannel budget P).map (rankOneMatrix ψ) := by
      rw [show ψnorm.state.matrix = ((((rankOneMatrix ψ).trace.re)⁻¹ : ℝ) : ℂ) •
          rankOneMatrix ψ from PureVector.normalize_state_matrix ψ hpos]
      exact map_smul (effectiveChannel budget P).map _ _
    rw [hlin, hrep, smul_smul, hscalar, one_smul]
  have hstate_eq : ρn = (effectiveChannel budget P).applyState ψnorm.state := by
    apply State.ext
    exact hmap_norm.symm
  change schmidtNumber ρn ≤ 2 ^ budget
  rw [hstate_eq]
  calc
    schmidtNumber ((effectiveChannel budget P).applyState ψnorm.state)
        ≤ 2 ^ budget * schmidtNumber ψnorm.state :=
          schmidtNumber_effectiveChannel_applyState_le budget P ψnorm.state
    _ ≤ 2 ^ budget * 1 := Nat.mul_le_mul_left _ hnorm_SN
    _ = 2 ^ budget := mul_one _

end ProductVector

section Compression

universe uα uβ uq

variable {α : Type uα} {β : Type uβ} {q : Type uq}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype q] [DecidableEq q]

/-- The compression matrix: the `k`-th column is the standard basis vector at
`emb k`. -/
def embedMatrix {r : ℕ} (emb : Fin r → q) : Matrix (Fin r) q ℂ :=
  fun k z => if z = emb k then (1 : ℂ) else 0

/-- A compressed preparation amplitude on `α × q`, supported on the image of
the embedding `emb`. -/
def preparedAmplitude {r : ℕ} (A : α → Fin r → ℂ) (emb : Fin r → q) :
    Prod α q → ℂ :=
  fun x => ∑ k : Fin r, A x.1 k * (if x.2 = emb k then (1 : ℂ) else 0)

/-- The decoding matrix `β × q` carrying the `k`-th orthonormal right Schmidt
vector on the embedded basis vector. -/
def decodeMatrix {r : ℕ} (B : β → Fin r → ℂ) (emb : Fin r → q) : Matrix β q ℂ :=
  fun y z => ∑ k : Fin r, B y k * (if z = emb k then (1 : ℂ) else 0)

private lemma embedMatrix_mul_transpose {r : ℕ} {emb : Fin r → q}
    (hemb : Function.Injective emb) :
    embedMatrix emb * Matrix.transpose (embedMatrix emb) = 1 := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, embedMatrix, Matrix.one_apply]
  rw [Finset.sum_eq_single (emb k)]
  · by_cases hkl : k = l
    · subst hkl; simp
    · have hne : emb k ≠ emb l := fun h => hkl (hemb h)
      simp [hkl, hne]
  · intro z _ hz
    have hzk : z ≠ emb k := hz
    simp [hzk]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype β] [DecidableEq β] [Fintype q] in
private lemma decodeMatrix_eq_mul_embed {r : ℕ} (B : β → Fin r → ℂ) (emb : Fin r → q) :
    decodeMatrix B emb = Matrix.of B * embedMatrix emb := by
  ext y z
  simp [decodeMatrix, embedMatrix, Matrix.mul_apply]

omit [Fintype α] [DecidableEq α] [Fintype q] in
private lemma preparedAmplitude_eq_mulVec {r : ℕ} (A : α → Fin r → ℂ) (emb : Fin r → q) (x : α) :
    (fun z : q => preparedAmplitude A emb (x, z)) =
      (Matrix.transpose (embedMatrix emb)).mulVec (fun k : Fin r => A x k) := by
  funext z
  simp [preparedAmplitude, embedMatrix, Matrix.mulVec, dotProduct, mul_comm]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma decodeMatrix_mulVec_prepared {r : ℕ} (A : α → Fin r → ℂ)
    (B : β → Fin r → ℂ) (emb : Fin r → q) (hemb : Function.Injective emb) (x : α) :
    (decodeMatrix B emb).mulVec (fun z : q => preparedAmplitude A emb (x, z)) =
      fun y : β => ∑ k : Fin r, B y k * A x k := by
  rw [decodeMatrix_eq_mul_embed, preparedAmplitude_eq_mulVec]
  have h1 : (Matrix.of B * embedMatrix emb).mulVec
      ((Matrix.transpose (embedMatrix emb)).mulVec (fun k : Fin r => A x k)) =
      (Matrix.of B).mulVec ((embedMatrix emb).mulVec
        ((Matrix.transpose (embedMatrix emb)).mulVec (fun k : Fin r => A x k))) :=
    (Matrix.mulVec_mulVec (M := Matrix.of B) (N := embedMatrix emb)
      (v := (Matrix.transpose (embedMatrix emb)).mulVec (fun k : Fin r => A x k))).symm
  rw [h1]
  have h2 : (embedMatrix emb).mulVec
      ((Matrix.transpose (embedMatrix emb)).mulVec (fun k : Fin r => A x k)) =
      (embedMatrix emb * Matrix.transpose (embedMatrix emb)).mulVec
        (fun k : Fin r => A x k) :=
    Matrix.mulVec_mulVec (M := embedMatrix emb)
      (N := Matrix.transpose (embedMatrix emb)) (v := fun k : Fin r => A x k)
  rw [h2, embedMatrix_mul_transpose hemb, Matrix.one_mulVec]
  funext y
  simp [Matrix.mulVec, dotProduct, Matrix.of_apply]

omit [Fintype q] in
private lemma embedMatrix_conjTranspose {r : ℕ} (emb : Fin r → q) :
    Matrix.conjTranspose (embedMatrix emb) = Matrix.transpose (embedMatrix emb) := by
  ext z k
  simp [embedMatrix, Matrix.conjTranspose_apply, Matrix.transpose_apply]

omit [DecidableEq β] [Fintype q] in
private lemma decodeMatrix_conjTranspose_mul {r : ℕ} (B : β → Fin r → ℂ) (emb : Fin r → q)
    (horth : ∀ k l, ∑ y : β, B y k * star (B y l) = if k = l then (1 : ℂ) else 0) :
    Matrix.conjTranspose (decodeMatrix B emb) * decodeMatrix B emb =
      Matrix.transpose (embedMatrix emb) * embedMatrix emb := by
  have hB : Matrix.conjTranspose (Matrix.of B) * Matrix.of B = 1 := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    have h := congrArg star (horth k l)
    simpa [star_sum, star_mul, star_star, mul_comm] using h
  rw [decodeMatrix_eq_mul_embed, Matrix.conjTranspose_mul, embedMatrix_conjTranspose]
  rw [Matrix.mul_assoc (Matrix.transpose (embedMatrix emb)) (Matrix.conjTranspose (Matrix.of B))
    (Matrix.of B * embedMatrix emb)]
  rw [← Matrix.mul_assoc (Matrix.conjTranspose (Matrix.of B)) (Matrix.of B)
    (embedMatrix emb), hB, Matrix.one_mul]

omit [Fintype q] in
private lemma embedMatrix_adjoint_mul_self_apply {r : ℕ} {emb : Fin r → q}
    (hemb : Function.Injective emb) (z z' : q) :
    (Matrix.transpose (embedMatrix emb) * embedMatrix emb) z z' =
      if z = z' ∧ ∃ k : Fin r, emb k = z then (1 : ℂ) else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, embedMatrix]
  by_cases h : ∃ k : Fin r, emb k = z
  · obtain ⟨k, rfl⟩ := h
    rw [Finset.sum_eq_single k]
    · by_cases hzz : emb k = z'
      · subst hzz; simp
      · have hne : z' ≠ emb k := Ne.symm hzz
        simp [hzz, hne, hemb.eq_iff]
    · intro l _ hl
      have hne : emb k ≠ emb l := fun he => hl (hemb he).symm
      simp [hne]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · have hno : ∀ k : Fin r, emb k ≠ z := fun k hk => h ⟨k, hk⟩
    have hzneq : ∀ k : Fin r, z ≠ emb k := fun k => Ne.symm (hno k)
    simp [hzneq, h]

/-- The Kraus family of the decoding channel: the partial isometry plus
orthogonal-complement projections onto a fixed unit vector. -/
def decodeKraus {r : ℕ} (B : β → Fin r → ℂ) (emb : Fin r → q)
    (b₀ : β) : Option q → Matrix β q ℂ
  | none => decodeMatrix B emb
  | some z => if ∃ k : Fin r, emb k = z then 0 else Matrix.single b₀ z (1 : ℂ)

omit [Fintype q] in
private lemma single_conjTranspose_mul_self (b₀ : β) (z : q) :
    Matrix.conjTranspose (Matrix.single b₀ z (1 : ℂ)) * Matrix.single b₀ z (1 : ℂ) =
      Matrix.single z z (1 : ℂ) := by
  rw [Matrix.conjTranspose_single, Matrix.single_mul_single_same]
  simp

private lemma decodeKraus_krausAdjoint_one {r : ℕ} (B : β → Fin r → ℂ) (emb : Fin r → q)
    (b₀ : β) (hemb : Function.Injective emb)
    (horth : ∀ k l, ∑ y : β, B y k * star (B y l) = if k = l then (1 : ℂ) else 0) :
    MatrixMap.krausAdjoint (decodeKraus B emb (q := q) b₀) (1 : CMatrix β) = 1 := by
  classical
  ext z z'
  rw [MatrixMap.krausAdjoint]
  simp only [Matrix.mul_one, Fintype.sum_option, decodeKraus]
  rw [Matrix.add_apply, Matrix.sum_apply,
    decodeMatrix_conjTranspose_mul B emb horth, embedMatrix_adjoint_mul_self_apply hemb z z']
  have hterm : ∀ x : q,
      (Matrix.conjTranspose
          (if ∃ k : Fin r, emb k = x then (0 : Matrix β q ℂ) else Matrix.single b₀ x (1 : ℂ)) *
        (if ∃ k : Fin r, emb k = x then (0 : Matrix β q ℂ) else Matrix.single b₀ x (1 : ℂ)))
          z z' =
        if x = z then
          (if ∃ k : Fin r, emb k = x then (0 : ℂ) else if z = z' then (1 : ℂ) else 0)
        else 0 := by
    intro x
    by_cases hmem : ∃ k : Fin r, emb k = x
    · simp [hmem]
    · have h0 : (if ∃ k : Fin r, emb k = x then (0 : Matrix β q ℂ) else
          Matrix.single b₀ x (1 : ℂ)) = Matrix.single b₀ x (1 : ℂ) := ite_eq_right hmem
      rw [h0, single_conjTranspose_mul_self]
      by_cases hxz : x = z
      · rw [hxz]
        simp only [Matrix.single, Matrix.of_apply]
        by_cases hzz' : z = z'
        · rw [hzz']
          have hmem' : ¬ ∃ k : Fin r, emb k = z' := by
            rintro ⟨k, hk⟩
            exact hmem ⟨k, by rw [hxz, hzz']; exact hk⟩
          simp [hmem']
        · simp [hzz']
      · simp only [Matrix.single, Matrix.of_apply]
        simp [hxz]
  simp_rw [hterm]
  rw [Finset.sum_eq_single z]
  · rw [Matrix.one_apply]
    by_cases hhh : z = z'
    · have hmem_iff : (∃ k : Fin r, emb k = z) ↔ (∃ k : Fin r, emb k = z') := by
        constructor <;> rintro ⟨k, hk⟩
        · exact ⟨k, by rw [← hhh]; exact hk⟩
        · exact ⟨k, by rw [hhh]; exact hk⟩
      by_cases hmem : ∃ k : Fin r, emb k = z
      · have hmem' := hmem_iff.mp hmem
        simp [hhh, hmem']
      · have hmem' : ¬ ∃ k : Fin r, emb k = z' := fun h => hmem (hmem_iff.mpr h)
        simp [hhh, hmem']
    · simp [hhh]
  · intro x _ hxz
    simp [hxz]
  · intro h; exact absurd (Finset.mem_univ z) h

/-- Tensorization of the identity channel on `α` with a Kraus map acts on a
rank-one matrix as a sum of rank-one matrices of the Kraus-transformed
amplitudes. -/
private lemma kron_id_ofKraus_rankOne {κ : Type*} [Fintype κ]
    (K : κ → Matrix β q ℂ) (φ : Prod α q → ℂ) :
    MatrixMap.kron (Channel.idChannel α).map (MatrixMap.ofKraus K) (rankOneMatrix φ) =
      ∑ o : κ, rankOneMatrix (fun x : Prod α β =>
        ∑ z : q, K o x.2 z * φ (x.1, z)) := by
  ext out out'
  rcases out with ⟨a1, b1⟩
  rcases out' with ⟨a2, b2⟩
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  simp only [rankOneMatrix_apply]
  change (∑ o : κ, K o *
      Matrix.of (fun j j' : q => φ (a1, j) * star (φ (a2, j'))) *
        Matrix.conjTranspose (K o)) b1 b2 = _
  rw [Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    rankOneMatrix_apply, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro o _
  calc
    (∑ x : q, (∑ y : q, K o b1 y * (φ (a1, y) * star (φ (a2, x)))) * star (K o b2 x))
        = ∑ x : q, ∑ y : q,
            (K o b1 y * φ (a1, y)) * (star (K o b2 x) * star (φ (a2, x))) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro y _
          ring
    _ = (∑ y : q, K o b1 y * φ (a1, y)) *
          (∑ x : q, star (K o b2 x) * star (φ (a2, x))) := by
          rw [Finset.sum_mul_sum, Finset.sum_comm]
    _ = (∑ y : q, K o b1 y * φ (a1, y)) *
          star (∑ z : q, K o b2 z * φ (a2, z)) := by
          rw [star_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro z _
          rw [star_mul, mul_comm]

/-- The decoding channel from the compressed register `q` to the output `β`. -/
def decodeChannel {r : ℕ} (B : β → Fin r → ℂ) (emb : Fin r → q) (b₀ : β)
    (hemb : Function.Injective emb)
    (horth : ∀ k l, ∑ y : β, B y k * star (B y l) = if k = l then (1 : ℂ) else 0) :
    Channel q β where
  map := MatrixMap.ofKraus (decodeKraus B emb b₀)
  completelyPositive := MatrixMap.ofKraus_isCompletelyPositive _
  tracePreserving := MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one _
    (decodeKraus_krausAdjoint_one B emb b₀ hemb horth)
  mapsPositive := MatrixMap.ofKraus_mapsPositive _

/-- The amplitude obtained by combining a compressed left factor with the
orthonormal right Schmidt vectors. -/
def targetAmplitude {r : ℕ} (A : α → Fin r → ℂ) (B : β → Fin r → ℂ) :
    Prod α β → ℂ :=
  fun x => ∑ k : Fin r, A x.1 k * B x.2 k

private lemma prod_decodeChannel_map_rankOne {r : ℕ} (A : α → Fin r → ℂ)
    (B : β → Fin r → ℂ) (emb : Fin r → q) (b₀ : β)
    (hemb : Function.Injective emb)
    (horth : ∀ k l, ∑ y : β, B y k * star (B y l) = if k = l then (1 : ℂ) else 0) :
    ((Channel.idChannel α).prod (decodeChannel B emb b₀ hemb horth)).map
        (rankOneMatrix (preparedAmplitude A emb)) =
      rankOneMatrix (targetAmplitude A B) := by
  classical
  change MatrixMap.kron (Channel.idChannel α).map
    (MatrixMap.ofKraus (decodeKraus B emb b₀)) (rankOneMatrix (preparedAmplitude A emb)) = _
  rw [kron_id_ofKraus_rankOne]
  rw [Fintype.sum_option]
  have hnone : (rankOneMatrix (fun x : Prod α β =>
      ∑ z : q, decodeKraus B emb b₀ none x.2 z * preparedAmplitude A emb (x.1, z))) =
      rankOneMatrix (targetAmplitude A B) := by
    congr 1
    funext x
    have hx := congrFun (decodeMatrix_mulVec_prepared A B emb hemb x.1) x.2
    simpa [decodeKraus, targetAmplitude, Matrix.mulVec, dotProduct, mul_comm] using hx
  have hsome : ∀ z₀ : q,
      rankOneMatrix (fun x : Prod α β =>
        ∑ z : q, decodeKraus B emb b₀ (some z₀) x.2 z * preparedAmplitude A emb (x.1, z)) = 0 := by
    intro z₀
    by_cases hmem : ∃ k : Fin r, emb k = z₀
    · have hK : decodeKraus B emb b₀ (some z₀) = 0 := ite_eq_left hmem
      rw [hK]
      ext i j
      simp [rankOneMatrix, Matrix.vecMulVec_apply]
    · have hK : decodeKraus B emb b₀ (some z₀) = Matrix.single b₀ z₀ (1 : ℂ) := ite_eq_right hmem
      have hzero : (fun x : Prod α β =>
          ∑ z : q, decodeKraus B emb b₀ (some z₀) x.2 z * preparedAmplitude A emb (x.1, z)) = 0 := by
        funext x
        rw [hK]
        simp only [Matrix.single, Matrix.of_apply]
        have hphi : preparedAmplitude A emb (x.1, z₀) = 0 := by
          simp only [preparedAmplitude]
          apply Finset.sum_eq_zero
          intro k _
          have hk : z₀ ≠ emb k := fun h => hmem ⟨k, h.symm⟩
          simp [hk]
        by_cases hb : b₀ = x.2
        · rw [Finset.sum_eq_single z₀]
          · simp [hb, hphi]
          · intro z _ hz
            have hzneq : z₀ ≠ z := Ne.symm hz
            simp [hb, hzneq]
          · intro h; exact absurd (Finset.mem_univ z₀) h
        · simp [hb]
      rw [hzero]
      ext i j
      simp [rankOneMatrix, Matrix.vecMulVec_apply]
  rw [hnone]
  simp_rw [hsome]
  simp

private lemma trace_rankOne_preparedAmplitude_eq_one {r : ℕ} (A : α → Fin r → ℂ)
    (B : β → Fin r → ℂ) (emb : Fin r → q) (b₀ : β)
    (hemb : Function.Injective emb)
    (horth : ∀ k l, ∑ y : β, B y k * star (B y l) = if k = l then (1 : ℂ) else 0)
    (htrace : (rankOneMatrix (targetAmplitude A B)).trace = 1) :
    (rankOneMatrix (preparedAmplitude A emb)).trace = 1 := by
  have hmap := prod_decodeChannel_map_rankOne A B emb b₀ hemb horth
  have htr := congrArg Matrix.trace hmap
  have hTP := ((Channel.idChannel α).prod (decodeChannel B emb b₀ hemb horth)).tracePreserving
    (rankOneMatrix (preparedAmplitude A emb))
  rw [hTP] at htr
  exact htr.trans htrace

/-- The pure prepared state on `α × q` obtained by compressing a Schmidt
decomposition through the embedding `emb`. -/
def preparedState {r : ℕ} (A : α → Fin r → ℂ) (B : β → Fin r → ℂ)
    (emb : Fin r → q) (b₀ : β) (hemb : Function.Injective emb)
    (horth : ∀ k l, ∑ y : β, B y k * star (B y l) = if k = l then (1 : ℂ) else 0)
    (htrace : (rankOneMatrix (targetAmplitude A B)).trace = 1) :
    State (Prod α q) where
  matrix := rankOneMatrix (preparedAmplitude A emb)
  pos := rankOneMatrix_pos _
  trace_eq_one := trace_rankOne_preparedAmplitude_eq_one A B emb b₀ hemb horth htrace

private lemma prod_decodeChannel_preparedState {r : ℕ} (A : α → Fin r → ℂ)
    (B : β → Fin r → ℂ) (emb : Fin r → q) (b₀ : β)
    (hemb : Function.Injective emb)
    (horth : ∀ k l, ∑ y : β, B y k * star (B y l) = if k = l then (1 : ℂ) else 0)
    (htrace : (rankOneMatrix (targetAmplitude A B)).trace = 1) :
    ((Channel.idChannel α).prod (decodeChannel B emb b₀ hemb horth)).map
        (preparedState A B emb b₀ hemb horth htrace).matrix =
      rankOneMatrix (targetAmplitude A B) :=
  prod_decodeChannel_map_rankOne A B emb b₀ hemb horth

end Compression

section Transport

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private lemma card_bellHalf (budget : ℕ) :
    Fintype.card (BellHalf budget) = 2 ^ budget := by
  unfold BellHalf
  rw [tensorPower_card]
  simp

private noncomputable def embedFin (budget : ℕ) {r : ℕ} (hr : r ≤ 2 ^ budget) :
    Fin r → BellHalf budget :=
  fun k => (Fintype.equivFin (BellHalf budget)).symm
    ⟨k.1, by rw [card_bellHalf]; exact lt_of_lt_of_le k.2 hr⟩

private lemma embedFin_injective (budget : ℕ) {r : ℕ} (hr : r ≤ 2 ^ budget) :
    Function.Injective (embedFin budget hr) := by
  intro k l h
  have h' := (Fintype.equivFin (BellHalf budget)).symm.injective h
  exact Fin.ext (by simpa using congrArg Fin.val h')

private lemma reindex_map_eq_submatrix {X : Type} {Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : X ≃ Y) (M : CMatrix X) :
    (Channel.reindex e).map M = M.submatrix e.symm e.symm := by
  ext i j
  have hmap : ((Channel.reindex e).map M) i j =
      ((ReferenceIsometry.ofEquiv e).matrix * M *
        Matrix.conjTranspose (ReferenceIsometry.ofEquiv e).matrix) i j :=
    congrFun (congrFun (MatrixMap.ofReferenceIsometry_apply
      (ReferenceIsometry.ofEquiv e) M) i) j
  refine hmap.trans ?_
  show (∑ y : X, (∑ x : X,
        (if i = e x then (1 : ℂ) else 0) * M x y) *
      (starRingEnd ℂ) (if j = e y then 1 else 0)) =
    M (e.symm i) (e.symm j)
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

private lemma appendStateRight_map (τ : State B) (M : CMatrix A) :
    (fqswAppendStateRight τ).map M = Matrix.kronecker M τ.matrix := by
  change MatrixMap.kron (Channel.idChannel A).map
    (Channel.prepare (fun _ : PUnit.{1} => τ)).map
      ((Channel.reindex (fqswAppendRightUnitEquiv A)).map M) = _
  rw [reindex_map_eq_submatrix]
  have hunit :
      M.submatrix (fqswAppendRightUnitEquiv A).symm
        (fqswAppendRightUnitEquiv A).symm =
        Matrix.kronecker M (1 : CMatrix PUnit.{1}) := by
    ext i j
    simp [fqswAppendRightUnitEquiv, Matrix.kronecker,
      Matrix.kroneckerMap_apply]
  rw [hunit, MatrixMap.kron_apply_kronecker]
  have hid : (Channel.idChannel A).map M = M := by
    ext i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  have hprepare :
      (Channel.prepare (fun _ : PUnit.{1} => τ)).map
        (1 : CMatrix PUnit.{1}) = τ.matrix := by
    rw [Channel.prepare_map]
    simp
  rw [hid, hprepare]

private lemma appendBellResource_map_gen (budget : ℕ) (M : CMatrix (Prod A B)) :
    (appendBellResource (a := A) (b := B) budget).map M =
      (Matrix.kronecker M (bellResource budget).matrix).submatrix
        (resourceInputEquiv A B (BellHalf budget)).symm
        (resourceInputEquiv A B (BellHalf budget)).symm := by
  change (Channel.reindex (resourceInputEquiv A B (BellHalf budget))).map
    ((fqswAppendStateRight (bellResource budget)).map M) = _
  rw [appendStateRight_map, reindex_map_eq_submatrix]

private lemma resourceInputEquiv_symm_apply {α β ε : Type}
    (y : Prod (Prod α ε) (Prod β ε)) :
    (resourceInputEquiv α β ε).symm y = ((y.1.1, y.2.1), (y.1.2, y.2.2)) := rfl

private lemma resourceInputEquiv_apply {α β ε : Type}
    (x : Prod (Prod α β) (Prod ε ε)) :
    resourceInputEquiv α β ε x = ((x.1.1, x.2.1), (x.1.2, x.2.2)) := rfl

private lemma kron_smul_left {α β γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (c : ℂ) (Φ : MatrixMap α β) (Ψ : MatrixMap γ δ) :
    MatrixMap.kron (c • Φ) Ψ = c • MatrixMap.kron Φ Ψ := by
  apply LinearMap.ext
  intro X
  ext out out'
  change (∑ j : γ, ∑ j' : γ, ∑ i : α, ∑ i' : α,
      X (i, j) (i', j') * (c * Φ (Matrix.single i i' (1 : ℂ)) out.1 out'.1) *
        Ψ (Matrix.single j j' (1 : ℂ)) out.2 out'.2) =
    c * (∑ j : γ, ∑ j' : γ, ∑ i : α, ∑ i' : α,
      X (i, j) (i', j') * Φ (Matrix.single i i' (1 : ℂ)) out.1 out'.1 *
        Ψ (Matrix.single j j' (1 : ℂ)) out.2 out'.2)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i' _
  ring

omit [DecidableEq A] [DecidableEq B] in
private lemma sum_diag_partialTraceA (X : CMatrix (Prod A B)) :
    (∑ i : B, (QIT.partialTraceA (a := A) (b := B) X) i i) = Matrix.trace X := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, QIT.partialTraceA]
  rw [Finset.sum_comm]

private lemma kron_replacer_id_appendBellResource_map (budget : ℕ) (σA : State A)
    (X : CMatrix (Prod A B)) :
    MatrixMap.kron
      ((Channel.replacer (a := A) σA).prod (Channel.idChannel (BellHalf budget))).map
      (Channel.idChannel (Prod B (BellHalf budget))).map
      ((appendBellResource (a := A) (b := B) budget).map X) =
    (appendBellResource (a := A) (b := B) budget).map
      (Matrix.kronecker σA.matrix (QIT.partialTraceA X)) := by
  ext out out'
  rcases out with ⟨⟨a1, qA⟩, ⟨b1, qB⟩⟩
  rcases out' with ⟨⟨a1', qA'⟩, ⟨b1', qB'⟩⟩
  rw [MatrixMap.kron_idChannel_apply_slice]
  let Y : CMatrix (Prod A (BellHalf budget)) := fun i i' =>
    (appendBellResource (a := A) (b := B) budget).map X
      (Prod.mk i (Prod.mk b1 qB)) (Prod.mk i' (Prod.mk b1' qB'))
  change MatrixMap.kron ((Channel.replacer (a := A) σA).map)
      ((Channel.idChannel (BellHalf budget)).map) Y (a1, qA) (a1', qA') = _
  have hslice := MatrixMap.kron_idChannel_apply_slice ((Channel.replacer (a := A) σA).map)
    Y (a1, qA) (a1', qA')
  rw [hslice]
  change (Channel.replacer (a := A) σA).map
    (Matrix.of (fun i i' : A => Y (i, qA) (i', qA'))) a1 a1' = _
  rw [Channel.replacer_map]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Y,
    appendBellResource_map_gen, Matrix.submatrix_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply, QIT.partialTraceA, resourceInputEquiv_symm_apply,
    Matrix.of_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma kron_id_bobPrep_appendBellResource_map (budget : ℕ) (σA : State A)
    (σB : State (BellHalf budget)) (X : CMatrix (Prod A B)) :
    MatrixMap.kron (Channel.idChannel (Prod A (BellHalf budget))).map
      ((Channel.replacer (a := B) σB).prod (Channel.idChannel (BellHalf budget))).map
      ((appendBellResource (a := A) (b := B) budget).map
        (Matrix.kronecker σA.matrix (QIT.partialTraceA X))) =
    Matrix.trace X • (appendBellResource (a := A) (b := BellHalf budget) budget).map
      (Matrix.kronecker σA.matrix σB.matrix) := by
  ext out out'
  rcases out with ⟨⟨a1, qA⟩, ⟨q1, qB⟩⟩
  rcases out' with ⟨⟨a1', qA'⟩, ⟨q1', qB'⟩⟩
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  let Y : CMatrix (Prod B (BellHalf budget)) := fun i i' =>
    (appendBellResource (a := A) (b := B) budget).map
      (Matrix.kronecker σA.matrix (QIT.partialTraceA X))
        (Prod.mk (a1, qA) i) (Prod.mk (a1', qA') i')
  change MatrixMap.kron ((Channel.replacer (a := B) σB).map)
      ((Channel.idChannel (BellHalf budget)).map) Y (q1, qB) (q1', qB') = _
  have hslice := MatrixMap.kron_idChannel_apply_slice ((Channel.replacer (a := B) σB).map)
    Y (q1, qB) (q1', qB')
  rw [hslice]
  change (Channel.replacer (a := B) σB).map
    (Matrix.of (fun i i' : B => Y (i, qB) (i', qB'))) q1 q1' = _
  rw [Channel.replacer_map]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.of_apply,
    Y, appendBellResource_map_gen, Matrix.submatrix_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply, QIT.partialTraceA, resourceInputEquiv_symm_apply]
  have hdiag : (∑ i : B, ∑ x : A, X (x, i) (x, i)) = ∑ p : Prod A B, X p p := by
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type (f := fun p : Prod A B => X p p)).symm
  rw [← hdiag]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  ring

end Transport

section Achievable

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private theorem channel_ext_map_eq {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R S : Channel α β} (h : R.map = S.map) : R = S := by
  cases R
  cases S
  cases h
  rfl

private lemma traceNonincreasingCP_smul_ofReal {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {Φ : MatrixMap α β} (hΦ : MatrixMap.TraceNonincreasingCP Φ) :
    MatrixMap.TraceNonincreasingCP ((c : ℂ) • Φ) := by
  constructor
  · rw [MatrixMap.IsCompletelyPositive]
    have hpsd : (MatrixMap.choi Φ).PosSemidef := by
      have h := hΦ.completelyPositive
      rwa [MatrixMap.IsCompletelyPositive] at h
    have hchoi : MatrixMap.choi ((c : ℂ) • Φ) = (c : ℂ) • MatrixMap.choi Φ := by
      ext p q
      simp [MatrixMap.choi, LinearMap.smul_apply]
    rw [hchoi]
    exact Matrix.PosSemidef.smul hpsd (Complex.zero_le_real.mpr hc0)
  · intro X hX
    have happly : ((c : ℂ) • Φ) X = (c : ℂ) • Φ X := rfl
    rw [happly]
    have hre : ((c : ℂ) • Φ X).trace.re = c * (Φ X).trace.re := by
      rw [Matrix.trace_smul]
      simp [Complex.mul_re]
    rw [hre]
    have hnonneg : 0 ≤ (Φ X).trace.re :=
      (Matrix.PosSemidef.trace_nonneg (hΦ.mapsPositive X hX)).1
    have hle := hΦ.traceNonincreasing X hX
    calc
      c * (Φ X).trace.re ≤ 1 * (Φ X).trace.re :=
        mul_le_mul_of_nonneg_right hc1 hnonneg
      _ = (Φ X).trace.re := one_mul _
      _ ≤ X.trace.re := hle

/-- Compressed teleportation consumes no Bell pairs beyond the supplied resource.
The sampling node, local preprocessing and protocol continuations all have zero
additional path cost. -/
theorem exists_compressedTeleportationProtocol_zeroCost
    (budget : ℕ) (σ : State (Prod a b)) (hD : schmidtNumber σ ≤ 2 ^ budget) :
    ∃ P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b,
      P.maxBellCost = 0 ∧ effectiveChannel budget P = Channel.replacer σ := by
  classical
  obtain ⟨m, p, ψ, hp, hψrank, hσ⟩ :=
    (schmidtClass_iff_pureDecomposition σ).mp (schmidtNumber_spec σ)
  have hterm_trace : ∀ i : Fin m, (p i • (ψ i).state.matrix).trace = (p i : ℂ) := by
    intro i
    rw [real_smul_cMatrix, Matrix.trace_smul, (ψ i).state.trace_eq_one, smul_eq_mul, mul_one]
  have hpsumC : (∑ i : Fin m, (p i : ℂ)) = 1 := by
    have htr := congrArg Matrix.trace hσ
    rw [σ.trace_eq_one, Matrix.trace_sum] at htr
    simp_rw [hterm_trace] at htr
    exact htr.symm
  have hpsum : (∑ i : Fin m, p i) = 1 := by
    have h := congrArg Complex.re hpsumC
    simpa using h
  have hp_le_one : ∀ i : Fin m, p i ≤ 1 := by
    intro i
    have h := Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ i)
    rwa [hpsum] at h
  have hfac_exists : ∀ i : Fin m, ∃ (A : a → Fin (schmidtRank (ψ i).amp) → ℂ)
      (B : b → Fin (schmidtRank (ψ i).amp) → ℂ),
      (∀ x y, (ψ i).amp (x, y) = ∑ k, A x k * B y k) ∧
      (∀ k l, ∑ y, B y k * star (B y l) = if k = l then (1 : ℂ) else 0) :=
    fun i => exists_schmidt_factorization (ψ i).amp
  choose Af Bf hpair using hfac_exists
  have hfac : ∀ i : Fin m, ∀ x y,
      (ψ i).amp (x, y) = ∑ k, Af i x k * Bf i y k := fun i => (hpair i).1
  have horth : ∀ i : Fin m, ∀ k l,
      ∑ y : b, Bf i y k * star (Bf i y l) = if k = l then (1 : ℂ) else 0 :=
    fun i => (hpair i).2
  let x₀ : Prod a b := Classical.choice σ.nonempty
  let b₀ : b := x₀.2
  have htot : ∀ i : Fin m, schmidtRank (ψ i).amp ≤ 2 ^ budget :=
    fun i => (hψrank i).trans hD
  let emb : (i : Fin m) → Fin (schmidtRank (ψ i).amp) → BellHalf budget :=
    fun i => embedFin budget (htot i)
  have hemb : ∀ i : Fin m, Function.Injective (emb i) :=
    fun i => embedFin_injective budget (htot i)
  have htrace : ∀ i : Fin m,
      (rankOneMatrix (targetAmplitude (Af i) (Bf i))).trace = 1 := by
    intro i
    have hfun : targetAmplitude (Af i) (Bf i) = (ψ i).amp := by
      funext x
      exact (hfac i x.1 x.2).symm
    rw [hfun]
    exact (ψ i).trace_rankOne_eq_one
  let prep : Fin m → State (Prod a (BellHalf budget)) := fun i =>
    preparedState (Af i) (Bf i) (emb i) b₀ (hemb i) (horth i) (htrace i)
  let dec : Fin m → Channel (BellHalf budget) b := fun i =>
    decodeChannel (Bf i) (emb i) b₀ (hemb i) (horth i)
  let branchBase : Channel (Prod a (BellHalf budget)) (Prod a (BellHalf budget)) :=
    (Channel.replacer (a := a) σ.marginalA).prod (Channel.idChannel (BellHalf budget))
  let bobPrep : Channel (Prod b (BellHalf budget))
      (Prod (BellHalf budget) (BellHalf budget)) :=
    (Channel.replacer (a := b) (bellResource budget).marginalA).prod
      (Channel.idChannel (BellHalf budget))
  let cont : Fin m → MultiRoundLOCC
      (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b := fun i =>
    (((teleportationPreparationProtocol (a₀ := a) (b₀ := BellHalf budget)
        budget (prep i)).prependBob bobPrep).postprocessBob (dec i))
  have hbranchTNI : ∀ i : Fin m,
      MatrixMap.TraceNonincreasingCP ((p i : ℂ) • branchBase.map) := fun i =>
    traceNonincreasingCP_smul_ofReal (hp i) (hp_le_one i)
      (MatrixMap.traceNonincreasingCP_of_tracePreserving
        branchBase.completelyPositive branchBase.tracePreserving)
  let M : FiniteInstrument (Prod a (BellHalf budget)) (Prod a (BellHalf budget))
      (Fin m) :=
    { branch := fun i => (p i : ℂ) • branchBase.map
      branchTraceNonincreasingCP := hbranchTNI
      total := branchBase
      sum_branch_eq_total := by
        rw [← Finset.sum_smul, hpsumC, one_smul] }
  let P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b :=
    .alice M (fun _ => 0) (fun i => cont i)
  refine ⟨P, ?_, ?_⟩
  · have hcont (i : Fin m) : (cont i).maxBellCost = 0 := by
      simp [cont, teleportationPreparationProtocol]
    change (Finset.univ.sup fun i : Fin m ↦ 0 + (cont i).maxBellCost) = 0
    simp [hcont]
  apply channel_ext_map_eq
  apply LinearMap.ext
  intro X
  rw [Channel.replacer_map]
  let X' : CMatrix (Prod (Prod a (BellHalf budget))
      (Prod b (BellHalf budget))) :=
    (appendBellResource (a := a) (b := b) budget).map X
  have hreal : P.realization.map X' =
      ∑ i : Fin m, (cont i).realization.map
        (MatrixMap.kron (M.branch i)
          (Channel.idChannel (Prod b (BellHalf budget))).map X') := by
    change (instrumentChannel (M.prodIdRight (R := Prod b (BellHalf budget)))
      (fun i => (cont i).realization)).map X' = _
    rw [show (instrumentChannel (M.prodIdRight (R := Prod b (BellHalf budget)))
        (fun i => (cont i).realization)).map =
        ∑ i : Fin m, (cont i).realization.map.comp
          ((M.prodIdRight (R := Prod b (BellHalf budget))).branch i) from rfl]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply,
      FiniteInstrument.prodIdRight_branch]
  change P.realization.map X' = X.trace • σ.matrix
  rw [hreal]
  have hcont_real : ∀ i : Fin m, (cont i).realization.map =
      ((Channel.idChannel a).prod (dec i)).map.comp
        ((teleportationPreparationProtocol (a₀ := a) (b₀ := BellHalf budget)
            budget (prep i)).realization.map.comp
          (((Channel.idChannel (Prod a (BellHalf budget))).prod bobPrep).map)) := by
    intro i
    dsimp only [cont]
    simp only [MultiRoundLOCC.postprocessBob_realization_map,
      MultiRoundLOCC.prependBob_realization_map]
  have hterm : ∀ i : Fin m,
      (cont i).realization.map
        (MatrixMap.kron (M.branch i)
          (Channel.idChannel (Prod b (BellHalf budget))).map X') =
      ((p i : ℂ) * X.trace) • (ψ i).state.matrix := by
    intro i
    -- step 1: pull out scalar branch
    have hbr : M.branch i = (p i : ℂ) • branchBase.map := rfl
    have hstep1 : MatrixMap.kron (M.branch i)
        (Channel.idChannel (Prod b (BellHalf budget))).map X' =
        (p i : ℂ) • MatrixMap.kron branchBase.map
          (Channel.idChannel (Prod b (BellHalf budget))).map X' := by
      rw [hbr, kron_smul_left]
      rfl
    -- step 2: replace branchBase by appendBellResource of partial trace
    have hstep2 : MatrixMap.kron branchBase.map
        (Channel.idChannel (Prod b (BellHalf budget))).map X' =
        (appendBellResource (a := a) (b := b) budget).map
          (Matrix.kronecker σ.marginalA.matrix (QIT.partialTraceA X)) := by
      exact kron_replacer_id_appendBellResource_map budget σ.marginalA X
    -- step 3: Bob prep move scalar trace out
    have hstep3 :
        MatrixMap.kron (Channel.idChannel (Prod a (BellHalf budget))).map
          bobPrep.map
          ((appendBellResource (a := a) (b := b) budget).map
            (Matrix.kronecker σ.marginalA.matrix (QIT.partialTraceA X))) =
        X.trace • (appendBellResource (a := a) (b := BellHalf budget) budget).map
          (Matrix.kronecker σ.marginalA.matrix (bellResource budget).marginalA.matrix) := by
      exact kron_id_bobPrep_appendBellResource_map budget σ.marginalA
        (bellResource budget).marginalA X
    have htp : (teleportationPreparationProtocol (a₀ := a)
          (b₀ := BellHalf budget) budget (prep i)).realization.map.comp
        ((appendBellResource (a := a) (b := BellHalf budget) budget).map) =
        (Channel.replacer (a := Prod a (BellHalf budget)) (prep i)).map :=
      congrArg Channel.map
        (teleportationPreparationProtocol_effectiveChannel budget (prep i))
    have htrace_kron : (Matrix.kronecker σ.marginalA.matrix
        (bellResource budget).marginalA.matrix).trace = 1 := by
      simpa [State.prod] using
        (σ.marginalA.prod (bellResource budget).marginalA).trace_eq_one
    have hprep_map : (Channel.replacer (a := Prod a (BellHalf budget)) (prep i)).map
        (Matrix.kronecker σ.marginalA.matrix
          (bellResource budget).marginalA.matrix) = (prep i).matrix := by
      rw [Channel.replacer_map, htrace_kron, one_smul]
    have hprep_dec : ((Channel.idChannel a).prod (dec i)).map (prep i).matrix =
        (ψ i).state.matrix := by
      have h := prod_decodeChannel_preparedState (Af i) (Bf i) (emb i) b₀
        (hemb i) (horth i) (htrace i)
      rw [h]
      have hfun : targetAmplitude (Af i) (Bf i) = (ψ i).amp := by
        funext x
        exact (hfac i x.1 x.2).symm
      rw [hfun, PureVector.state_matrix]
    have hcombine :
        (teleportationPreparationProtocol (a₀ := a) (b₀ := BellHalf budget)
            budget (prep i)).realization.map
          (MatrixMap.kron (Channel.idChannel (Prod a (BellHalf budget))).map bobPrep.map
            (MatrixMap.kron (M.branch i)
              (Channel.idChannel (Prod b (BellHalf budget))).map X')) =
        ((p i : ℂ) * X.trace) • (prep i).matrix := by
      rw [hstep1, map_smul]
      rw [show MatrixMap.kron (Channel.idChannel (Prod a (BellHalf budget))).map
            bobPrep.map
            (MatrixMap.kron branchBase.map
              (Channel.idChannel (Prod b (BellHalf budget))).map X') =
          MatrixMap.kron (Channel.idChannel (Prod a (BellHalf budget))).map bobPrep.map
            ((appendBellResource (a := a) (b := b) budget).map
              (Matrix.kronecker σ.marginalA.matrix (QIT.partialTraceA X))) from by
        rw [hstep2]]
      rw [hstep3]
      simp only [map_smul]
      have happ :
          (teleportationPreparationProtocol (a₀ := a) (b₀ := BellHalf budget)
              budget (prep i)).realization.map
            ((appendBellResource (a := a) (b := BellHalf budget) budget).map
              (Matrix.kronecker σ.marginalA.matrix
                (bellResource budget).marginalA.matrix)) = (prep i).matrix := by
        have h2 := LinearMap.congr_fun htp
          (Matrix.kronecker σ.marginalA.matrix
            (bellResource budget).marginalA.matrix)
        simp only [LinearMap.comp_apply] at h2
        rw [h2, hprep_map]
      rw [happ]
      rw [smul_smul]
    rw [hcont_real i]
    simp only [LinearMap.comp_apply]
    change ((Channel.idChannel a).prod (dec i)).map
      ((teleportationPreparationProtocol (a₀ := a) (b₀ := BellHalf budget)
          budget (prep i)).realization.map
        (MatrixMap.kron (Channel.idChannel (Prod a (BellHalf budget))).map
          bobPrep.map
          (MatrixMap.kron (M.branch i)
            (Channel.idChannel (Prod b (BellHalf budget))).map X'))) = _
    rw [hcombine]
    rw [map_smul]
    rw [hprep_dec]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  have hσC : σ.matrix = ∑ i : Fin m, (p i : ℂ) • (ψ i).state.matrix := by
    rw [hσ]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_smul_cMatrix]
  rw [hσC, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]
  congr 1
  ring

/-- **Zero-error compressed teleportation.**  Every bipartite state of Schmidt
number at most `2 ^ budget` is prepared exactly by an adaptive multi-round LOCC
protocol supplied with `budget` physical Bell pairs. -/
theorem exists_compressedTeleportationProtocol
    (budget : ℕ) (σ : State (Prod a b)) (hD : schmidtNumber σ ≤ 2 ^ budget) :
    ∃ P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b,
      effectiveChannel budget P = Channel.replacer σ := by
  obtain ⟨P, _, hP⟩ := exists_compressedTeleportationProtocol_zeroCost budget σ hD
  exact ⟨P, hP⟩

/-- Zero-error protocol existence from the Schmidt-number bound. -/
theorem exists_protocolError_eq_zero_of_schmidtNumber_le_two_pow
    (budget : ℕ) (σ : State (Prod a b)) (hD : schmidtNumber σ ≤ 2 ^ budget) :
    ∃ P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b,
      protocolError budget P σ = 0 := by
  obtain ⟨P, hP⟩ := exists_compressedTeleportationProtocol budget σ hD
  exact ⟨P, protocolError_eq_zero_of_effectiveChannel_eq_replacer budget P σ hP⟩

/-- The operational error vanishes whenever the budget is at least
`⌈log₂ SN σ⌉`. -/
theorem operationalError_eq_zero_of_schmidtNumber_le_two_pow
    (budget : ℕ) (σ : State (Prod a b)) (hD : schmidtNumber σ ≤ 2 ^ budget) :
    operationalError budget σ = 0 := by
  obtain ⟨P, hP⟩ := exists_compressedTeleportationProtocol budget σ hD
  exact operationalError_eq_zero_of_exists_exactPreparation budget σ ⟨P, hP⟩

end Achievable

section ExactBudget

/-- The least `b` with `D ≤ 2 ^ b`. -/
noncomputable def ceilLog2 (D : ℕ) : ℕ := by
  classical
  exact Nat.find (p := fun b => D ≤ 2 ^ b) ⟨D, Nat.le_of_lt D.lt_two_pow_self⟩

theorem le_two_pow_ceilLog2 (D : ℕ) : D ≤ 2 ^ ceilLog2 D := by
  classical
  exact Nat.find_spec (p := fun b => D ≤ 2 ^ b) ⟨D, Nat.le_of_lt D.lt_two_pow_self⟩

theorem ceilLog2_le_iff {D b : ℕ} : ceilLog2 D ≤ b ↔ D ≤ 2 ^ b := by
  classical
  constructor
  · intro h
    exact (le_two_pow_ceilLog2 D).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) h)
  · intro h
    exact Nat.find_min' (p := fun c => D ≤ 2 ^ c)
      ⟨D, Nat.le_of_lt D.lt_two_pow_self⟩ h

theorem ceilLog2_one : ceilLog2 1 = 0 := by
  apply le_antisymm
  · rw [ceilLog2_le_iff]
    norm_num
  · omega

theorem ceilLog2_two : ceilLog2 2 = 1 := by
  apply le_antisymm
  · rw [ceilLog2_le_iff]
    norm_num
  · by_contra h
    have h0 : ceilLog2 2 = 0 := by omega
    have hle := le_two_pow_ceilLog2 2
    rw [h0] at hle
    norm_num at hle

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Existence of a zero-error protocol on `ρ^⊗n` with a given Bell budget. -/
def ZeroErrorBudget (ρ : State (Prod a b)) (n budget : ℕ) : Prop :=
  ∃ P : MultiRoundLOCC
    (Prod (TensorPower a n) (BellHalf budget))
    (Prod (TensorPower b n) (BellHalf budget))
    (TensorPower a n) (TensorPower b n),
    protocolError budget P (ρ.tensorPowerBipartite n) = 0

theorem exists_zeroErrorBudget (ρ : State (Prod a b)) (n : ℕ) :
    ∃ budget : ℕ, ZeroErrorBudget ρ n budget := by
  classical
  let D := schmidtNumber (ρ.tensorPowerBipartite n)
  obtain ⟨P, hP⟩ := exists_compressedTeleportationProtocol (ceilLog2 D)
    (ρ.tensorPowerBipartite n) (le_two_pow_ceilLog2 D)
  exact ⟨ceilLog2 D, P,
    protocolError_eq_zero_of_effectiveChannel_eq_replacer _ _ _ hP⟩

/-- The minimum integer Bell-pair budget for zero error on `ρ^⊗n`. -/
noncomputable def exactBellBudget (ρ : State (Prod a b)) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (p := ZeroErrorBudget ρ n) (exists_zeroErrorBudget ρ n)

theorem exactBellBudget_spec (ρ : State (Prod a b)) (n : ℕ) :
    ∃ P : MultiRoundLOCC
      (Prod (TensorPower a n) (BellHalf (exactBellBudget ρ n)))
      (Prod (TensorPower b n) (BellHalf (exactBellBudget ρ n)))
      (TensorPower a n) (TensorPower b n),
      protocolError (exactBellBudget ρ n) P (ρ.tensorPowerBipartite n) = 0 := by
  classical
  exact Nat.find_spec (p := ZeroErrorBudget ρ n) (exists_zeroErrorBudget ρ n)

theorem le_exactBellBudget (ρ : State (Prod a b)) (n : ℕ) {budget : ℕ}
    (P : MultiRoundLOCC
      (Prod (TensorPower a n) (BellHalf budget))
      (Prod (TensorPower b n) (BellHalf budget))
      (TensorPower a n) (TensorPower b n))
    (hzero : protocolError budget P (ρ.tensorPowerBipartite n) = 0) :
    exactBellBudget ρ n ≤ budget := by
  classical
  exact Nat.find_min' (p := ZeroErrorBudget ρ n)
    (exists_zeroErrorBudget ρ n) ⟨P, hzero⟩

theorem exactBellBudget_le_ceilLog2 (ρ : State (Prod a b)) (n : ℕ) :
    exactBellBudget ρ n ≤
      ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n)) := by
  classical
  let D := schmidtNumber (ρ.tensorPowerBipartite n)
  obtain ⟨P, hP⟩ := exists_compressedTeleportationProtocol (ceilLog2 D)
    (ρ.tensorPowerBipartite n) (le_two_pow_ceilLog2 D)
  have hzero : protocolError (ceilLog2 D) P (ρ.tensorPowerBipartite n) = 0 :=
    protocolError_eq_zero_of_effectiveChannel_eq_replacer _ _ _ hP
  exact Nat.find_min' (p := ZeroErrorBudget ρ n)
    (exists_zeroErrorBudget ρ n) ⟨P, hzero⟩

theorem ceilLog2_schmidtNumber_le_exactBellBudget (ρ : State (Prod a b)) (n : ℕ)
    (hprod : HasProductVectorInSupport ρ) :
    ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n)) ≤ exactBellBudget ρ n := by
  classical
  obtain ⟨P, hzero⟩ := exactBellBudget_spec ρ n
  rw [ceilLog2_le_iff]
  exact schmidtNumber_tensorPowerBipartite_le_two_pow_of_protocolError_eq_zero
    n (exactBellBudget ρ n) P ρ hprod hzero

/-- **Exact Bell budget formula** (Eq. `sm:eq:exact`): when the support of `ρ`
contains a product vector, the minimum integer Bell budget for zero-error
preparation of `ρ^⊗n` is `⌈log₂ SN(ρ^⊗n)⌉`. -/
theorem exactBellBudget_eq_ceilLog2_schmidtNumber (ρ : State (Prod a b)) (n : ℕ)
    (hprod : HasProductVectorInSupport ρ) :
    exactBellBudget ρ n =
      ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n)) :=
  le_antisymm (exactBellBudget_le_ceilLog2 ρ n)
    (ceilLog2_schmidtNumber_le_exactBellBudget ρ n hprod)

/-- A zero-error protocol exists at the Schmidt-number ceiling. -/
theorem exists_protocolError_eq_zero_ceilLog2 (ρ : State (Prod a b)) (n : ℕ) :
    ∃ P : MultiRoundLOCC
      (Prod (TensorPower a n)
        (BellHalf (ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n)))))
      (Prod (TensorPower b n)
        (BellHalf (ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n)))))
      (TensorPower a n) (TensorPower b n),
      protocolError (ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n))) P
        (ρ.tensorPowerBipartite n) = 0 := by
  classical
  let D := schmidtNumber (ρ.tensorPowerBipartite n)
  obtain ⟨P, hP⟩ := exists_compressedTeleportationProtocol (ceilLog2 D)
    (ρ.tensorPowerBipartite n) (le_two_pow_ceilLog2 D)
  exact ⟨P, protocolError_eq_zero_of_effectiveChannel_eq_replacer _ _ _ hP⟩

/-- Operational optimal error vanishes at the Schmidt-number ceiling. -/
theorem iidOperationalError_eq_zero_of_ceilLog2
    (ρ : State (Prod a b)) (n : ℕ) :
    iidOperationalError n
      (ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite n))) ρ = 0 := by
  unfold iidOperationalError
  exact operationalError_eq_zero_of_schmidtNumber_le_two_pow _
    (ρ.tensorPowerBipartite n) (le_two_pow_ceilLog2 _)

end ExactBudget


end Replacement

end

end Decoupling.LOCC
