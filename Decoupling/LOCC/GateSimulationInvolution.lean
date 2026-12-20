import Decoupling.LOCC.GateSimulation
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Hermitian-involution expansion (issue #17, `hLie` part A)

This module proves the expansion of the Hermitian part of `H` in Hermitian involutions
(step 1 of the proof of Lemma `sm:lem:simulation`), i.e. the involution-expansion half of
the explicit `hLie` hypothesis of `Decoupling.LOCC.simulation_by_LOCC`.

Exported results:

* `unitary_hermPart_antiHermPart_contraction` — the Hermitian part `(U + Uᴴ)/2` and the
  anti-Hermitian coefficient `(U − Uᴴ)/(2i)` of a unitary `U` are Hermitian contractions
  (Loewner form `−1 ≤ K ≤ 1`).
* `exists_involutionExpansion_of_contraction` — a Hermitian contraction on a finite register
  is a real combination of Hermitian involutions with total absolute coefficient at most `1`.
* `hermitianPart_kronecker_identity` — the Hermitian-part identity
  `H = Σ_j a_j (Re U_j ⊗ Re V_j − Im U_j ⊗ Im V_j)`.
* `kronecker_involutionExpansion` — the expansion of a Kronecker product of two such
  expansions, with the multiplicativity of the total absolute coefficient.
* `exists_involutionExpansion` — the main theorem.

The local expansion of a Hermitian contraction is obtained from the spectral theorem as a
product-weight convex combination of sign matrices `U diag(sgn ∘ ε) Uᴴ`; it has
`2 ^ Fintype.card s` terms, and only its existence is claimed. The companion module
`GateSimulationLie` proves the quantitative Lie product formula for a Hamiltonian in
this form. The adaptive protocol `hSim` (issues #39–#41) is not part of this module,
and issue #17 is not closed by it.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix Kronecker

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- The Hermitian part `(U + Uᴴ) / 2` of a matrix. -/
def hermPart {s : Type} [Fintype s] [DecidableEq s] (U : CMatrix s) : CMatrix s :=
  ((2 : ℂ)⁻¹) • (U + Uᴴ)

/-- The anti-Hermitian coefficient `(U − Uᴴ) / (2 i)` of a matrix. -/
def antiHermPart {s : Type} [Fintype s] [DecidableEq s] (U : CMatrix s) : CMatrix s :=
  (-(Complex.I / 2)) • (U - Uᴴ)

private lemma conjTranspose_hermPart {s : Type} [Fintype s] [DecidableEq s] (U : CMatrix s) :
    (hermPart U)ᴴ = hermPart U := by
  simp [hermPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]

private lemma conjTranspose_antiHermPart {s : Type} [Fintype s] [DecidableEq s] (U : CMatrix s) :
    (antiHermPart U)ᴴ = antiHermPart U := by
  unfold antiHermPart
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  have h : star (-(Complex.I / 2)) = Complex.I / 2 := by simp [Complex.conj_I]; ring
  rw [h, smul_sub, neg_smul, ← smul_neg, neg_sub, smul_sub]

/-- The anti-Hermitian part of a matrix is the Hermitian part of `−i` times the matrix. -/
private lemma antiHermPart_eq_hermPart {s : Type} [Fintype s] [DecidableEq s] (U : CMatrix s) :
    antiHermPart U = hermPart ((-Complex.I) • U) := by
  unfold antiHermPart hermPart
  rw [Matrix.conjTranspose_smul]
  have h : star (-Complex.I) = Complex.I := by simp [Complex.conj_I]
  rw [h, smul_add, smul_smul, smul_smul]
  have h1 : ((2 : ℂ)⁻¹ * -Complex.I) = -(Complex.I / 2) := by ring
  have h2 : ((2 : ℂ)⁻¹ * Complex.I) = Complex.I / 2 := by ring
  rw [h1, h2]
  module

private lemma neg_I_smul_mem_unitaryGroup {s : Type} [Fintype s] [DecidableEq s]
    (U : CMatrix s) (hU : U ∈ Matrix.unitaryGroup s ℂ) :
    (-Complex.I) • U ∈ Matrix.unitaryGroup s ℂ := by
  have hU' : U * Uᴴ = 1 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
    exact hU
  rw [Matrix.mem_unitaryGroup_iff]
  have hc : star ((-Complex.I) • U) = Complex.I • Uᴴ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul]
    simp [Complex.conj_I]
  rw [hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU']
  have h2 : -Complex.I * Complex.I = 1 := by simp [Complex.I_mul_I]
  rw [h2, one_smul]

private lemma one_sub_hermPart {s : Type} [Fintype s] [DecidableEq s]
    (U : CMatrix s) (hU : U ∈ Matrix.unitaryGroup s ℂ) :
    1 - hermPart U = ((2 : ℂ)⁻¹) • ((1 - U)ᴴ * (1 - U)) := by
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h : (1 - U)ᴴ * (1 - U) = (2 : ℂ) • 1 - U - Uᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hU', two_smul]
    abel
  rw [h]
  unfold hermPart
  rw [smul_sub, smul_sub, smul_smul, smul_add]
  have h2 : ((2 : ℂ)⁻¹ * 2) = 1 := by norm_num
  rw [h2, one_smul]
  abel

private lemma hermPart_add_one {s : Type} [Fintype s] [DecidableEq s]
    (U : CMatrix s) (hU : U ∈ Matrix.unitaryGroup s ℂ) :
    hermPart U + 1 = ((2 : ℂ)⁻¹) • ((1 + U)ᴴ * (1 + U)) := by
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h : (1 + U)ᴴ * (1 + U) = (2 : ℂ) • 1 + U + Uᴴ := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, hU', two_smul]
    abel
  rw [h]
  have h2 : ((2 : ℂ)⁻¹ * 2) = 1 := by norm_num
  calc hermPart U + 1 = ((2 : ℂ)⁻¹) • (U + Uᴴ) + 1 := by unfold hermPart; rfl
    _ = ((2 : ℂ)⁻¹) • (U + Uᴴ) + ((2 : ℂ)⁻¹ * 2) • (1 : CMatrix s) := by rw [h2, one_smul]
    _ = ((2 : ℂ)⁻¹) • (U + Uᴴ) + ((2 : ℂ)⁻¹) • ((2 : ℂ) • (1 : CMatrix s)) := by rw [smul_smul]
    _ = ((2 : ℂ)⁻¹) • (U + Uᴴ + (2 : ℂ) • (1 : CMatrix s)) := by rw [← smul_add]
    _ = ((2 : ℂ)⁻¹) • ((2 : ℂ) • (1 : CMatrix s) + U + Uᴴ) := by congr 1; abel

private lemma inv_two_nonneg : (0 : ℂ) ≤ (2 : ℂ)⁻¹ := by
  rw [RCLike.nonneg_iff]
  simp

private lemma hermPart_le_one {s : Type} [Fintype s] [DecidableEq s]
    (U : CMatrix s) (hU : U ∈ Matrix.unitaryGroup s ℂ) : hermPart U ≤ 1 := by
  show (1 - hermPart U).PosSemidef
  rw [one_sub_hermPart U hU]
  exact (Matrix.posSemidef_conjTranspose_mul_self (1 - U)).smul inv_two_nonneg

private lemma neg_one_le_hermPart {s : Type} [Fintype s] [DecidableEq s]
    (U : CMatrix s) (hU : U ∈ Matrix.unitaryGroup s ℂ) : -(1 : CMatrix s) ≤ hermPart U := by
  show (hermPart U - -(1 : CMatrix s)).PosSemidef
  rw [sub_neg_eq_add, hermPart_add_one U hU]
  exact (Matrix.posSemidef_conjTranspose_mul_self (1 + U)).smul inv_two_nonneg

/-- **Building block 1.** For a unitary `U`, the Hermitian part `hermPart U = (U + Uᴴ)/2` and
the anti-Hermitian coefficient `antiHermPart U = (U − Uᴴ)/(2i)` are Hermitian contractions, in the
Loewner form `−1 ≤ K ≤ 1` that `exists_involutionExpansion_of_contraction` consumes.  The
contraction bounds come from the identities `1 − hermPart U = ½ (1 − U)ᴴ (1 − U)` and
`hermPart U + 1 = ½ (1 + U)ᴴ (1 + U)`; the anti-Hermitian part is the Hermitian part of the
unitary `−i U`. -/
theorem unitary_hermPart_antiHermPart_contraction (s : Type) [Fintype s] [DecidableEq s]
    (U : CMatrix s) (hU : U ∈ Matrix.unitaryGroup s ℂ) :
    (hermPart U).IsHermitian ∧ -(1 : CMatrix s) ≤ hermPart U ∧ hermPart U ≤ 1 ∧
      (antiHermPart U).IsHermitian ∧ -(1 : CMatrix s) ≤ antiHermPart U ∧
      antiHermPart U ≤ 1 := by
  have h1 : (hermPart U).IsHermitian := conjTranspose_hermPart U
  have h2 := hermPart_le_one U hU
  have h3 := neg_one_le_hermPart U hU
  have hU' : (-Complex.I) • U ∈ Matrix.unitaryGroup s ℂ := neg_I_smul_mem_unitaryGroup U hU
  refine ⟨h1, h3, h2, conjTranspose_antiHermPart U, ?_, ?_⟩
  · rw [antiHermPart_eq_hermPart U]
    exact neg_one_le_hermPart _ hU'
  · rw [antiHermPart_eq_hermPart U]
    exact hermPart_le_one _ hU'

/-! ### Building block 2: expansion of a Hermitian contraction -/

/-- The sign `±1` attached to a Boolean. -/
private def sgnBool (b : Bool) : ℝ := if b then 1 else -1

private lemma sgnBool_mul_self (b : Bool) : sgnBool b * sgnBool b = 1 := by
  cases b <;> simp [sgnBool]

/-- Splitting off one factor of a product over a finite type. -/
private lemma prod_univ_split_at {R : Type*} [CommMonoid R] {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → R) (j : X) : ∏ k, f k = f j * ∏ k : {k // k ≠ j}, f k.1 := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase j) f]
  exact Fintype.prod_equiv
    { toFun := fun k => ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k => ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
    (fun k => f k.1) (fun k => f k.1) (fun _ => rfl)

/-- The weighted sum, over all Boolean functions on a finite type, of the product of a family of
weights times a function of one coordinate: it is the weighted average at that coordinate times
the product of the weight sums over the remaining coordinates. -/
private lemma sum_prod_mul_apply {R : Type*} [CommRing R] {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → Bool → R) (g : Bool → R) (j : X) :
    (∑ ε : X → Bool, (∏ k, f k (ε k)) * g (ε j)) =
      (∑ b, f j b * g b) * ∏ k : {k // k ≠ j}, ∑ b, f k.1 b := by
  let e : (X → Bool) ≃ Bool × ({k // k ≠ j} → Bool) := Equiv.piSplitAt j (fun _ => Bool)
  have hsame : ∀ (b : Bool) (h : {k // k ≠ j} → Bool), e.symm (b, h) j = b := by
    intro b h
    simp [e, Equiv.piSplitAt]
  have hne : ∀ (b : Bool) (h : {k // k ≠ j} → Bool) (k : X) (hk : k ≠ j),
      e.symm (b, h) k = h ⟨k, hk⟩ := by
    intro b h k hk
    simp [e, Equiv.piSplitAt, hk]
  have hterm : ∀ (b : Bool) (h : {k // k ≠ j} → Bool),
      (∏ k, f k (e.symm (b, h) k)) * g (e.symm (b, h) j) =
        f j b * g b * ∏ k : {k // k ≠ j}, f k.1 (h k) := by
    intro b h
    rw [prod_univ_split_at (fun k => f k (e.symm (b, h) k)) j, hsame b h]
    have hp : (∏ k : {k // k ≠ j}, f k.1 (e.symm (b, h) k.1)) =
        ∏ k : {k // k ≠ j}, f k.1 (h k) :=
      Finset.prod_congr rfl (fun k _ => by rw [hne b h k.1 k.2])
    rw [hp]
    ring
  rw [← Equiv.sum_comp e.symm (fun ε : X → Bool => (∏ k, f k (ε k)) * g (ε j)),
    Fintype.sum_prod_type]
  simp_rw [hterm]
  have hinner : ∀ b : Bool,
      (∑ h : {k // k ≠ j} → Bool, f j b * g b * ∏ k : {k // k ≠ j}, f k.1 (h k)) =
        f j b * g b * ∏ k : {k // k ≠ j}, ∑ b', f k.1 b' := by
    intro b
    rw [← Finset.mul_sum, ← Fintype.prod_sum]
  rw [Finset.sum_congr rfl (fun b _ => hinner b), ← Finset.sum_mul]

/-- The eigenvalues of a Hermitian contraction lie in `[-1, 1]`. -/
private lemma abs_eigenvalues_le_one {s : Type} [Fintype s] [DecidableEq s] (K : CMatrix s)
    (hK : K.IsHermitian) (hlo : -(1 : CMatrix s) ≤ K) (hhi : K ≤ 1) (i : s) :
    |hK.eigenvalues i| ≤ 1 := by
  have hpos1 : (1 - K).PosSemidef := hhi
  have hpos2 : (K + 1).PosSemidef := by
    rw [← sub_neg_eq_add]
    exact hlo
  let v : s → ℂ := ⇑(hK.eigenvectorBasis i)
  have heig : K *ᵥ v = (hK.eigenvalues i : ℂ) • v := by
    have h0 : K *ᵥ v = (hK.eigenvalues i) • v := hK.mulVec_eigenvectorBasis i
    rw [h0]
    funext k
    simp [Complex.real_smul]
  have hnv : star v ⬝ᵥ v = 1 := by
    have hinner : star v ⬝ᵥ v = inner ℂ (hK.eigenvectorBasis i) (hK.eigenvectorBasis i) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hinner, inner_self_eq_norm_sq_to_K, hK.eigenvectorBasis.orthonormal.1 i]
    simp
  have h1 : 0 ≤ 1 - hK.eigenvalues i := by
    have := hpos1.re_dotProduct_nonneg v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, heig, dotProduct_sub, dotProduct_smul, hnv] at this
    simpa using this
  have h2 : 0 ≤ hK.eigenvalues i + 1 := by
    have := hpos2.re_dotProduct_nonneg v
    rw [Matrix.add_mulVec, Matrix.one_mulVec, heig, dotProduct_add, dotProduct_smul, hnv] at this
    simpa using this
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Building block 2.** A Hermitian contraction `K` on a finite register is a real combination of
Hermitian involutions with total absolute coefficient at most `1`.

The proof uses the spectral theorem `K = U diag(μ) Uᴴ` together with `|μ i| ≤ 1`, and then writes
the diagonal matrix as a convex combination of sign matrices: indexed by Boolean functions
`ε : s → Bool`, with weights `w ε = ∏ i, (if ε i then (1 + μ i)/2 else (1 − μ i)/2) ≥ 0`, one has
`∑ ε, w ε = 1` and `∑ ε, w ε • diag(sgn ∘ ε) = diag(μ)`.  Hence
`K = ∑ ε, w ε • (U diag(sgn ∘ ε) Uᴴ)` and each `U diag(sgn ∘ ε) Uᴴ` is a Hermitian involution.
No `Nonempty` hypothesis is needed: for an empty register the single sign matrix is `0 = 1`. -/
theorem exists_involutionExpansion_of_contraction (s : Type) [Fintype s] [DecidableEq s]
    (K : CMatrix s) (hK : K.IsHermitian) (hlo : -(1 : CMatrix s) ≤ K) (hhi : K ≤ 1) :
    ∃ (n : ℕ) (lam : Fin n → ℝ) (P : Fin n → CMatrix s),
      (∀ i, (P i).IsHermitian ∧ P i * P i = 1) ∧
      K = ∑ i, (lam i : ℂ) • P i ∧
      ∑ i, |lam i| ≤ 1 := by
  let μ : s → ℝ := hK.eigenvalues
  let U : CMatrix s := hK.eigenvectorUnitary
  have heig : ∀ i, |μ i| ≤ 1 := fun i => abs_eigenvalues_le_one K hK hlo hhi i
  have hUU : U * Uᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hK.eigenvectorUnitary.prop
    rwa [Matrix.star_eq_conjTranspose] at this
  have hU'U : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hK.eigenvectorUnitary.prop
    rwa [Matrix.star_eq_conjTranspose] at this
  have hspec : K = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ := by
    rw [hK.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    rfl
  let f : s → Bool → ℝ := fun i b => if b then (1 + μ i) / 2 else (1 - μ i) / 2
  let w : (s → Bool) → ℝ := fun ε => ∏ i, f i (ε i)
  let D : (s → Bool) → CMatrix s := fun ε =>
    Matrix.diagonal (fun i => ((sgnBool (ε i) : ℝ) : ℂ))
  let V : (s → Bool) → CMatrix s := fun ε => U * D ε * Uᴴ
  have hf : ∀ i b, 0 ≤ f i b := by
    intro i b
    obtain ⟨h1, h2⟩ := abs_le.mp (heig i)
    cases b
    · show 0 ≤ (1 - μ i) / 2
      linarith
    · show 0 ≤ (1 + μ i) / 2
      linarith
  have hw : ∀ ε, 0 ≤ w ε := fun ε => Finset.prod_nonneg (fun i _ => hf i (ε i))
  have hfsum : ∀ i, (∑ b : Bool, f i b) = 1 := by
    intro i
    rw [Fintype.sum_bool]
    show (1 + μ i) / 2 + (1 - μ i) / 2 = 1
    ring
  have hw1 : (∑ ε, w ε) = 1 := by
    simp only [w]
    rw [← Fintype.prod_sum, Finset.prod_congr rfl (fun i _ => hfsum i), Finset.prod_const_one]
  have hkey : ∀ i, (∑ ε, w ε * sgnBool (ε i)) = μ i := by
    intro i
    simp only [w]
    rw [sum_prod_mul_apply f sgnBool i]
    have h1 : (∑ b : Bool, f i b * sgnBool b) = μ i := by
      rw [Fintype.sum_bool]
      show (1 + μ i) / 2 * 1 + (1 - μ i) / 2 * -1 = μ i
      ring
    have h2 : (∏ k : {k // k ≠ i}, ∑ b : Bool, f k.1 b) = 1 := by
      rw [Finset.prod_congr rfl (fun k _ => hfsum k.1), Finset.prod_const_one]
    rw [h1, h2, mul_one]
  have hDsum : (∑ ε, (w ε : ℂ) • D ε) = Matrix.diagonal (fun i => (μ i : ℂ)) := by
    ext i k
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik
      simp only [D, Matrix.diagonal_apply_eq]
      have hcast : (∑ x : s → Bool, (w x : ℂ) * ((sgnBool (x i) : ℝ) : ℂ)) =
          ((∑ x : s → Bool, w x * sgnBool (x i) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, hkey i]
    · simp [D, Matrix.diagonal_apply_ne _ hik]
  have hsum : (∑ ε, (w ε : ℂ) • V ε) = K := by
    have hlin : ∀ ε, (w ε : ℂ) • V ε = U * ((w ε : ℂ) • D ε) * Uᴴ := by
      intro ε
      simp only [V]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    simp_rw [hlin]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hDsum, hspec]
  have hDherm : ∀ ε, (D ε)ᴴ = D ε := by
    intro ε
    simp only [D, Matrix.diagonal_conjTranspose, Pi.star_def, Complex.star_def,
      Complex.conj_ofReal]
  have hDD : ∀ ε, D ε * D ε = 1 := by
    intro ε
    simp only [D, Matrix.diagonal_mul_diagonal]
    have h1 : (fun i => ((sgnBool (ε i) : ℝ) : ℂ) * ((sgnBool (ε i) : ℝ) : ℂ)) = fun _ => 1 := by
      ext i
      exact_mod_cast sgnBool_mul_self (ε i)
    rw [h1, Matrix.diagonal_one]
  have hVherm : ∀ ε, (V ε).IsHermitian := by
    intro ε
    change (V ε)ᴴ = V ε
    simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDherm ε]
    rw [Matrix.mul_assoc]
  have hVinv : ∀ ε, V ε * V ε = 1 := by
    intro ε
    have h1 : V ε * V ε = U * (D ε * ((Uᴴ * U) * (D ε * Uᴴ))) := by
      simp only [V, Matrix.mul_assoc]
    rw [h1, hU'U, Matrix.one_mul, ← Matrix.mul_assoc (D ε) (D ε) (Uᴴ), hDD ε, Matrix.one_mul,
      hUU]
  let m := Fintype.card (s → Bool)
  let e : (s → Bool) ≃ Fin m := Fintype.equivFin (s → Bool)
  refine ⟨m, fun k => w (e.symm k), fun k => V (e.symm k), ?_, ?_, ?_⟩
  · intro k
    exact ⟨hVherm (e.symm k), hVinv (e.symm k)⟩
  · dsimp only
    rw [← hsum]
    exact (Equiv.sum_comp e.symm (fun ε => (w ε : ℂ) • V ε)).symm
  · dsimp only
    rw [Equiv.sum_comp e.symm (fun ε => |w ε|)]
    have habs : ∀ ε, |w ε| = w ε := fun ε => abs_of_nonneg (hw ε)
    simp_rw [habs]
    rw [hw1]

/-! ### Building block 3: the Hermitian-part identity -/

private lemma eq_hermPart_add_antiHermPart {s : Type} [Fintype s] [DecidableEq s]
    (U : CMatrix s) : U = hermPart U + Complex.I • antiHermPart U := by
  unfold hermPart antiHermPart
  rw [smul_smul]
  have h : Complex.I * -(Complex.I / 2) = (2 : ℂ)⁻¹ := by
    calc Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
      _ = 1 / 2 := by rw [Complex.I_mul_I]; ring
      _ = (2 : ℂ)⁻¹ := by norm_num
  rw [h, ← smul_add]
  have h2 : U + Uᴴ + (U - Uᴴ) = (2 : ℂ) • U := by rw [two_smul]; abel
  rw [h2, smul_smul]
  have h3 : ((2 : ℂ)⁻¹ * 2) = 1 := by norm_num
  rw [h3, one_smul]

private lemma conjTranspose_eq_hermPart_add {s : Type} [Fintype s] [DecidableEq s]
    (U : CMatrix s) : Uᴴ = hermPart U + (-Complex.I) • antiHermPart U := by
  unfold hermPart antiHermPart
  rw [smul_smul]
  have h : -Complex.I * -(Complex.I / 2) = -(2 : ℂ)⁻¹ := by
    calc -Complex.I * -(Complex.I / 2) = (Complex.I * Complex.I) / 2 := by ring
      _ = -1 / 2 := by rw [Complex.I_mul_I]
      _ = -(2 : ℂ)⁻¹ := by norm_num
  rw [h, neg_smul, ← smul_neg, ← smul_add]
  have h2 : U + Uᴴ + -(U - Uᴴ) = (2 : ℂ) • Uᴴ := by rw [two_smul]; abel
  rw [h2, smul_smul]
  have h3 : ((2 : ℂ)⁻¹ * 2) = 1 := by norm_num
  rw [h3, one_smul]

private lemma conjTranspose_kronecker_sameOrder {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (A : CMatrix a) (B : CMatrix b) :
    (Matrix.kronecker A B)ᴴ = Matrix.kronecker Aᴴ Bᴴ := by
  change (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ
  exact Matrix.conjTranspose_kronecker A B

/-- `½ (U ⊗ V + Uᴴ ⊗ Vᴴ) = Re U ⊗ Re V − Im U ⊗ Im V`, with the factors in this order. -/
private lemma kronecker_hermPart_identity {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (U : CMatrix a) (V : CMatrix b) :
    ((2 : ℂ)⁻¹) • (Matrix.kronecker U V + Matrix.kronecker Uᴴ Vᴴ) =
      Matrix.kronecker (hermPart U) (hermPart V) -
        Matrix.kronecker (antiHermPart U) (antiHermPart V) := by
  set R := hermPart U
  set S := antiHermPart U
  set R' := hermPart V
  set S' := antiHermPart V
  have hU : U = R + Complex.I • S := eq_hermPart_add_antiHermPart U
  have hU' : Uᴴ = R + (-Complex.I) • S := conjTranspose_eq_hermPart_add U
  have hV : V = R' + Complex.I • S' := eq_hermPart_add_antiHermPart V
  have hV' : Vᴴ = R' + (-Complex.I) • S' := conjTranspose_eq_hermPart_add V
  rw [hU', hV', hU, hV]
  simp only [Matrix.kronecker]
  simp only [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker,
    Matrix.kronecker_smul]
  simp only [smul_add, smul_smul, neg_mul_neg, Complex.I_mul_I]
  module

/-- **Building block 3.** The Hermitian-part identity: a Hermitian `H = ∑ j, a_j (U_j ⊗ V_j)` with
real coefficients equals `∑ j, a_j (hermPart U_j ⊗ hermPart V_j − antiHermPart U_j ⊗
antiHermPart V_j)`.  The Kronecker factors are never swapped: every factor `A ⊗ B` has `A` on `a`
and `B` on `b` and lives on `a × b`. -/
theorem hermitianPart_kronecker_identity (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (D : ℕ) (coef : Fin D → ℝ)
    (UA : Fin D → CMatrix a) (UB : Fin D → CMatrix b)
    (H : CMatrix (a × b)) (hH : H = ∑ j, (coef j : ℂ) • Matrix.kronecker (UA j) (UB j))
    (hHerm : H.IsHermitian) :
    H = ∑ j, (coef j : ℂ) • (Matrix.kronecker (hermPart (UA j)) (hermPart (UB j)) -
      Matrix.kronecker (antiHermPart (UA j)) (antiHermPart (UB j))) := by
  have hH2 : Hᴴ = H := hHerm
  have hconj : Hᴴ = ∑ j, (coef j : ℂ) • Matrix.kronecker (UA j)ᴴ (UB j)ᴴ := by
    rw [hH, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.conjTranspose_smul, conjTranspose_kronecker_sameOrder, Complex.star_def,
      Complex.conj_ofReal]
  have hsum : (2 : ℂ) • H = ∑ j, (coef j : ℂ) • (Matrix.kronecker (UA j) (UB j) +
      Matrix.kronecker (UA j)ᴴ (UB j)ᴴ) := by
    calc (2 : ℂ) • H = H + H := two_smul ℂ H
      _ = H + Hᴴ := by rw [hH2]
      _ = (∑ j, (coef j : ℂ) • Matrix.kronecker (UA j) (UB j)) +
            (∑ j, (coef j : ℂ) • Matrix.kronecker (UA j)ᴴ (UB j)ᴴ) :=
          congrArg₂ (· + ·) hH hconj
      _ = ∑ j, (coef j : ℂ) • (Matrix.kronecker (UA j) (UB j) +
            Matrix.kronecker (UA j)ᴴ (UB j)ᴴ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← smul_add]
  have hH3 : H = ((2 : ℂ)⁻¹) • ((2 : ℂ) • H) := by
    rw [smul_smul]
    have h3 : ((2 : ℂ)⁻¹ * 2) = 1 := by norm_num
    rw [h3, one_smul]
  rw [hH3, hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smul_comm, kronecker_hermPart_identity]

/-! ### Building block 4: expansion of a Kronecker product -/

private lemma sum_smul_kronecker {a b ι : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (s : Finset ι) (c : ι → ℂ) (P : ι → CMatrix a) (Q : CMatrix b) :
    Matrix.kronecker (∑ i ∈ s, c i • P i) Q = ∑ i ∈ s, c i • Matrix.kronecker (P i) Q := by
  ext x y
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  simp only [Matrix.kronecker, Matrix.kronecker_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

private lemma kronecker_sum_smul {a b ι : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (s : Finset ι) (d : ι → ℂ) (P : CMatrix a) (Q : ι → CMatrix b) :
    Matrix.kronecker P (∑ j ∈ s, d j • Q j) = ∑ j ∈ s, d j • Matrix.kronecker P (Q j) := by
  ext x y
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  simp only [Matrix.kronecker, Matrix.kronecker_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

/-- **Building block 4.** Expansion of a Kronecker product: the Kronecker product of two real
combinations of Hermitian involutions is the double sum of the Kronecker products of the factors
with the product coefficients, the factors are Hermitian involutions, and the total absolute
coefficient is the product of the two total absolute coefficients. -/
theorem kronecker_involutionExpansion (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (m n : ℕ) (c : Fin m → ℝ) (d : Fin n → ℝ)
    (P : Fin m → CMatrix a) (Q : Fin n → CMatrix b)
    (hP : ∀ i, (P i).IsHermitian ∧ P i * P i = 1)
    (hQ : ∀ j, (Q j).IsHermitian ∧ Q j * Q j = 1) :
    Matrix.kronecker (∑ i, (c i : ℂ) • P i) (∑ j, (d j : ℂ) • Q j) =
        ∑ i, ∑ j, ((c i * d j : ℝ) : ℂ) • Matrix.kronecker (P i) (Q j) ∧
      (∀ i j, (Matrix.kronecker (P i) (Q j)).IsHermitian ∧
        Matrix.kronecker (P i) (Q j) * Matrix.kronecker (P i) (Q j) = 1) ∧
      (∑ i, ∑ j, |c i * d j| = (∑ i, |c i|) * (∑ j, |d j|)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_smul_kronecker]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [kronecker_sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_smul, Complex.ofReal_mul]
  · intro i j
    have hPh : (P i)ᴴ = P i := (hP i).1
    have hQh : (Q j)ᴴ = Q j := (hQ j).1
    refine ⟨?_, ?_⟩
    · change (Matrix.kronecker (P i) (Q j))ᴴ = Matrix.kronecker (P i) (Q j)
      rw [conjTranspose_kronecker_sameOrder, hPh, hQh]
    · simp only [Matrix.kronecker]
      rw [← Matrix.mul_kronecker_mul, (hP i).2, (hQ j).2, Matrix.one_kronecker_one]
  · simp_rw [abs_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]

/-- **Main theorem (step 1 of Lemma `sm:lem:simulation`, involution-expansion half of `hLie`).**
A Hermitian `H = ∑ j, a_j (U_j ⊗ V_j)` with unitary factors is a real combination of Kronecker
products of Hermitian involutions with total absolute coefficient at most `2 ∑ j, |a_j|`.

The proof combines the four building blocks: the Hermitian-part identity of building block 3
rewrites `H`, building block 1 shows that the four families of local factors are Hermitian
contractions, building block 2 expands each of them with total absolute coefficient at most `1`,
and building block 4 expands the Kronecker products.  The index type of the final sum is
`Σ j, (Fin (mA j) × Fin (mB j) ⊕ Fin (mA' j) × Fin (mB' j))`, reindexed by `Fintype.equivFin`. -/
theorem exists_involutionExpansion (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (D : ℕ) (coef : Fin D → ℝ)
    (UA : Fin D → CMatrix a) (UB : Fin D → CMatrix b)
    (hUA : ∀ j, UA j ∈ Matrix.unitaryGroup a ℂ)
    (hUB : ∀ j, UB j ∈ Matrix.unitaryGroup b ℂ)
    (H : CMatrix (a × b)) (hH : H = ∑ j, (coef j : ℂ) • Matrix.kronecker (UA j) (UB j))
    (hHerm : H.IsHermitian) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (A : Fin m → CMatrix a) (B : Fin m → CMatrix b),
      (∀ i, (A i).IsHermitian ∧ A i * A i = 1 ∧ (B i).IsHermitian ∧ B i * B i = 1) ∧
      H = ∑ i, (c i : ℂ) • Matrix.kronecker (A i) (B i) ∧
      ∑ i, |c i| ≤ 2 * ∑ j, |coef j| := by
  have hA : ∀ j, ∃ (n : ℕ) (lam : Fin n → ℝ) (P : Fin n → CMatrix a),
      (∀ i, (P i).IsHermitian ∧ P i * P i = 1) ∧
        hermPart (UA j) = ∑ i, (lam i : ℂ) • P i ∧ ∑ i, |lam i| ≤ 1 := by
    intro j
    obtain ⟨h1, h2, h3, -, -, -⟩ := unitary_hermPart_antiHermPart_contraction a (UA j) (hUA j)
    exact exists_involutionExpansion_of_contraction a (hermPart (UA j)) h1 h2 h3
  have hB : ∀ j, ∃ (n : ℕ) (lam : Fin n → ℝ) (P : Fin n → CMatrix b),
      (∀ i, (P i).IsHermitian ∧ P i * P i = 1) ∧
        hermPart (UB j) = ∑ i, (lam i : ℂ) • P i ∧ ∑ i, |lam i| ≤ 1 := by
    intro j
    obtain ⟨h1, h2, h3, -, -, -⟩ := unitary_hermPart_antiHermPart_contraction b (UB j) (hUB j)
    exact exists_involutionExpansion_of_contraction b (hermPart (UB j)) h1 h2 h3
  have hA' : ∀ j, ∃ (n : ℕ) (lam : Fin n → ℝ) (P : Fin n → CMatrix a),
      (∀ i, (P i).IsHermitian ∧ P i * P i = 1) ∧
        antiHermPart (UA j) = ∑ i, (lam i : ℂ) • P i ∧ ∑ i, |lam i| ≤ 1 := by
    intro j
    obtain ⟨-, -, -, h1, h2, h3⟩ := unitary_hermPart_antiHermPart_contraction a (UA j) (hUA j)
    exact exists_involutionExpansion_of_contraction a (antiHermPart (UA j)) h1 h2 h3
  have hB' : ∀ j, ∃ (n : ℕ) (lam : Fin n → ℝ) (P : Fin n → CMatrix b),
      (∀ i, (P i).IsHermitian ∧ P i * P i = 1) ∧
        antiHermPart (UB j) = ∑ i, (lam i : ℂ) • P i ∧ ∑ i, |lam i| ≤ 1 := by
    intro j
    obtain ⟨-, -, -, h1, h2, h3⟩ := unitary_hermPart_antiHermPart_contraction b (UB j) (hUB j)
    exact exists_involutionExpansion_of_contraction b (antiHermPart (UB j)) h1 h2 h3
  choose mA cA PA hPA hPAeq hPAle using hA
  choose mB cB PB hPB hPBeq hPBle using hB
  choose mA' cA' PA' hPA' hPA'eq hPA'le using hA'
  choose mB' cB' PB' hPB' hPB'eq hPB'le using hB'
  let Fib : Fin D → Type := fun j => Fin (mA j) × Fin (mB j) ⊕ Fin (mA' j) × Fin (mB' j)
  let I := Σ j : Fin D, Fib j
  let Cf : ∀ j, Fib j → ℝ := fun j => Sum.elim
    (fun p => coef j * cA j p.1 * cB j p.2)
    (fun p => -(coef j * cA' j p.1 * cB' j p.2))
  let Af : ∀ j, Fib j → CMatrix a := fun j => Sum.elim
    (fun p => PA j p.1) (fun p => PA' j p.1)
  let Bf : ∀ j, Fib j → CMatrix b := fun j => Sum.elim
    (fun p => PB j p.2) (fun p => PB' j p.2)
  have hHsum : H = ∑ x : I, (Cf x.1 x.2 : ℂ) • Matrix.kronecker (Af x.1 x.2) (Bf x.1 x.2) := by
    rw [hermitianPart_kronecker_identity a b D coef UA UB H hH hHerm, Fintype.sum_sigma]
    dsimp only
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hPAeq j, hPBeq j, hPA'eq j, hPB'eq j]
    obtain ⟨hK1, -, -⟩ := kronecker_involutionExpansion a b (mA j) (mB j) (cA j) (cB j)
      (PA j) (PB j) (hPA j) (hPB j)
    obtain ⟨hK2, -, -⟩ := kronecker_involutionExpansion a b (mA' j) (mB' j) (cA' j) (cB' j)
      (PA' j) (PB' j) (hPA' j) (hPB' j)
    rw [hK1, hK2, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, smul_sub]
    simp_rw [Finset.smul_sum]
    rw [sub_eq_add_neg]
    simp_rw [← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
      dsimp only [Cf, Af, Bf, Sum.elim]
      simp only [smul_smul]
      congr 1
      push_cast
      ring
    · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
      dsimp only [Cf, Af, Bf, Sum.elim]
      rw [← neg_smul, smul_smul]
      congr 1
      push_cast
      ring
  have hInv : ∀ x : I, (Af x.1 x.2).IsHermitian ∧ Af x.1 x.2 * Af x.1 x.2 = 1 ∧
      (Bf x.1 x.2).IsHermitian ∧ Bf x.1 x.2 * Bf x.1 x.2 = 1 := by
    intro x
    obtain ⟨j, y⟩ := x
    rcases y with p | p
    · exact ⟨(hPA j p.1).1, (hPA j p.1).2, (hPB j p.2).1, (hPB j p.2).2⟩
    · exact ⟨(hPA' j p.1).1, (hPA' j p.1).2, (hPB' j p.2).1, (hPB' j p.2).2⟩
  have hBnd : (∑ x : I, |Cf x.1 x.2|) ≤ 2 * ∑ j, |coef j| := by
    rw [Fintype.sum_sigma]
    dsimp only
    have hterm : ∀ j, (∑ x : Fib j, |Cf j x|) ≤ 2 * |coef j| := by
      intro j
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      obtain ⟨-, -, hS1⟩ := kronecker_involutionExpansion a b (mA j) (mB j) (cA j) (cB j)
        (PA j) (PB j) (hPA j) (hPB j)
      obtain ⟨-, -, hS2⟩ := kronecker_involutionExpansion a b (mA' j) (mB' j) (cA' j) (cB' j)
        (PA' j) (PB' j) (hPA' j) (hPB' j)
      have hC1 : ∀ i k, |Cf j (Sum.inl (i, k))| = |coef j| * |cA j i * cB j k| := by
        intro i k
        dsimp only [Cf, Sum.elim]
        rw [mul_assoc, abs_mul]
      have hC2 : ∀ i k, |Cf j (Sum.inr (i, k))| = |coef j| * |cA' j i * cB' j k| := by
        intro i k
        dsimp only [Cf, Sum.elim]
        rw [abs_neg, mul_assoc, abs_mul]
      have h1 : (∑ i, ∑ k, |Cf j (Sum.inl (i, k))|) =
          |coef j| * ((∑ i, |cA j i|) * (∑ k, |cB j k|)) := by
        simp_rw [hC1, ← Finset.mul_sum]
        rw [hS1]
      have h2 : (∑ i, ∑ k, |Cf j (Sum.inr (i, k))|) =
          |coef j| * ((∑ i, |cA' j i|) * (∑ k, |cB' j k|)) := by
        simp_rw [hC2, ← Finset.mul_sum]
        rw [hS2]
      have hle1 : (∑ i, ∑ k, |Cf j (Sum.inl (i, k))|) ≤ |coef j| := by
        rw [h1]
        have hprod : (∑ i, |cA j i|) * (∑ k, |cB j k|) ≤ 1 := by
          calc (∑ i, |cA j i|) * (∑ k, |cB j k|)
              ≤ 1 * (∑ k, |cB j k|) :=
                mul_le_mul_of_nonneg_right (hPAle j) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (hPBle j) (by norm_num)
            _ = 1 := one_mul 1
        calc |coef j| * ((∑ i, |cA j i|) * (∑ k, |cB j k|)) ≤ |coef j| * 1 :=
              mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
          _ = |coef j| := mul_one _
      have hle2 : (∑ i, ∑ k, |Cf j (Sum.inr (i, k))|) ≤ |coef j| := by
        rw [h2]
        have hprod : (∑ i, |cA' j i|) * (∑ k, |cB' j k|) ≤ 1 := by
          calc (∑ i, |cA' j i|) * (∑ k, |cB' j k|)
              ≤ 1 * (∑ k, |cB' j k|) :=
                mul_le_mul_of_nonneg_right (hPA'le j) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (hPB'le j) (by norm_num)
            _ = 1 := one_mul 1
        calc |coef j| * ((∑ i, |cA' j i|) * (∑ k, |cB' j k|)) ≤ |coef j| * 1 :=
              mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
          _ = |coef j| := mul_one _
      calc (∑ i, ∑ k, |Cf j (Sum.inl (i, k))|) + (∑ i, ∑ k, |Cf j (Sum.inr (i, k))|)
          ≤ |coef j| + |coef j| := add_le_add hle1 hle2
        _ = 2 * |coef j| := by ring
    calc (∑ j, ∑ x : Fib j, |Cf j x|) ≤ ∑ j, 2 * |coef j| :=
          Finset.sum_le_sum (fun j _ => hterm j)
      _ = 2 * ∑ j, |coef j| := by rw [Finset.mul_sum]
  let m := Fintype.card I
  let e : I ≃ Fin m := Fintype.equivFin I
  refine ⟨m, fun k => Cf (e.symm k).1 (e.symm k).2, fun k => Af (e.symm k).1 (e.symm k).2,
    fun k => Bf (e.symm k).1 (e.symm k).2, ?_, ?_, ?_⟩
  · intro k
    exact hInv (e.symm k)
  · dsimp only
    rw [hHsum, Equiv.sum_comp e.symm
      (fun x : I => (Cf x.1 x.2 : ℂ) • Matrix.kronecker (Af x.1 x.2) (Bf x.1 x.2))]
  · dsimp only
    rw [Equiv.sum_comp e.symm (fun x : I => |Cf x.1 x.2|)]
    exact hBnd

end

end Decoupling.LOCC
