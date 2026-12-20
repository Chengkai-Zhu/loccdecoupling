import Decoupling.Achievability.ConcentrationPolarPair

/-!
# The polynomial model of the register and the count calculus

Issues #13–#16, step A3, task T2 of the A3–A5 design (revision 3; revision 4
changes no statement of this task).

Contents.

* §1 The conventions of the design: `Word`, `PolyWord`, `rowOf`, `colOf`, the
  entry reader `matEntry` and the auxiliary "row tensor power" matrix
  `rowTensor`, of which `shiftMat`, `letterOp` and `wordProj` are the instances
  used downstream.
* §2 The polynomial model of the register: `polyFun`, `polyToLp`, `polySym`,
  `inner_polyToLp`, `fPoly`, `polyToLp_fPoly`, `shiftMat` and its three
  algebraic identities, `inner_fPoly_shiftMat`, `cyclicPoly` and its five
  lemmas, `finrank_polySym`, `finrank_cyclicPoly_le`, `diagUnitaryGroup`.
* §3 The count calculus on the polynomial space: `letterOp`, `wordProj`,
  `bidegProj`, `countMat` and every identity listed in the design.

Nothing here imports `OccupiedRegister.lean`, `Generator.lean` or
`WeightVectors.lean`; `UnitVec`, `PolarControl`, `regF` and `regE` are absent.

A remark on `matEntry`.  Matrix entries are read through the auxiliary
definition `matEntry A a b = A a b` (`@[simp]`-unfolded to `A a b`).  This is
purely syntactic: `matEntry A a b` and `A a b` are definitionally equal, as the
`*_eq_brief` lemmas below record, but a goal containing `matEntry (M i) a b` is
type-correct at the `implicit` transparency level used by `rw`/`simp`, whereas
a goal containing `M i a b` for `M : Fin n → Mat r` is not (`Matrix` is a
semireducible `def`), and rewriting then fails.
-/

open scoped Matrix.Norms.Frobenius MatrixOrder BigOperators ComplexOrder Matrix
  InnerProductSpace

open Decoupling.Representation MeasureTheory Metric Set QIT

namespace Decoupling.Achievability

noncomputable section

/-! ## §1 Conventions -/

/-- `H^{⊗s}` as a type of words. -/
abbrev Word (r s : ℕ) := Fin s → Fin r

/-- A coefficient vector of the degree-`n` polynomial space: a word of length
`n` in the `r²` entries of a matrix. -/
abbrev PolyWord (r n : ℕ) := Fin n → Fin (r * r)

/-- The row index of the entry `k : Fin (r * r)` of a matrix. -/
def rowOf {r : ℕ} (k : Fin (r * r)) : Fin r := (finProdFinEquiv.symm k).1

/-- The column index of the entry `k : Fin (r * r)` of a matrix. -/
def colOf {r : ℕ} (k : Fin (r * r)) : Fin r := (finProdFinEquiv.symm k).2

@[simp]
theorem rowOf_colOf {r : ℕ} (k : Fin (r * r)) :
    finProdFinEquiv (rowOf k, colOf k) = k :=
  finProdFinEquiv.apply_symm_apply k

@[simp]
theorem rowOf_finProdFinEquiv {r : ℕ} (a b : Fin r) :
    rowOf (finProdFinEquiv (a, b)) = a := by
  simp [rowOf]

@[simp]
theorem colOf_finProdFinEquiv {r : ℕ} (a b : Fin r) :
    colOf (finProdFinEquiv (a, b)) = b := by
  simp [colOf]

@[simp]
theorem matWordEquiv_eq_rowOf_colOf {r : ℕ} (A : Mat r) (k : Fin (r * r)) :
    matWordEquiv r A k = A (rowOf k) (colOf k) := rfl

/-- Two letters are equal as soon as their row and column indices agree. -/
theorem word_ext_at {r n : ℕ} {w w' : PolyWord r n} (j : Fin n)
    (hrow : rowOf (w j) = rowOf (w' j)) (hcol : colOf (w j) = colOf (w' j)) :
    w j = w' j := by
  have h : (rowOf (w j), colOf (w j)) = (rowOf (w' j), colOf (w' j)) := Prod.ext hrow hcol
  have h' := congrArg finProdFinEquiv h
  rwa [rowOf_colOf, rowOf_colOf] at h'

/-- Two words are equal as soon as their row words and their column words
agree. -/
theorem word_ext {r n : ℕ} {w w' : PolyWord r n}
    (hrow : ∀ i, rowOf (w i) = rowOf (w' i)) (hcol : ∀ i, colOf (w i) = colOf (w' i)) :
    w = w' := by
  funext i
  have h : (rowOf (w i), colOf (w i)) = (rowOf (w' i), colOf (w' i)) :=
    Prod.ext (hrow i) (hcol i)
  have h' := congrArg finProdFinEquiv h
  rwa [rowOf_colOf, rowOf_colOf] at h'

/-- Reading an entry of an `r × r` matrix. -/
def matEntry {r : ℕ} (A : Mat r) (a b : Fin r) : ℂ := A a b

@[simp]
theorem matEntry_eq {r : ℕ} (A : Mat r) (a b : Fin r) : matEntry A a b = A a b := rfl

theorem matEntry_add {r : ℕ} (A B : Mat r) (a b : Fin r) :
    matEntry (A + B) a b = matEntry A a b + matEntry B a b := rfl

theorem matEntry_sub {r : ℕ} (A B : Mat r) (a b : Fin r) :
    matEntry (A - B) a b = matEntry A a b - matEntry B a b := rfl

theorem matEntry_smul {r : ℕ} (c : ℂ) (A : Mat r) (a b : Fin r) :
    matEntry (c • A) a b = c * matEntry A a b := rfl

theorem matEntry_one {r : ℕ} (a b : Fin r) :
    matEntry (1 : Mat r) a b = if a = b then 1 else 0 := rfl

theorem matEntry_zero {r : ℕ} (a b : Fin r) : matEntry (0 : Mat r) a b = 0 := rfl

theorem matEntry_mul {r : ℕ} (A B : Mat r) (a b : Fin r) :
    matEntry (A * B) a b = ∑ x : Fin r, matEntry A a x * matEntry B x b := rfl

theorem matEntry_ite {r : ℕ} (c : Prop) [Decidable c] (A B : Mat r) (a b : Fin r) :
    matEntry (if c then A else B) a b = if c then matEntry A a b else matEntry B a b := by
  split_ifs <;> rfl

/-- The row tensor power of a family of `r × r` matrices: the matrix on words
which acts on the row index of each letter by `M i` and leaves the column index
alone.  `shiftMat`, `letterOp` and `wordProj` are instances of it. -/
def rowTensor (r n : ℕ) (M : Fin n → Mat r) : CMatrix (PolyWord r n) :=
  Matrix.of fun w w' =>
    if ∀ i, colOf (w i) = colOf (w' i) then
      ∏ i, matEntry (M i) (rowOf (w i)) (rowOf (w' i))
    else 0

@[simp]
theorem rowTensor_apply (r n : ℕ) (M : Fin n → Mat r) (w w' : PolyWord r n) :
    rowTensor r n M w w' =
      if ∀ i, colOf (w i) = colOf (w' i) then
        ∏ i, matEntry (M i) (rowOf (w i)) (rowOf (w' i))
      else 0 := rfl

/-- Summing over the words with a prescribed column word is summing over the
row words. -/
theorem sum_colword {r n : ℕ} (c : Fin n → Fin r) (F : PolyWord r n → ℂ) :
    (∑ w ∈ Finset.univ.filter (fun w : PolyWord r n => ∀ i, colOf (w i) = c i), F w) =
      ∑ a : Fin n → Fin r, F (fun i => finProdFinEquiv (a i, c i)) := by
  symm
  refine Finset.sum_bij (fun a _ => fun i => finProdFinEquiv (a i, c i)) ?_ ?_ ?_ ?_
  · intro a _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    simp [colOf]
  · intro a₁ _ a₂ _ h
    funext i
    exact congrArg Prod.fst (finProdFinEquiv.injective (congrFun h i))
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨fun i => rowOf (w i), Finset.mem_univ _, ?_⟩
    funext i
    rw [← hw i]
    exact rowOf_colOf (w i)
  · intro a _
    rfl

/-- The product of two row tensor powers is the row tensor power of the
products. -/
theorem rowTensor_mul (r n : ℕ) (M N : Fin n → Mat r) :
    rowTensor r n M * rowTensor r n N = rowTensor r n (fun i => M i * N i) := by
  ext w w'
  simp only [Matrix.mul_apply, rowTensor_apply]
  by_cases h : ∀ i, colOf (w i) = colOf (w' i)
  · rw [ite_eq_left h]
    have hterm : ∀ u : PolyWord r n,
        (if ∀ i, colOf (w i) = colOf (u i) then
            ∏ i, matEntry (M i) (rowOf (w i)) (rowOf (u i)) else 0) *
          (if ∀ i, colOf (u i) = colOf (w' i) then
            ∏ i, matEntry (N i) (rowOf (u i)) (rowOf (w' i)) else 0) =
        if ∀ i, colOf (w i) = colOf (u i) then
          (∏ i, matEntry (M i) (rowOf (w i)) (rowOf (u i))) *
            (∏ i, matEntry (N i) (rowOf (u i)) (rowOf (w' i)))
        else 0 := by
      intro u
      by_cases hu : ∀ i, colOf (w i) = colOf (u i)
      · have hu' : ∀ i, colOf (u i) = colOf (w' i) := fun i => (hu i).symm.trans (h i)
        rw [ite_eq_left hu, ite_eq_left hu', ite_eq_left hu]
      · rw [ite_eq_right hu, ite_eq_right hu, zero_mul]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hfilter :
        Finset.univ.filter (fun u : PolyWord r n => ∀ i, colOf (w i) = colOf (u i)) =
          Finset.univ.filter (fun u : PolyWord r n => ∀ i, colOf (u i) = colOf (w i)) := by
      refine Finset.filter_congr fun u _ => ⟨fun hu i => (hu i).symm, fun hu i => (hu i).symm⟩
    rw [hfilter, sum_colword (fun i => colOf (w i))]
    dsimp only
    simp only [rowOf_finProdFinEquiv]
    have hprod :
        (∑ a : Fin n → Fin r,
          (∏ i, matEntry (M i) (rowOf (w i)) (a i)) *
            (∏ i, matEntry (N i) (a i) (rowOf (w' i)))) =
        ∏ i, ∑ x : Fin r, matEntry (M i) (rowOf (w i)) x * matEntry (N i) x (rowOf (w' i)) := by
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun (i : Fin n) (x : Fin r) =>
        matEntry (M i) (rowOf (w i)) x * matEntry (N i) x (rowOf (w' i)))).symm
    rw [hprod]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (matEntry_mul (M i) (N i) (rowOf (w i)) (rowOf (w' i))).symm
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : ∀ i, colOf (w i) = colOf (u i)
    · have hu' : ¬ ∀ i, colOf (u i) = colOf (w' i) := by
        intro hh
        exact h fun i => (hu i).trans (hh i)
      rw [ite_eq_left hu, ite_eq_right hu', mul_zero]
    · rw [ite_eq_right hu, zero_mul]

/-- The row tensor power of the identity family is the identity matrix. -/
theorem rowTensor_one (r n : ℕ) : rowTensor r n (fun _ => (1 : Mat r)) = 1 := by
  ext w w'
  simp only [rowTensor_apply, Matrix.one_apply]
  by_cases h : ∀ i, colOf (w i) = colOf (w' i)
  · rw [ite_eq_left h]
    have hprod : (∏ i, matEntry (1 : Mat r) (rowOf (w i)) (rowOf (w' i))) =
        if ∀ i, rowOf (w i) = rowOf (w' i) then 1 else 0 := by
      simp only [matEntry_one, Finset.prod_boole, Finset.mem_univ, true_implies]
    rw [hprod]
    by_cases hrow : ∀ i, rowOf (w i) = rowOf (w' i)
    · rw [ite_eq_left hrow, ite_eq_left]
      exact word_ext hrow h
    · rw [ite_eq_right hrow, ite_eq_right]
      intro hw
      exact hrow fun i => congrArg rowOf (congrFun hw i)
  · rw [ite_eq_right h, ite_eq_right]
    intro hw
    exact h fun i => congrArg colOf (congrFun hw i)

/-- The membership sum over all subsets of a finite index type. -/
theorem sum_finset_prod_membership {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F G : ι → ℂ) :
    (∑ S : Finset ι, ∏ j, (if j ∈ S then F j else G j)) = ∏ j, (F j + G j) := by
  let e : (ι → Bool) ≃ Finset ι :=
    { toFun := fun b => Finset.univ.filter (fun j => b j = true)
      invFun := fun S j => decide (j ∈ S)
      left_inv := fun b => by ext j; simp
      right_inv := fun S => by ext j; simp }
  have h1 : (∑ S : Finset ι, ∏ j, (if j ∈ S then F j else G j)) =
      ∑ b : ι → Bool, ∏ j, (if b j = true then F j else G j) :=
    (Fintype.sum_equiv e (fun b : ι → Bool => ∏ j, (if b j = true then F j else G j))
      (fun S : Finset ι => ∏ j, (if j ∈ S then F j else G j)) (fun b => by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [e])).symm
  rw [h1]
  have h2 : (∑ b : ι → Bool, ∏ j, (if b j = true then F j else G j)) =
      ∏ j, ∑ x : Bool, (if x = true then F j else G j) :=
    (Fintype.prod_sum (fun (j : ι) (x : Bool) => if x = true then F j else G j)).symm
  rw [h2]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

/-- Summing the row tensor powers of all `S`-membership families gives the row
tensor power of the sum family. -/
theorem sum_rowTensor_membership (r n : ℕ) (f g : Fin n → Mat r) :
    (∑ S : Finset (Fin n), rowTensor r n (fun j => if j ∈ S then f j else g j)) =
      rowTensor r n (fun j => f j + g j) := by
  ext w w'
  simp only [Matrix.sum_apply, rowTensor_apply]
  by_cases h : ∀ i, colOf (w i) = colOf (w' i)
  · rw [ite_eq_left h]
    have hcongr :
        (∑ S : Finset (Fin n),
          if ∀ i, colOf (w i) = colOf (w' i) then
            ∏ i, matEntry (if i ∈ S then f i else g i) (rowOf (w i)) (rowOf (w' i))
          else 0) =
        ∑ S : Finset (Fin n),
          ∏ i, (if i ∈ S then matEntry (f i) (rowOf (w i)) (rowOf (w' i))
            else matEntry (g i) (rowOf (w i)) (rowOf (w' i))) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [ite_eq_left h]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact matEntry_ite (i ∈ S) (f i) (g i) (rowOf (w i)) (rowOf (w' i))
    rw [hcongr, sum_finset_prod_membership]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (matEntry_add (f i) (g i) (rowOf (w i)) (rowOf (w' i))).symm
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [ite_eq_right h]

/-! ## §2 The polynomial model of the register -/

/-- Evaluation of a coefficient vector as a function on the matrix sphere:
`c ↦ Σ_w c w · ∏_i star(A_{w i})`. -/
def polyFun (r n : ℕ) (c : PolyWord r n → ℂ) (A : MatSphere r) : ℂ :=
  ∑ w, c w * ∏ i, star (matWordEquiv r A.1 (w i))

theorem continuous_polyFun (r n : ℕ) (c : PolyWord r n → ℂ) : Continuous (polyFun r n c) := by
  unfold polyFun
  refine continuous_finsetSum _ fun w _ => continuous_const.mul ?_
  refine continuous_finsetProd _ fun i _ => ?_
  exact ((continuous_apply (w i)).comp
    ((continuous_matWordEquiv r).comp continuous_subtype_val)).star

theorem memLp_polyFun (r n : ℕ) (c : PolyWord r n → ℂ) :
    MemLp (polyFun r n c) 2 (sphereMeasure r) := by
  have : CompactSpace (MatSphere r) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Mat r) 1)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_polyFun r n c).continuousOn
  exact MemLp.of_bound (continuous_polyFun r n c).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun A => hC A (mem_univ A))

theorem polyFun_add (r n : ℕ) (c d : PolyWord r n → ℂ) (A : MatSphere r) :
    polyFun r n (c + d) A = polyFun r n c A + polyFun r n d A := by
  simp only [polyFun, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem polyFun_smul (r n : ℕ) (z : ℂ) (c : PolyWord r n → ℂ) (A : MatSphere r) :
    polyFun r n (z • c) A = z * polyFun r n c A := by
  simp only [polyFun, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The finite-to-infinite identification: coefficient vectors to `L²` classes. -/
def polyToLp (r n : ℕ) : (PolyWord r n → ℂ) →ₗ[ℂ] Register r where
  toFun c := (memLp_polyFun r n c).toLp (polyFun r n c)
  map_add' c d := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_polyFun r n (c + d)),
      MemLp.coeFn_toLp (memLp_polyFun r n c), MemLp.coeFn_toLp (memLp_polyFun r n d),
      Lp.coeFn_add ((memLp_polyFun r n c).toLp (polyFun r n c))
        ((memLp_polyFun r n d).toLp (polyFun r n d))] with A h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3, polyFun_add]
  map_smul' z c := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_polyFun r n (z • c)),
      MemLp.coeFn_toLp (memLp_polyFun r n c),
      Lp.coeFn_smul z ((memLp_polyFun r n c).toLp (polyFun r n c))] with A h1 h2 h3
    rw [h1]
    simp only [RingHom.id_apply]
    rw [h3]
    simp only [Pi.smul_apply, h2, polyFun_smul, smul_eq_mul]

/-- Symmetric coefficient vectors: the range of the symmetric projector. -/
def polySym (r n : ℕ) : Submodule ℂ (PolyWord r n → ℂ) :=
  LinearMap.range (Matrix.mulVecLin (wordSymmetricProjector (r * r) n))

theorem polySym_eq_wordSymmetricSubspace (r n : ℕ) :
    polySym r n = wordSymmetricSubspace (r * r) n := rfl

theorem polySym_mem_iff {r n : ℕ} {c : PolyWord r n → ℂ} :
    c ∈ polySym r n ↔ wordSymmetricProjector (r * r) n *ᵥ c = c :=
  mem_wordSymmetricSubspace_iff

private lemma symDim_pos' (r n : ℕ) (hr : 0 < r) : 0 < symDim r n := by
  unfold symDim
  apply Nat.choose_pos
  have : 0 < r * r := Nat.mul_pos hr hr
  omega

/-- The `L²` inner product on the polynomial space is the finite Gram form
`(symDim r n)⁻¹ · P_sym`: Eq. `sm:eq:sym` read as a matrix identity. -/
theorem inner_polyToLp (r n : ℕ) (hr : 0 < r) (c d : PolyWord r n → ℂ) :
    ⟪polyToLp r n c, polyToLp r n d⟫_ℂ =
      (symDim r n : ℂ)⁻¹ * star c ⬝ᵥ (wordSymmetricProjector (r * r) n *ᵥ d) := by
  rw [L2.inner_def]
  have hc : (polyToLp r n c : MatSphere r → ℂ) =ᵐ[sphereMeasure r] polyFun r n c :=
    MemLp.coeFn_toLp (memLp_polyFun r n c)
  have hd : (polyToLp r n d : MatSphere r → ℂ) =ᵐ[sphereMeasure r] polyFun r n d :=
    MemLp.coeFn_toLp (memLp_polyFun r n d)
  have hinner : (fun A : MatSphere r => ⟪polyToLp r n c A, polyToLp r n d A⟫_ℂ) =ᵐ[sphereMeasure r]
      (fun A => ∑ w, ∑ w', (star (c w) * d w') *
        ∏ i, matWordEquiv r A.1 (w i) * star (matWordEquiv r A.1 (w' i))) := by
    filter_upwards [hc, hd] with A hA hB
    rw [hA, hB]
    calc
      ⟪polyFun r n c A, polyFun r n d A⟫_ℂ
        = polyFun r n d A * (starRingEnd ℂ) (polyFun r n c A) := RCLike.inner_apply _ _
      _ = (∑ w' : PolyWord r n, d w' * ∏ i, star (matWordEquiv r A.1 (w' i))) *
            (∑ w : PolyWord r n, (starRingEnd ℂ) (c w) * ∏ i, matWordEquiv r A.1 (w i)) := by
          congr 1
          unfold polyFun
          rw [map_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [map_mul, map_prod]
          refine congrArg ((starRingEnd ℂ) (c w) * ·)
            (Finset.prod_congr rfl fun i _ => star_star _)
      _ = ∑ w : PolyWord r n, ∑ w' : PolyWord r n, ((starRingEnd ℂ) (c w) * d w') *
            ∏ i, matWordEquiv r A.1 (w i) * star (matWordEquiv r A.1 (w' i)) := by
          rw [Finset.sum_mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
          rw [Finset.prod_mul_distrib]
          ring
      _ = ∑ w : PolyWord r n, ∑ w' : PolyWord r n, (star (c w) * d w') *
            ∏ i, matWordEquiv r A.1 (w i) * star (matWordEquiv r A.1 (w' i)) := rfl
  have hint0 (w w' : PolyWord r n) : Integrable (fun A : MatSphere r =>
      ∏ i, matWordEquiv r A.1 (w i) * star (matWordEquiv r A.1 (w' i))) (sphereMeasure r) :=
    integrable_of_continuous
      (continuous_tensorPowerProjector_entry r n (continuous_matWordEquiv r) w w')
  have hint : (∫ A : MatSphere r, ∑ w, ∑ w', (star (c w) * d w') *
        ∏ i, matWordEquiv r A.1 (w i) * star (matWordEquiv r A.1 (w' i)) ∂sphereMeasure r) =
      ∑ w, ∑ w', (star (c w) * d w') *
        ((symDim r n : ℂ)⁻¹ * wordSymmetricProjector (r * r) n w w') := by
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun w' _ => ?_
        rw [integral_const_mul, integral_tensorPowerProjector_apply r n hr w w']
      · intro w' _
        exact (hint0 w w').const_mul _
    · intro w _
      exact integrable_finsetSum Finset.univ fun w' _ => (hint0 w w').const_mul _
  rw [integral_congr_ae hinner, hint]
  have hsum (w : PolyWord r n) :
      (∑ w' : PolyWord r n, star (c w) * d w' *
          ((symDim r n : ℂ)⁻¹ * wordSymmetricProjector (r * r) n w w')) =
        (symDim r n : ℂ)⁻¹ * (star (c w) *
          ∑ w' : PolyWord r n, wordSymmetricProjector (r * r) n w w' * d w') := by
    calc
      (∑ w' : PolyWord r n, star (c w) * d w' *
          ((symDim r n : ℂ)⁻¹ * wordSymmetricProjector (r * r) n w w'))
        = ∑ w' : PolyWord r n, (symDim r n : ℂ)⁻¹ *
            (star (c w) * (wordSymmetricProjector (r * r) n w w' * d w')) :=
          Finset.sum_congr rfl fun w' _ => by ring
      _ = (symDim r n : ℂ)⁻¹ * ∑ w' : PolyWord r n,
            (star (c w) * (wordSymmetricProjector (r * r) n w w' * d w')) :=
          (Finset.mul_sum _ _ _).symm
      _ = (symDim r n : ℂ)⁻¹ * (star (c w) *
            ∑ w' : PolyWord r n, wordSymmetricProjector (r * r) n w w' * d w') := by
          congr 1
          exact (Finset.mul_sum _ _ _).symm
  calc
    (∑ w : PolyWord r n, ∑ w' : PolyWord r n,
        star (c w) * d w' * ((symDim r n : ℂ)⁻¹ * wordSymmetricProjector (r * r) n w w'))
      = ∑ w : PolyWord r n, (symDim r n : ℂ)⁻¹ * (star (c w) *
          ∑ w' : PolyWord r n, wordSymmetricProjector (r * r) n w w' * d w') :=
        Finset.sum_congr rfl fun w _ => hsum w
    _ = (symDim r n : ℂ)⁻¹ * ∑ w : PolyWord r n, star (c w) *
          ∑ w' : PolyWord r n, wordSymmetricProjector (r * r) n w w' * d w' :=
        (Finset.mul_sum _ _ _).symm
    _ = (symDim r n : ℂ)⁻¹ * star c ⬝ᵥ (wordSymmetricProjector (r * r) n *ᵥ d) := rfl

/-- The register vector in coordinates: `f = √(symDim r n) · D^{⊗n}`. -/
def fPoly (r n : ℕ) (D : Mat r) : PolyWord r n → ℂ :=
  fun w => (Real.sqrt (symDim r n) : ℂ) * ∏ i, matWordEquiv r D (w i)

private lemma trace_conjTranspose_mul_eq_sum_words (r : ℕ) (A B : Mat r) :
    (Aᴴ * B).trace = ∑ k, star (matWordEquiv r A k) * matWordEquiv r B k := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  calc
    (∑ i, ∑ j, star (A j i) * B j i) = ∑ j, ∑ i, star (A j i) * B j i := Finset.sum_comm
    _ = ∑ p : Fin r × Fin r, star (A p.1 p.2) * B p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : Fin r × Fin r => star (A p.1 p.2) * B p.1 p.2)).symm
    _ = ∑ k, star (matWordEquiv r A k) * matWordEquiv r B k := by
      symm
      exact Fintype.sum_equiv finProdFinEquiv.symm
        (fun k => star (matWordEquiv r A k) * matWordEquiv r B k)
        (fun p : Fin r × Fin r => star (A p.1 p.2) * B p.1 p.2) (fun _ => rfl)

theorem polyFun_fPoly (r n : ℕ) (D : Mat r) (A : MatSphere r) :
    polyFun r n (fPoly r n D) A = (Real.sqrt (symDim r n) : ℂ) * ((A.1)ᴴ * D).trace ^ n := by
  unfold polyFun fPoly
  have h : (∑ w : PolyWord r n, ((Real.sqrt (symDim r n) : ℂ) * ∏ i, matWordEquiv r D (w i)) *
      ∏ i, star (matWordEquiv r A.1 (w i))) =
      (Real.sqrt (symDim r n) : ℂ) * ∑ w : PolyWord r n, ∏ i,
        (matWordEquiv r D (w i) * star (matWordEquiv r A.1 (w i))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [h]
  congr 1
  rw [(Fintype.prod_sum (fun (_ : Fin n) (k : Fin (r * r)) =>
    matWordEquiv r D k * star (matWordEquiv r A.1 k))).symm]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    trace_conjTranspose_mul_eq_sum_words]
  congr 1
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem polyToLp_fPoly (r n : ℕ) (D : Mat r) :
    polyToLp r n (fPoly r n D) = regVec r n D := by
  apply Lp.ext
  have h1 : (polyToLp r n (fPoly r n D) : MatSphere r → ℂ) =ᵐ[sphereMeasure r]
      polyFun r n (fPoly r n D) := MemLp.coeFn_toLp (memLp_polyFun r n (fPoly r n D))
  have h2 : regVec r n D =ᵐ[sphereMeasure r]
      fun A : MatSphere r => (Real.sqrt (symDim r n) : ℂ) * ((A.1)ᴴ * D).trace ^ n := by
    unfold regVec
    exact (MemLp.coeFn_toLp _).trans (Filter.Eventually.of_forall fun _ => rfl)
  filter_upwards [h1, h2] with A hA hB
  rw [hA, hB]
  exact polyFun_fPoly r n D A

/-! ### The collective shift in coordinates -/

/-- The collective shift in coordinates: the `n`-fold tensor power of `M ↦ V·M`
on `Mat r` (it acts on the row index of each letter and leaves the column
alone). -/
def shiftMat (r n : ℕ) (V : Matrix.unitaryGroup (Fin r) ℂ) : CMatrix (PolyWord r n) :=
  Matrix.of fun w w' =>
    if ∀ i, colOf (w i) = colOf (w' i) then
      ∏ i, matEntry (V : Mat r) (rowOf (w i)) (rowOf (w' i))
    else 0

/-- `shiftMat` in the form of the design. -/
theorem shiftMat_eq_brief (r n : ℕ) (V : Matrix.unitaryGroup (Fin r) ℂ) (w w' : PolyWord r n) :
    shiftMat r n V w w' =
      if ∀ i, colOf (w i) = colOf (w' i) then
        ∏ i, (V : Mat r) (rowOf (w i)) (rowOf (w' i))
      else 0 := rfl

theorem shiftMat_eq_rowTensor (r n : ℕ) (V : Matrix.unitaryGroup (Fin r) ℂ) :
    shiftMat r n V = rowTensor r n (fun _ => (V : Mat r)) := by
  ext w w'
  rfl

theorem shiftMat_mul (r n : ℕ) (V W : Matrix.unitaryGroup (Fin r) ℂ) :
    shiftMat r n (V * W) = shiftMat r n V * shiftMat r n W := by
  rw [shiftMat_eq_rowTensor, shiftMat_eq_rowTensor, shiftMat_eq_rowTensor, rowTensor_mul]
  congr 1

theorem shiftMat_one (r n : ℕ) : shiftMat r n 1 = 1 := by
  rw [shiftMat_eq_rowTensor]
  have h : ((1 : Matrix.unitaryGroup (Fin r) ℂ) : Mat r) = 1 := Matrix.UnitaryGroup.one_val
  rw [h]
  exact rowTensor_one r n

theorem phaseUnitary_val {r : ℕ} (z : ℂ) (hz : ‖z‖ = 1) :
    (phaseUnitary (r := r) z hz : Mat r) = z • 1 := rfl

theorem shiftMat_scalar (r n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    shiftMat r n (phaseUnitary z hz) = z ^ n • 1 := by
  rw [shiftMat_eq_rowTensor, phaseUnitary_val]
  ext w w'
  simp only [rowTensor_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : ∀ i, colOf (w i) = colOf (w' i)
  · rw [ite_eq_left h]
    have hprod : (∏ i, matEntry (z • (1 : Mat r)) (rowOf (w i)) (rowOf (w' i))) =
        z ^ n * if ∀ i, rowOf (w i) = rowOf (w' i) then 1 else 0 := by
      have h1 : (∏ i, matEntry (z • (1 : Mat r)) (rowOf (w i)) (rowOf (w' i))) =
          ∏ i, (z * if rowOf (w i) = rowOf (w' i) then (1 : ℂ) else 0) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [matEntry_smul, matEntry_one]
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_boole]
      simp only [Finset.mem_univ, true_implies]
    rw [hprod]
    by_cases hrow : ∀ i, rowOf (w i) = rowOf (w' i)
    · rw [ite_eq_left hrow, ite_eq_left (word_ext hrow h), mul_one]
    · have hne : w ≠ w' := fun hw => hrow fun i => congrArg rowOf (congrFun hw i)
      rw [ite_eq_right hrow, ite_eq_right hne, mul_zero]
  · have hne : w ≠ w' := fun hw => h fun i => congrArg colOf (congrFun hw i)
    rw [ite_eq_right h, ite_eq_right hne, mul_zero]

/-! ### The shift on the register, in coordinates -/

theorem matEntry_matWordEquiv {r : ℕ} (A : Mat r) (k : Fin (r * r)) :
    matWordEquiv r A k = matEntry A (rowOf k) (colOf k) := rfl

theorem matEntry_finProdFinEquiv {r : ℕ} (A : Mat r) (a b : Fin r) :
    matWordEquiv r A (finProdFinEquiv (a, b)) = matEntry A a b := by
  rw [matEntry_matWordEquiv, rowOf_finProdFinEquiv, colOf_finProdFinEquiv]

/-- Summing `rowTensor M w w'` against the conjugate word vector of `A` over all
words `w` is the product of the row-wise matrix-vector products. -/
theorem sum_rowTensor_mul_wordStar (r n : ℕ) (M : Fin n → Mat r) (A : MatSphere r)
    (w' : PolyWord r n) :
    (∑ w : PolyWord r n, rowTensor r n M w w' * ∏ i, star (matWordEquiv r A.1 (w i))) =
      ∏ i, ∑ x : Fin r, matEntry (M i) x (rowOf (w' i)) *
        star (matWordEquiv r A.1 (finProdFinEquiv (x, colOf (w' i)))) := by
  have hterm : ∀ w : PolyWord r n,
      rowTensor r n M w w' * ∏ i, star (matWordEquiv r A.1 (w i)) =
        if ∀ i, colOf (w i) = colOf (w' i) then
          ∏ i, matEntry (M i) (rowOf (w i)) (rowOf (w' i)) * star (matWordEquiv r A.1 (w i))
        else 0 := by
    intro w
    simp only [rowTensor_apply]
    by_cases hw : ∀ i, colOf (w i) = colOf (w' i)
    · rw [ite_eq_left hw, ite_eq_left hw, Finset.prod_mul_distrib]
    · rw [ite_eq_right hw, ite_eq_right hw, zero_mul]
  simp_rw [hterm]
  rw [← Finset.sum_filter, sum_colword (fun i => colOf (w' i))]
  dsimp only
  simp only [rowOf_finProdFinEquiv]
  exact (Fintype.prod_sum (fun (i : Fin n) (x : Fin r) =>
    matEntry (M i) x (rowOf (w' i)) *
      star (matWordEquiv r A.1 (finProdFinEquiv (x, colOf (w' i)))))).symm

theorem sum_shiftMat_mul_wordStar (r n : ℕ) (V : Matrix.unitaryGroup (Fin r) ℂ)
    (A : MatSphere r) (w' : PolyWord r n) :
    (∑ w : PolyWord r n, shiftMat r n V w w' * ∏ i, star (matWordEquiv r A.1 (w i))) =
      ∏ i, ∑ x : Fin r, matEntry (V : Mat r) x (rowOf (w' i)) *
        star (matWordEquiv r A.1 (finProdFinEquiv (x, colOf (w' i)))) := by
  have h := sum_rowTensor_mul_wordStar r n (fun _ => (V : Mat r)) A w'
  rwa [← shiftMat_eq_rowTensor] at h

theorem matEntry_unitary_mul_apply {r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ) (A : Mat r)
    (k : Fin (r * r)) :
    (∑ x : Fin r, matEntry (U : Mat r) x (rowOf k) *
        star (matWordEquiv r A (finProdFinEquiv (x, colOf k)))) =
      star (matWordEquiv r ((U⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) * A) k) := by
  calc
    (∑ x : Fin r, matEntry (U : Mat r) x (rowOf k) *
        star (matWordEquiv r A (finProdFinEquiv (x, colOf k))))
      = ∑ x : Fin r, star (star (matEntry (U : Mat r) x (rowOf k)) * matEntry A x (colOf k)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [matEntry_finProdFinEquiv, star_mul', star_star]
    _ = star (∑ x : Fin r, star (matEntry (U : Mat r) x (rowOf k)) * matEntry A x (colOf k)) :=
        (star_sum _ _).symm
    _ = star (matWordEquiv r ((U⁻¹ : Matrix.unitaryGroup (Fin r) ℂ) * A) k) := by
        rw [matEntry_matWordEquiv, Matrix.UnitaryGroup.inv_val]
        rfl

theorem polyFun_shiftMat (r n : ℕ) (V : Matrix.unitaryGroup (Fin r) ℂ)
    (c : PolyWord r n → ℂ) (A : MatSphere r) :
    polyFun r n (shiftMat r n V *ᵥ c) A = polyFun r n c (mulLeft r V⁻¹ A) := by
  unfold polyFun
  calc
    (∑ w : PolyWord r n, (shiftMat r n V *ᵥ c) w * ∏ i, star (matWordEquiv r A.1 (w i)))
      = ∑ w : PolyWord r n, (∑ w' : PolyWord r n, shiftMat r n V w w' * c w') *
          ∏ i, star (matWordEquiv r A.1 (w i)) := rfl
    _ = ∑ w : PolyWord r n, ∑ w' : PolyWord r n,
          (shiftMat r n V w w' * c w') * ∏ i, star (matWordEquiv r A.1 (w i)) :=
        Finset.sum_congr rfl fun w _ => Finset.sum_mul _ _ _
    _ = ∑ w' : PolyWord r n, ∑ w : PolyWord r n,
          (shiftMat r n V w w' * c w') * ∏ i, star (matWordEquiv r A.1 (w i)) := Finset.sum_comm
    _ = ∑ w' : PolyWord r n, c w' * ∑ w : PolyWord r n,
          shiftMat r n V w w' * ∏ i, star (matWordEquiv r A.1 (w i)) := by
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
    _ = ∑ w' : PolyWord r n, c w' *
          ∏ i, star (matWordEquiv r (mulLeft r V⁻¹ A).1 (w' i)) := by
        refine Finset.sum_congr rfl fun w' _ => ?_
        congr 1
        rw [sum_shiftMat_mul_wordStar]
        refine Finset.prod_congr rfl fun i _ => ?_
        exact matEntry_unitary_mul_apply V A.1 (w' i)

theorem polyToLp_shiftMat (r n : ℕ) (V : Matrix.unitaryGroup (Fin r) ℂ) (c : PolyWord r n → ℂ) :
    polyToLp r n (shiftMat r n V *ᵥ c) = regShift r V (polyToLp r n c) := by
  apply Lp.ext
  have h1 : (polyToLp r n (shiftMat r n V *ᵥ c) : MatSphere r → ℂ) =ᵐ[sphereMeasure r]
      polyFun r n (shiftMat r n V *ᵥ c) :=
    MemLp.coeFn_toLp (memLp_polyFun r n (shiftMat r n V *ᵥ c))
  have h2 : regShift r V (polyToLp r n c) =ᵐ[sphereMeasure r]
      (polyToLp r n c) ∘ mulLeft r V⁻¹ :=
    Lp.coeFn_compMeasurePreserving (polyToLp r n c) (measurePreserving_mulLeft r V⁻¹)
  have h3 : (polyToLp r n c : MatSphere r → ℂ) ∘ mulLeft r V⁻¹ =ᵐ[sphereMeasure r]
      polyFun r n c ∘ mulLeft r V⁻¹ :=
    (measurePreserving_mulLeft r V⁻¹).quasiMeasurePreserving.ae_eq_comp
      (MemLp.coeFn_toLp (memLp_polyFun r n c))
  filter_upwards [h1, h2, h3] with A hA hB hC
  rw [hA, hB]
  rw [hC]
  exact polyFun_shiftMat r n V c A

/-- Eq. `sm:eq:char` as a finite matrix identity: no integral, no `L²`. -/
theorem inner_fPoly_shiftMat (r n : ℕ) (hr : 0 < r) (D : Mat r) (hD : D.IsHermitian)
    (V : Matrix.unitaryGroup (Fin r) ℂ) :
    star (fPoly r n D) ⬝ᵥ
        (wordSymmetricProjector (r * r) n *ᵥ (shiftMat r n V *ᵥ fPoly r n D)) =
      (symDim r n : ℂ) * ((D * D * (V : Mat r)).trace) ^ n := by
  have h := inner_polyToLp r n hr (fPoly r n D) (shiftMat r n V *ᵥ fPoly r n D)
  rw [polyToLp_fPoly] at h
  rw [polyToLp_shiftMat] at h
  rw [polyToLp_fPoly] at h
  rw [inner_regVec_regShift r n hr D hD V] at h
  have hc : (symDim r n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (symDim_pos' r n hr))
  calc
    star (fPoly r n D) ⬝ᵥ
        (wordSymmetricProjector (r * r) n *ᵥ (shiftMat r n V *ᵥ fPoly r n D))
      = (symDim r n : ℂ) * ((symDim r n : ℂ)⁻¹ * star (fPoly r n D) ⬝ᵥ
          (wordSymmetricProjector (r * r) n *ᵥ (shiftMat r n V *ᵥ fPoly r n D))) := by
        rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    _ = (symDim r n : ℂ) * ((D * D * (V : Mat r)).trace) ^ n := by rw [h]

/-! ### Permutations of the letters -/

theorem permMatrix_mulVec_comp (r n : ℕ) (σ : Equiv.Perm (Fin n)) (c : PolyWord r n → ℂ)
    (w : PolyWord r n) :
    (permMatrix (α := Fin (r * r)) n σ *ᵥ c) w = c (fun i => w (σ i)) := by
  rw [permMatrix_mulVec, permActionLinearMap_apply]
  rfl

/-- Conjugating a row tensor power by a permutation of the letters permutes the
family. -/
theorem rowTensor_perm (r n : ℕ) (M : Fin n → Mat r) (σ : Equiv.Perm (Fin n))
    (w w' : PolyWord r n) :
    rowTensor r n M (fun i => w (σ i)) (fun i => w' (σ i)) =
      rowTensor r n (fun j => M (σ.symm j)) w w' := by
  simp only [rowTensor_apply]
  by_cases h : ∀ i, colOf (w i) = colOf (w' i)
  · have hσ : ∀ i, colOf (w (σ i)) = colOf (w' (σ i)) := fun i => h (σ i)
    rw [ite_eq_left hσ, ite_eq_left h]
    have hfun : (fun i => matEntry (M i) (rowOf (w (σ i))) (rowOf (w' (σ i)))) =
        (fun i => matEntry (M (σ.symm (σ i))) (rowOf (w (σ i))) (rowOf (w' (σ i)))) := by
      ext i
      rw [σ.symm_apply_apply]
    rw [hfun]
    exact Equiv.prod_comp σ (fun j => matEntry (M (σ.symm j)) (rowOf (w j)) (rowOf (w' j)))
  · have hσ : ¬ ∀ i, colOf (w (σ i)) = colOf (w' (σ i)) := by
      intro hh
      exact h fun i => by simpa using hh (σ.symm i)
    rw [ite_eq_right hσ, ite_eq_right h]

theorem permMatrix_apply (r n : ℕ) (σ : Equiv.Perm (Fin n)) (w w' : PolyWord r n) :
    permMatrix (α := Fin (r * r)) n σ w w' = if (fun i => w (σ i)) = w' then 1 else 0 := by
  have h1 := permMatrix_mulVec_comp r n σ (Pi.single w' 1) w
  rw [Matrix.mulVec_single_one] at h1
  rw [Pi.single_apply] at h1
  exact h1

theorem permMatrix_mul_rowTensor (r n : ℕ) (M : Fin n → Mat r) (σ : Equiv.Perm (Fin n)) :
    permMatrix (α := Fin (r * r)) n σ * rowTensor r n M =
      rowTensor r n (fun j => M (σ.symm j)) * permMatrix (α := Fin (r * r)) n σ := by
  ext w w'
  simp only [Matrix.mul_apply]
  have h1 : (∑ u : PolyWord r n, permMatrix (α := Fin (r * r)) n σ w u * rowTensor r n M u w') =
      rowTensor r n M (fun i => w (σ i)) w' := by
    have hsum : ∀ u : PolyWord r n,
        permMatrix (α := Fin (r * r)) n σ w u * rowTensor r n M u w' =
          if u = (fun i => w (σ i)) then rowTensor r n M u w' else 0 := by
      intro u
      rw [permMatrix_apply]
      by_cases hu : u = (fun i => w (σ i))
      · rw [ite_eq_left (by rw [hu]), ite_eq_left hu, one_mul]
      · rw [ite_eq_right (fun h => hu h.symm), ite_eq_right hu, zero_mul]
    simp_rw [hsum]
    exact Finset.sum_ite_eq_of_mem' Finset.univ (fun i => w (σ i))
      (fun u => rowTensor r n M u w') (Finset.mem_univ _)
  have h2 : (∑ u : PolyWord r n, rowTensor r n (fun j => M (σ.symm j)) w u *
      permMatrix (α := Fin (r * r)) n σ u w') =
      rowTensor r n (fun j => M (σ.symm j)) w (fun i => w' (σ.symm i)) := by
    have hsum : ∀ u : PolyWord r n,
        rowTensor r n (fun j => M (σ.symm j)) w u * permMatrix (α := Fin (r * r)) n σ u w' =
          if u = (fun i => w' (σ.symm i)) then
            rowTensor r n (fun j => M (σ.symm j)) w u
          else 0 := by
      intro u
      rw [permMatrix_apply]
      by_cases hu : u = (fun i => w' (σ.symm i))
      · have hc : (fun i => u (σ i)) = w' := by
          rw [hu]
          funext i
          simp
        rw [ite_eq_left hc, ite_eq_left hu, mul_one]
      · have hc : (fun i => u (σ i)) ≠ w' := by
          intro hh
          apply hu
          funext i
          have := congrFun hh (σ.symm i)
          simpa using this
        rw [ite_eq_right hc, ite_eq_right hu, mul_zero]
    simp_rw [hsum]
    exact Finset.sum_ite_eq_of_mem' Finset.univ (fun i => w' (σ.symm i))
      (fun u => rowTensor r n (fun j => M (σ.symm j)) w u) (Finset.mem_univ _)
  rw [h1, h2]
  have h3 := rowTensor_perm r n M σ w (fun i => w' (σ.symm i))
  rwa [show (fun i => w' (σ.symm (σ i))) = w' by funext i; simp] at h3

theorem rowTensor_perm_mulVec (r n : ℕ) (M : Fin n → Mat r) (σ : Equiv.Perm (Fin n))
    (c : PolyWord r n → ℂ) :
    permMatrix (α := Fin (r * r)) n σ *ᵥ (rowTensor r n M *ᵥ c) =
      rowTensor r n (fun j => M (σ.symm j)) *ᵥ (permMatrix (α := Fin (r * r)) n σ *ᵥ c) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, permMatrix_mul_rowTensor]

theorem fPoly_perm (r n : ℕ) (D : Mat r) (σ : Equiv.Perm (Fin n)) :
    permMatrix (α := Fin (r * r)) n σ *ᵥ fPoly r n D = fPoly r n D := by
  ext w
  rw [permMatrix_mulVec_comp]
  simp only [fPoly]
  congr 1
  exact Equiv.prod_comp σ (fun i => matWordEquiv r D (w i))

/-! ### The cyclic span in coordinates -/

/-- The cyclic span `F` in coordinates. -/
def cyclicPoly (r n : ℕ) (D : Mat r) : Submodule ℂ (PolyWord r n → ℂ) :=
  Submodule.span ℂ (Set.range fun V : Matrix.unitaryGroup (Fin r) ℂ =>
    shiftMat r n V *ᵥ fPoly r n D)

theorem fPoly_mem_cyclicPoly (r n : ℕ) (D : Mat r) : fPoly r n D ∈ cyclicPoly r n D := by
  have h : fPoly r n D = shiftMat r n 1 *ᵥ fPoly r n D := by
    rw [shiftMat_one, Matrix.one_mulVec]
  rw [h]
  exact Submodule.subset_span ⟨1, rfl⟩

theorem cyclicPoly_le_polySym (r n : ℕ) (D : Mat r) : cyclicPoly r n D ≤ polySym r n := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨V, rfl⟩
  dsimp only
  rw [polySym_eq_wordSymmetricSubspace]
  refine mem_wordSymmetricSubspace_iff_perm_invariant.mpr fun σ => ?_
  rw [shiftMat_eq_rowTensor]
  have h := rowTensor_perm_mulVec r n (fun _ => (V : Mat r)) σ (fPoly r n D)
  rw [h, fPoly_perm]

theorem shiftMat_maps_cyclicPoly (r n : ℕ) (D : Mat r) (V : Matrix.unitaryGroup (Fin r) ℂ) :
    ∀ c ∈ cyclicPoly r n D, shiftMat r n V *ᵥ c ∈ cyclicPoly r n D := by
  intro c hc
  induction hc using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨W, rfl⟩
    rw [Matrix.mulVec_mulVec, ← shiftMat_mul]
    exact Submodule.subset_span ⟨V * W, rfl⟩
  | zero => simp
  | add x y _ _ ihx ihy => rw [Matrix.mulVec_add]; exact add_mem ihx ihy
  | smul z x _ ih => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ z ih

theorem finiteDimensional_cyclicPoly (r n : ℕ) (D : Mat r) :
    FiniteDimensional ℂ (cyclicPoly r n D) := by
  have : FiniteDimensional ℂ (polySym r n) := by
    rw [polySym_eq_wordSymmetricSubspace]
    exact finiteDimensional_wordSymmetricSubspace (r * r) n
  exact Submodule.finiteDimensional_of_le (cyclicPoly_le_polySym r n D)

theorem finrank_polySym (r n : ℕ) (hr : 0 < r) :
    Module.finrank ℂ (polySym r n) = symDim r n := by
  have hidem : IsIdempotentElem (Matrix.mulVecLin (wordSymmetricProjector (r * r) n)) := by
    change (Matrix.mulVecLin (wordSymmetricProjector (r * r) n)).comp
      (Matrix.mulVecLin (wordSymmetricProjector (r * r) n)) =
      Matrix.mulVecLin (wordSymmetricProjector (r * r) n)
    rw [← Matrix.mulVecLin_mul, wordSymmetricProjector_idempotent]
  have hproj : LinearMap.IsProj (polySym r n)
      (Matrix.mulVecLin (wordSymmetricProjector (r * r) n)) :=
    LinearMap.IsIdempotentElem.isProj_range
      (Matrix.mulVecLin (wordSymmetricProjector (r * r) n)) hidem
  have htr : LinearMap.trace ℂ _ (Matrix.mulVecLin (wordSymmetricProjector (r * r) n)) =
      (Module.finrank ℂ (polySym r n) : ℂ) := hproj.trace
  have htr2 : LinearMap.trace ℂ _ (Matrix.mulVecLin (wordSymmetricProjector (r * r) n)) =
      (symDim r n : ℂ) := by
    rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]
    rw [wordSymmetricProjector_trace_eq_choose (r * r) n (Nat.mul_pos hr hr)]
    norm_cast
    simp only [symDim]
    have hpos : 0 < r * r := Nat.mul_pos hr hr
    have hle : n ≤ n + r * r - 1 := by omega
    calc Nat.choose (n + r * r - 1) n
        = Nat.choose (n + r * r - 1) (n + r * r - 1 - n) := (Nat.choose_symm hle).symm
      _ = Nat.choose (n + r * r - 1) (r * r - 1) := by congr 1; omega
  have h3 : (Module.finrank ℂ (polySym r n) : ℂ) = (symDim r n : ℂ) := htr.symm.trans htr2
  exact_mod_cast h3

theorem finrank_cyclicPoly_le (r n : ℕ) (hr : 0 < r) (D : Mat r) :
    Module.finrank ℂ (cyclicPoly r n D) ≤ symDim r n := by
  have h := Submodule.finrank_mono (cyclicPoly_le_polySym r n D)
  rwa [finrank_polySym r n hr] at h

/-- The two-line Mathlib-only definition used by `SchurWeylData.hw_weight` (T11)
and by the row-torus theory (T12). -/
def diagUnitaryGroup {r : ℕ} (u : Fin r → ℂ) (hu : ∀ a, ‖u a‖ = 1) :
    Matrix.unitaryGroup (Fin r) ℂ :=
  ⟨Matrix.diagonal u, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal ?_
    funext a
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu a]
    norm_num⟩

/-! ## §3 The count calculus on the polynomial space -/

/-- One letter of the polynomial space, acted on by `P` on its row index.  The
column constraint is part of the condition (finding I1). -/
def letterOp (r n : ℕ) (P : Mat r) (i : Fin n) : CMatrix (PolyWord r n) :=
  Matrix.of fun w w' =>
    if (∀ j, j ≠ i → w j = w' j) ∧ colOf (w i) = colOf (w' i) then
      matEntry P (rowOf (w i)) (rowOf (w' i)) else 0

/-- `letterOp` in the form of the design. -/
theorem letterOp_eq_brief (r n : ℕ) (P : Mat r) (i : Fin n) (w w' : PolyWord r n) :
    letterOp r n P i w w' =
      if (∀ j, j ≠ i → w j = w' j) ∧ colOf (w i) = colOf (w' i) then
        P (rowOf (w i)) (rowOf (w' i)) else 0 := rfl

theorem letterOp_eq_rowTensor (r n : ℕ) (P : Mat r) (i : Fin n) :
    letterOp r n P i = rowTensor r n (fun j => if j = i then P else 1) := by
  ext w w'
  simp only [letterOp, Matrix.of_apply, rowTensor_apply]
  by_cases h : ∀ j, colOf (w j) = colOf (w' j)
  · rw [ite_eq_left h]
    have hprod : (∏ j : Fin n, matEntry (if j = i then P else 1) (rowOf (w j)) (rowOf (w' j))) =
        matEntry P (rowOf (w i)) (rowOf (w' i)) *
          if ∀ j ∈ Finset.univ.erase i, rowOf (w j) = rowOf (w' j) then 1 else 0 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have h1 : matEntry (if i = i then P else 1) (rowOf (w i)) (rowOf (w' i)) =
          matEntry P (rowOf (w i)) (rowOf (w' i)) := by rw [ite_eq_left rfl]
      rw [h1]
      congr 1
      have h2 : (∏ j ∈ Finset.univ.erase i,
          matEntry (if j = i then P else 1) (rowOf (w j)) (rowOf (w' j))) =
          ∏ j ∈ Finset.univ.erase i, (if rowOf (w j) = rowOf (w' j) then (1 : ℂ) else 0) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hj), matEntry_one]
      rw [h2]
      by_cases hall : ∀ j ∈ Finset.univ.erase i, rowOf (w j) = rowOf (w' j)
      · rw [ite_eq_left hall]
        exact Finset.prod_eq_one fun j hj => ite_eq_left (hall j hj)
      · rw [ite_eq_right hall]
        have hex : ∃ j ∈ Finset.univ.erase i, rowOf (w j) ≠ rowOf (w' j) := by
          by_contra h
          exact hall fun j hj => by
            by_contra hne
            exact h ⟨j, hj, hne⟩
        rcases hex with ⟨j, hj, hne⟩
        exact Finset.prod_eq_zero hj (ite_eq_right hne)
    rw [hprod]
    by_cases hc : (∀ j, j ≠ i → w j = w' j) ∧ colOf (w i) = colOf (w' i)
    · rw [ite_eq_left hc]
      have hrow : ∀ j ∈ Finset.univ.erase i, rowOf (w j) = rowOf (w' j) := fun j hj =>
        congrArg rowOf (hc.1 j (Finset.ne_of_mem_erase hj))
      rw [ite_eq_left hrow, mul_one]
    · rw [ite_eq_right hc]
      have hrow : ¬ ∀ j ∈ Finset.univ.erase i, rowOf (w j) = rowOf (w' j) := by
        intro hh
        apply hc
        refine ⟨fun j hj => ?_, h i⟩
        exact word_ext_at j (hh j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)) (h j)
      rw [ite_eq_right hrow, mul_zero]
  · rw [ite_eq_right h]
    have hc : ¬ ((∀ j, j ≠ i → w j = w' j) ∧ colOf (w i) = colOf (w' i)) := by
      rintro ⟨h1, h2⟩
      exact h fun j => by
        by_cases hj : j = i
        · subst hj; exact h2
        · exact congrArg colOf (h1 j hj)
    rw [ite_eq_right hc]

/-- Closed form of `⊗_{l∈S} P^{(l)} ⊗_{l∉S} (𝕀 − P)^{(l)}` on rows, identity on
columns (§2.0: no `∏` over matrices). -/
def wordProj (r n : ℕ) (P : Mat r) (S : Finset (Fin n)) : CMatrix (PolyWord r n) :=
  Matrix.of fun w w' =>
    if ∀ i, colOf (w i) = colOf (w' i) then
      ∏ i, matEntry (if i ∈ S then P else 1 - P) (rowOf (w i)) (rowOf (w' i))
    else 0

/-- `wordProj` in the form of the design. -/
theorem wordProj_eq_brief (r n : ℕ) (P : Mat r) (S : Finset (Fin n)) (w w' : PolyWord r n) :
    wordProj r n P S w w' =
      if ∀ i, colOf (w i) = colOf (w' i) then
        ∏ i, (if i ∈ S then P else 1 - P) (rowOf (w i)) (rowOf (w' i))
      else 0 := rfl

theorem wordProj_eq_rowTensor (r n : ℕ) (P : Mat r) (S : Finset (Fin n)) :
    wordProj r n P S = rowTensor r n (fun i => if i ∈ S then P else 1 - P) := by
  ext w w'
  rfl

/-- The bidegree projection. -/
def bidegProj (r n : ℕ) (P : Mat r) (i : ℕ) : CMatrix (PolyWord r n) :=
  ∑ S ∈ Finset.powersetCard i Finset.univ, wordProj r n P S

/-- The count operator. -/
def countMat (r n : ℕ) (H : Mat r) : CMatrix (PolyWord r n) := ∑ i, letterOp r n H i

theorem letterOp_comm {r n : ℕ} (P : Mat r) {i j : Fin n} (hij : i ≠ j) :
    Commute (letterOp r n P i) (letterOp r n P j) := by
  rw [Commute, SemiconjBy, letterOp_eq_rowTensor, letterOp_eq_rowTensor, rowTensor_mul,
    rowTensor_mul]
  congr 1
  funext k
  by_cases hki : k = i
  · subst hki
    rw [ite_eq_left rfl, ite_eq_right hij]
    simp
  · by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_right hij.symm, ite_eq_left rfl]
      simp
    · rw [ite_eq_right hki, ite_eq_right hkj]

theorem letterOp_add (r n : ℕ) (P Q : Mat r) (i : Fin n) :
    letterOp r n (P + Q) i = letterOp r n P i + letterOp r n Q i := by
  ext w w'
  simp only [letterOp, Matrix.of_apply, Matrix.add_apply]
  by_cases h : (∀ j, j ≠ i → w j = w' j) ∧ colOf (w i) = colOf (w' i)
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, matEntry_add]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]

theorem letterOp_smul (r n : ℕ) (c : ℂ) (P : Mat r) (i : Fin n) :
    letterOp r n (c • P) i = c • letterOp r n P i := by
  ext w w'
  simp only [letterOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : (∀ j, j ≠ i → w j = w' j) ∧ colOf (w i) = colOf (w' i)
  · rw [ite_eq_left h, ite_eq_left h, matEntry_smul]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

theorem sum_wordProj {r n : ℕ} (P : Mat r) (hP : P * P = P) :
    ∑ S : Finset (Fin n), wordProj r n P S = 1 := by
  let _ := hP
  simp_rw [wordProj_eq_rowTensor]
  rw [sum_rowTensor_membership]
  have h : (fun j : Fin n => P + (1 - P)) = fun _ => (1 : Mat r) := by
    funext j
    abel
  rw [h, rowTensor_one]

theorem wordProj_mul {r n : ℕ} (P : Mat r) (hP : P * P = P) (S T : Finset (Fin n)) :
    wordProj r n P S * wordProj r n P T = if S = T then wordProj r n P S else 0 := by
  rw [wordProj_eq_rowTensor, wordProj_eq_rowTensor, rowTensor_mul]
  by_cases hST : S = T
  · subst hST
    rw [ite_eq_left rfl]
    congr 1
    funext i
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, hP]
    · rw [ite_eq_right hi]
      have h1 : (1 - P) * (1 - P) = 1 - P - P + P * P := by
        simp only [sub_mul, one_mul, mul_sub, mul_one]
        abel
      rw [h1, hP]
      abel
  · rw [ite_eq_right hST]
    have hex : ∃ i : Fin n, (i ∈ S ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ S) := by
      by_contra h
      apply hST
      ext i
      by_cases hS : i ∈ S
      · have hT : i ∈ T := by
          by_contra hT
          exact h ⟨i, Or.inl ⟨hS, hT⟩⟩
        exact ⟨fun _ => hT, fun _ => hS⟩
      · have hT : i ∉ T := by
          by_contra hT
          exact h ⟨i, Or.inr ⟨hT, hS⟩⟩
        exact ⟨fun hS' => absurd hS' hS, fun hT' => absurd hT' hT⟩
    rcases hex with ⟨i, ⟨hiS, hiT⟩ | ⟨hiT, hiS⟩⟩
    · have hzero : rowTensor r n
          (fun k => (if k ∈ S then P else 1 - P) * (if k ∈ T then P else 1 - P)) = 0 := by
        ext w w'
        simp only [rowTensor_apply, Matrix.zero_apply]
        by_cases hc : ∀ k, colOf (w k) = colOf (w' k)
        · rw [ite_eq_left hc]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          rw [ite_eq_left hiS, ite_eq_right hiT, mul_sub, mul_one, hP, sub_self, matEntry_zero]
        · rw [ite_eq_right hc]
      rw [hzero]
    · have hzero : rowTensor r n
          (fun k => (if k ∈ S then P else 1 - P) * (if k ∈ T then P else 1 - P)) = 0 := by
        ext w w'
        simp only [rowTensor_apply, Matrix.zero_apply]
        by_cases hc : ∀ k, colOf (w k) = colOf (w' k)
        · rw [ite_eq_left hc]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          rw [ite_eq_right hiS, ite_eq_left hiT, sub_mul, one_mul, hP, sub_self, matEntry_zero]
        · rw [ite_eq_right hc]
      rw [hzero]

theorem bidegProj_mul {r n : ℕ} (P : Mat r) (hP : P * P = P) (i j : ℕ) :
    bidegProj r n P i * bidegProj r n P j = if i = j then bidegProj r n P i else 0 := by
  unfold bidegProj
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp_rw [wordProj_mul P hP]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.sum_ite_eq, ite_eq_left hS]
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun T hT => ?_
    rw [ite_eq_right]
    intro hST
    subst hST
    rw [Finset.mem_powersetCard] at hS hT
    exact hij (hS.2.symm.trans hT.2)

private lemma sum_powersetCard (r n : ℕ) (f : Finset (Fin n) → CMatrix (PolyWord r n)) :
    (∑ k ∈ Finset.range (n + 1), ∑ S ∈ Finset.powersetCard k Finset.univ, f S) =
      ∑ S : Finset (Fin n), f S := by
  have hfilt : ∀ k : ℕ, Finset.powersetCard k (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun S : Finset (Fin n) => S.card = k) := by
    intro k
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  simp_rw [hfilt]
  have H : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))), S.card ∈ Finset.range (n + 1) := by
    intro S _
    rw [Finset.mem_range]
    have hle : S.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S
    simp only [Fintype.card_fin] at hle
    omega
  exact Finset.sum_fiberwise_of_maps_to H f

theorem sum_bidegProj {r n : ℕ} (P : Mat r) (hP : P * P = P) :
    ∑ i ∈ Finset.range (n + 1), bidegProj r n P i = 1 := by
  unfold bidegProj
  rw [sum_powersetCard r n (fun S => wordProj r n P S)]
  exact sum_wordProj P hP

/-- A row tensor power and a letter permutation. -/
theorem rowTensor_mul_permMatrix (r n : ℕ) (M : Fin n → Mat r) (σ : Equiv.Perm (Fin n)) :
    rowTensor r n M * permMatrix (α := Fin (r * r)) n σ =
      permMatrix (α := Fin (r * r)) n σ * rowTensor r n (fun j => M (σ j)) := by
  ext w w'
  simp only [Matrix.mul_apply]
  have h1 : (∑ u : PolyWord r n,
      rowTensor r n M w u * permMatrix (α := Fin (r * r)) n σ u w') =
      rowTensor r n M w (fun i => w' (σ.symm i)) := by
    have hsum : ∀ u : PolyWord r n,
        rowTensor r n M w u * permMatrix (α := Fin (r * r)) n σ u w' =
          if u = (fun i => w' (σ.symm i)) then rowTensor r n M w u else 0 := by
      intro u
      rw [permMatrix_apply]
      by_cases hu : u = (fun i => w' (σ.symm i))
      · have hc : (fun i => u (σ i)) = w' := by
          rw [hu]
          funext i
          simp
        rw [ite_eq_left hc, ite_eq_left hu, mul_one]
      · have hc : (fun i => u (σ i)) ≠ w' := by
          intro hh
          apply hu
          funext i
          have := congrFun hh (σ.symm i)
          simpa using this
        rw [ite_eq_right hc, ite_eq_right hu, mul_zero]
    simp_rw [hsum]
    exact Finset.sum_ite_eq_of_mem' Finset.univ (fun i => w' (σ.symm i))
      (fun u => rowTensor r n M w u) (Finset.mem_univ _)
  have h2 : (∑ u : PolyWord r n, permMatrix (α := Fin (r * r)) n σ w u *
      rowTensor r n (fun j => M (σ j)) u w') =
      rowTensor r n (fun j => M (σ j)) (fun i => w (σ i)) w' := by
    have hsum : ∀ u : PolyWord r n,
        permMatrix (α := Fin (r * r)) n σ w u * rowTensor r n (fun j => M (σ j)) u w' =
          if u = (fun i => w (σ i)) then rowTensor r n (fun j => M (σ j)) u w' else 0 := by
      intro u
      rw [permMatrix_apply]
      by_cases hu : u = (fun i => w (σ i))
      · rw [ite_eq_left (by rw [hu]), ite_eq_left hu, one_mul]
      · rw [ite_eq_right (fun h => hu h.symm), ite_eq_right hu, zero_mul]
    simp_rw [hsum]
    exact Finset.sum_ite_eq_of_mem' Finset.univ (fun i => w (σ i))
      (fun u => rowTensor r n (fun j => M (σ j)) u w') (Finset.mem_univ _)
  rw [h1, h2]
  have h3 := rowTensor_perm r n M σ.symm (fun i => w (σ i)) w'
  simp only [Equiv.symm_symm] at h3
  rwa [show (fun i => w (σ (σ.symm i))) = w by funext i; simp] at h3

theorem wordProj_mul_permMatrix (r n : ℕ) (P : Mat r) (S : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    wordProj r n P S * permMatrix (α := Fin (r * r)) n σ =
      permMatrix (α := Fin (r * r)) n σ * wordProj r n P (S.map σ.symm.toEmbedding) := by
  rw [wordProj_eq_rowTensor, wordProj_eq_rowTensor, rowTensor_mul_permMatrix]
  have hfam : (fun j : Fin n => if σ j ∈ S then P else 1 - P) =
      (fun j : Fin n => if j ∈ S.map σ.symm.toEmbedding then P else 1 - P) := by
    funext j
    have hmem : (j ∈ S.map σ.symm.toEmbedding) ↔ (σ j ∈ S) := by simp
    by_cases h : σ j ∈ S
    · rw [ite_eq_left h, ite_eq_left (hmem.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt hmem.mp h)]
  rw [hfam]

theorem bidegProj_mul_permMatrix (r n : ℕ) (P : Mat r) (i : ℕ) (σ : Equiv.Perm (Fin n)) :
    bidegProj r n P i * permMatrix (α := Fin (r * r)) n σ =
      permMatrix (α := Fin (r * r)) n σ * bidegProj r n P i := by
  unfold bidegProj
  have hbij : (∑ S ∈ Finset.powersetCard i Finset.univ,
      wordProj r n P (S.map σ.symm.toEmbedding)) =
      ∑ T ∈ Finset.powersetCard i Finset.univ, wordProj r n P T := by
    refine Finset.sum_bij (fun S _ => S.map σ.symm.toEmbedding) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.2]⟩
    · intro S₁ _ S₂ _ h
      ext j
      have hj := Finset.ext_iff.mp h (σ.symm j)
      simpa using hj
    · intro T hT
      refine ⟨T.map σ.toEmbedding, ?_, ?_⟩
      · rw [Finset.mem_powersetCard] at hT ⊢
        exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.2]⟩
      · ext j
        simp
    · intro S _
      rfl
  rw [Matrix.sum_mul, Matrix.mul_sum]
  have h1 : (∑ S ∈ Finset.powersetCard i Finset.univ,
      wordProj r n P S * permMatrix (α := Fin (r * r)) n σ) =
      ∑ S ∈ Finset.powersetCard i Finset.univ,
        permMatrix (α := Fin (r * r)) n σ * wordProj r n P (S.map σ.symm.toEmbedding) :=
    Finset.sum_congr rfl fun S _ => wordProj_mul_permMatrix r n P S σ
  rw [h1, ← Matrix.mul_sum, ← Matrix.mul_sum, hbij]

theorem bidegProj_comm_wordSymmetricProjector {r n : ℕ} (P : Mat r) (hP : P * P = P) (i : ℕ) :
    bidegProj r n P i * wordSymmetricProjector (r * r) n =
      wordSymmetricProjector (r * r) n * bidegProj r n P i := by
  let _ := hP
  rw [wordSymmetricProjector_eq_perm_average']
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => bidegProj_mul_permMatrix r n P i σ

private lemma letterOp_eq_sum_wordProj (r n : ℕ) (P : Mat r) (i : Fin n) :
    letterOp r n P i = ∑ S : Finset (Fin n), if i ∈ S then wordProj r n P S else 0 := by
  have hfam : ∀ S : Finset (Fin n),
      (if i ∈ S then wordProj r n P S else 0) =
        rowTensor r n (fun j => if j ∈ S then P else if j = i then 0 else 1 - P) := by
    intro S
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, wordProj_eq_rowTensor]
      congr 1
      funext j
      by_cases hj : j = i
      · have hjS : j ∈ S := by rw [hj]; exact hi
        have h1 : (if j ∈ S then P else if j = i then 0 else 1 - P) = P := by
          rw [ite_eq_left hjS]
        have h2 : (if j ∈ S then P else 1 - P) = P := ite_eq_left hjS
        rw [h1, h2]
      · have h1 : (if j ∈ S then P else if j = i then 0 else 1 - P) =
            if j ∈ S then P else 1 - P := by
          rw [ite_eq_right hj]
        rw [h1]
    · rw [ite_eq_right hi]
      ext w w'
      simp only [rowTensor_apply, Matrix.zero_apply]
      by_cases hc : ∀ j, colOf (w j) = colOf (w' j)
      · rw [ite_eq_left hc]
        exact (Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [ite_eq_right hi, ite_eq_left rfl, matEntry_zero])).symm
      · rw [ite_eq_right hc]
  rw [Finset.sum_congr rfl fun S _ => hfam S]
  rw [sum_rowTensor_membership]
  rw [letterOp_eq_rowTensor]
  congr 1
  funext j
  by_cases hj : j = i
  · rw [ite_eq_left hj, ite_eq_left hj]
    abel
  · rw [ite_eq_right hj, ite_eq_right hj]
    abel

theorem countMat_eq_sum_bidegProj {r n : ℕ} (P : Mat r) (hP : P * P = P) :
    countMat r n P = ∑ i ∈ Finset.range (n + 1), (i : ℂ) • bidegProj r n P i := by
  let _ := hP
  calc
    countMat r n P
      = ∑ i : Fin n, ∑ S : Finset (Fin n), if i ∈ S then wordProj r n P S else 0 := by
        unfold countMat
        exact Finset.sum_congr rfl fun i _ => letterOp_eq_sum_wordProj r n P i
    _ = ∑ S : Finset (Fin n), ∑ i : Fin n, if i ∈ S then wordProj r n P S else 0 :=
        Finset.sum_comm
    _ = ∑ S : Finset (Fin n), (S.card : ℂ) • wordProj r n P S := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
        rw [hfilt, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    _ = ∑ k ∈ Finset.range (n + 1), (k : ℂ) •
          ∑ S ∈ Finset.powersetCard k Finset.univ, wordProj r n P S := by
        rw [← sum_powersetCard r n (fun S => (S.card : ℂ) • wordProj r n P S)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.mem_powersetCard] at hS
        rw [hS.2]
    _ = ∑ i ∈ Finset.range (n + 1), (i : ℂ) • bidegProj r n P i := rfl

theorem countMat_add (r n : ℕ) (P Q : Mat r) :
    countMat r n (P + Q) = countMat r n P + countMat r n Q := by
  unfold countMat
  simp_rw [letterOp_add]
  rw [Finset.sum_add_distrib]

theorem countMat_smul (r n : ℕ) (c : ℂ) (P : Mat r) :
    countMat r n (c • P) = c • countMat r n P := by
  unfold countMat
  simp_rw [letterOp_smul]
  rw [Finset.smul_sum]

end

end Decoupling.Achievability
