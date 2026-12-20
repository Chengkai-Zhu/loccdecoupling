import Decoupling.Achievability.FiniteSampling

/-!
# Exact finite control for the occupied register

The finite register realizes both bases by weighted evaluation at the same
points. The controlled tensor power intertwines the two evaluations on the
whole input subspace. This uses only the rectangular transport map `Wmat`.
-/

open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder Matrix InnerProductSpace
open Decoupling.Representation MeasureTheory Set QIT

namespace Decoupling.Achievability
noncomputable section

variable {r n s M : ℕ}

/-- The control label selects the unitary on all retained sites and stays coherent. -/
def finiteGate (s : ℕ) (x : Fin M → Matrix.unitaryGroup (Fin r) ℂ) :
    CMatrix (Fin M × Word r s) :=
  Matrix.of fun a b ↦ if a.1 = b.1 then diagUnitaryMatrix r s (x a.1) a.2 b.2 else 0

theorem finiteGate_unitary (s : ℕ) (x : Fin M → Matrix.unitaryGroup (Fin r) ℂ) :
    finiteGate s x ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨l, α⟩ ⟨m, β⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  by_cases he : l = m
  · subst m
    have h := diagUnitaryMatrix_mul_star_self r s (x l)
    rw [Matrix.star_eq_conjTranspose] at h
    simpa [finiteGate, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.one_apply,
      ite_mul, mul_ite] using congrFun (congrFun h α) β
  · simp [finiteGate, he, Ne.symm he, ite_mul]

/-- A normalized finite control and two compatible register embeddings. -/
structure FiniteControl (r n s : ℕ) (D : Mat r) (C : PolarControl r) (p : ℝ) where
  M : ℕ
  x : Fin M → Matrix.unitaryGroup (Fin r) ℂ
  g : PureVector (Fin M)
  TF : Matrix (Fin M) (FIndex r n D) ℂ
  TE : Matrix (Fin M) (EIndex r n s D C) ℂ
  isometryF : TFᴴ * TF = 1
  isometryE : TEᴴ * TE = 1
  packet : g.amp = TF *ᵥ fCoeff r n D
  intertwine : finiteGate s x * Matrix.kronecker TF (1 : CMatrix (Word r s)) =
    Matrix.kronecker TE (1 : CMatrix (Word r s)) * Wmat r n s D C
  moment : ∑ l, ‖g.amp l‖ ^ 2 * Real.exp
    ((n : ℝ) * p * phaseDistance (x l : Mat r) ^ 2 / 16) ≤ (2 : ℝ) ^ (r * r - 1)

namespace FiniteSampling

private theorem isometry_of_gram {I : Type} [Fintype I] [DecidableEq I]
    (w : Fin M → ℝ) (hw : ∀ l, 0 < w l) (v : I → Fin M → ℂ)
    (hm : ∀ i j, ∑ l, w l • (star (v i l) * v j l) = if i = j then 1 else 0) :
    let T := Matrix.of fun l i ↦ (Real.sqrt (w l) : ℂ) * v i l
    Tᴴ * T = 1 := by
  ext i j
  rw [Matrix.one_apply, ← hm, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.real_smul]
  have h : (Real.sqrt (w l) : ℂ) ^ 2 = w l := by
    exact_mod_cast Real.sq_sqrt (hw l).le
  linear_combination ((starRingEnd ℂ) (v i l) * v j l) * h

private theorem intertwine_of_samples (D : Mat r) (C : PolarControl r)
    (x : Fin M → Matrix.unitaryGroup (Fin r) ℂ)
    (TF : Matrix (Fin M) (FIndex r n D) ℂ) (TE : Matrix (Fin M) (EIndex r n s D C) ℂ)
    (ht : ∀ l α β i, ∑ j, TE l j * Wmat r n s D C (j, α) (i, β) =
      diagUnitaryMatrix r s (x l) α β * TF l i) :
    finiteGate s x * Matrix.kronecker TF (1 : CMatrix (Word r s)) =
      Matrix.kronecker TE (1 : CMatrix (Word r s)) * Wmat r n s D C := by
  ext ⟨l, α⟩ ⟨i, β⟩
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, mul_ite, finiteGate] using (ht l α β i).symm

private def good (D : Mat r) (C : PolarControl r)
    (f : FIndex r n D → PairCompact r → ℂ) (g : EIndex r n s D C → PairCompact r → ℂ) :
    Set (PairCompact r) :=
  {y | ∀ (α β : Word r s) (i : FIndex r n D),
    ∑ j, g j y * Wmat r n s D C (j, α) (i, β) =
      (∏ k, y.val.1 (α k) (β k)) * f i y}

private theorem good_closed (D : Mat r) (C : PolarControl r)
    {f : FIndex r n D → PairCompact r → ℂ} {g : EIndex r n s D C → PairCompact r → ℂ}
    (hf : ∀ i, Represents C (bF r n D i) (f i))
    (hg : ∀ j, Represents C (bE r n s D C j) (g j)) : IsClosed (good D C f g) := by
  unfold good
  simp only [ofPred_forall]
  refine isClosed_iInter fun α ↦ isClosed_iInter fun β ↦ isClosed_iInter fun i ↦ ?_
  apply isClosed_eq (continuous_finsetSum _ fun j _ ↦ (hg j).1.mul continuous_const)
  refine Continuous.mul (continuous_finsetProd _ fun k _ ↦ ?_) (hf i).1
  exact (continuous_fst.comp continuous_subtype_val).matrix_elem _ _

private theorem good_ae (D : Mat r) (C : PolarControl r)
    {f : FIndex r n D → PairCompact r → ℂ} {g : EIndex r n s D C → PairCompact r → ℂ}
    (hf : ∀ i, Represents C (bF r n D i) (f i))
    (hg : ∀ j, Represents C (bE r n s D C j) (g j)) :
    ∀ᵐ A ∂sphereMeasure r, sample C A ∈ good D C f g :=
  Filter.eventually_all.mpr fun α ↦ Filter.eventually_all.mpr fun β ↦
    Filter.eventually_all.mpr fun i ↦ interpolation D C hf hg α β i

private theorem weighted_norm (w : ℝ) (hw : 0 < w) (a : ℂ) :
    ‖(Real.sqrt w : ℂ) * a‖ ^ 2 = w * ‖a‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hw.le]

private theorem trace_one (a : Fin M → ℂ) (ha : ∑ l, ‖a l‖ ^ 2 = 1) :
    (rankOneMatrix a).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, rankOneMatrix_apply, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum, ha, Complex.ofReal_one]

end FiniteSampling

open FiniteSampling

/-- Exact sampling of the finite control, including the exponential moment in
Lemma `sm:lem:finite`. The retained length `s` is arbitrary. -/
theorem exists_finiteControl (hr : 0 < r) (hn : 1 ≤ n) (s : ℕ) (D : Mat r)
    (C : PolarControl r) (hD : D.PosSemidef) (htr : (D * D).trace = 1)
    (p : ℝ) (hp : 0 < p) (hpD : (Real.sqrt p : ℂ) • (1 : Mat r) ≤ D) :
    Nonempty (FiniteControl r n s D C p) := by
  choose f hf using fun i ↦ represents_F D C (bF r n D i)
  choose g hg using fun j ↦ represents_E D C (bE r n s D C j)
  let u (y : PairCompact r) := ∑ i, f i y * fCoeff r n D i
  let L (y : PairCompact r) := Real.exp ((n : ℝ) * p * phaseDistance y.val.1 ^ 2 / 16)
  have hdist : Continuous (fun y : PairCompact r ↦ phaseDistance y.val.1) :=
    (continuous_phaseDistance r).comp (continuous_fst.comp continuous_subtype_val)
  have hL : Continuous L :=
    Real.continuous_exp.comp ((continuous_const.mul (hdist.pow 2)).div_const 16)
  let V := Sum.elim (fun i ↦ (bF r n D i).val) (fun j ↦ (bE r n s D C j).val)
  have hV : ∀ i, Represents C (V i) (Sum.elim f g i) := by
    rintro (i | j)
    · exact hf i
    · exact hg j
  obtain ⟨M, y, w, hw, hgram, hnrm, hm⟩ := exists_sampling hr D C (good_closed D C hf hg)
    (good_ae D C hf hg) hV (represents_packet D C hf) L hL
  let x (l : Fin M) : Matrix.unitaryGroup (Fin r) ℂ :=
    ⟨(y l).val.val.1, (y l).val.property.1⟩
  let a (l : Fin M) := (Real.sqrt (w l) : ℂ) * u (y l)
  let TF := Matrix.of fun l i ↦ (Real.sqrt (w l) : ℂ) * f i (y l)
  let TE := Matrix.of fun l j ↦ (Real.sqrt (w l) : ℂ) * g j (y l)
  have ha (l : Fin M) : ‖a l‖ ^ 2 = w l * ‖u (y l)‖ ^ 2 := weighted_norm _ (hw l) _
  have ha' : ∑ l, ‖a l‖ ^ 2 = 1 := by
    simp only [ha, u, hnrm, integral_packetWeightReal n hr D hD.isHermitian htr]
  refine ⟨⟨M, x, ⟨a, trace_one a ha'⟩, TF, TE, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine isometry_of_gram w hw (fun i l ↦ f i (y l)) fun i j ↦ ?_
    exact (hgram (.inl i) (.inl j)).trans (orthonormal_iff_ite.mp (bF r n D).orthonormal i j)
  · refine isometry_of_gram w hw (fun j l ↦ g j (y l)) fun i j ↦ ?_
    exact (hgram (.inr i) (.inr j)).trans (orthonormal_iff_ite.mp (bE r n s D C).orthonormal i j)
  · funext l
    simp only [a, u, TF, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  · apply intertwine_of_samples
    intro l α β i
    simp only [TE, TF, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
    rw [(y l).property α β i, mul_left_comm]
    rfl
  · change ∑ l, ‖a l‖ ^ 2 * L (y l) ≤ _
    simp only [ha]
    exact hm.trans_le (concentration_modulo_phase_of_control n hr hn D hD htr p hp hpD
      C.control C.hmax C.hmeas.aemeasurable)

end
end Decoupling.Achievability
