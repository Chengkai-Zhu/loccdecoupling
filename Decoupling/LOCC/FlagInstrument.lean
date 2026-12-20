import Decoupling.LOCC.SectorStates2
import Decoupling.LOCC.AppendMatrix

/-!
# The flag measurement with the random choice

Alice's first instrument in the flagged achievability protocol. She reads the
flags `x` of her qutrit string, then draws the outcome flags `y` with weight
`w x y` and the bit string `z` uniformly. The branch of the outcome `(x, y, z)`
is the Lüders projection onto the flag sector `x`, scaled by the weight of
`(y, z)`. The branches sum to the flag pinching channel, which is the identity
on inputs that are block diagonal in the flags, such as the flagged inputs.
The module also proves how a branch acts on cross matrices between flagged
inputs.
-/

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-! ## T3: the flag measurement with the random choice -/

/-- `√c` times the projector onto the flag sector `x` of Alice's qutrit string. -/
def flagKraus {n b : ℕ} (c : ℝ) (x : Fin n → Fin 2) :
    Matrix (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b)) ℂ :=
  Matrix.of fun s a => ((Real.sqrt c : ℝ) : ℂ) *
    (if stringFlags a.1 = x ∧ s = a then 1 else 0)

/-- One branch: keep the flag sector `x` with probability weight `c`. -/
def flagBranch {n b : ℕ} (c : ℝ) (x : Fin n → Fin 2) :
    MatrixMap (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b)) :=
  MatrixMap.ofKraus (fun _ : Unit => flagKraus c x)

/-- The random bit string weight is nonnegative. -/
private theorem zWeight_nonneg (n : ℕ) : 0 ≤ zWeight n :=
  zpow_nonneg (by norm_num) _

/-- One half is at most one. -/
private theorem one_le_two_pow (n : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; nlinarith

/-- The random bit string weight is at most one. -/
private theorem zWeight_le_one (n : ℕ) : zWeight n ≤ 1 := by
  unfold zWeight
  rw [zpow_neg, inv_le_one₀ (by norm_num), zpow_natCast]
  exact one_le_two_pow n

/-- The random bit strings form a probability distribution. -/
private theorem sum_zWeight (n : ℕ) : (∑ _z : Fin n → Fin 2, zWeight n) = 1 := by
  rw [zWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul]
  have h2 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [h2, zpow_neg, zpow_natCast]
  exact mul_inv_cancel₀ (by positivity)

/-- The random bit strings form a probability distribution (complex version). -/
private theorem sum_zWeight_cast (n : ℕ) : (∑ _z : Fin n → Fin 2, ((zWeight n : ℝ) : ℂ)) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, zWeight, Complex.ofReal_zpow, zpow_neg,
    zpow_natCast]
  exact mul_inv_cancel₀ (by positivity)

/-- For nonnegative `c`, the two square-root factors of a branch multiply to `c`. -/
private theorem sqrt_cast_mul_sqrt_cast {c : ℝ} (hc : 0 ≤ c) :
    ((Real.sqrt c : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ) = ((c : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]

/-- Diagonal entries of the flag Kraus operator. -/
private theorem flagKraus_diag {n b : ℕ} (c : ℝ) (x : Fin n → Fin 2)
    (s : Prod (QutritString n) (BellHalf b)) :
    flagKraus c x s s = ((Real.sqrt c : ℝ) : ℂ) * (if stringFlags s.1 = x then (1 : ℂ) else 0) := by
  simp [flagKraus]

/-- Off-diagonal entries of the flag Kraus operator vanish. -/
private theorem flagKraus_eq_zero {n b : ℕ} (c : ℝ) (x : Fin n → Fin 2)
    (s a : Prod (QutritString n) (BellHalf b)) (h : s ≠ a) : flagKraus c x s a = 0 := by
  simp [flagKraus, h]

/-- The flag Kraus operator is symmetric. -/
private theorem flagKraus_symm {n b : ℕ} (c : ℝ) (x : Fin n → Fin 2)
    (s a : Prod (QutritString n) (BellHalf b)) :
    flagKraus c x s a = flagKraus c x a s := by
  by_cases h : s = a
  · subst h
    rfl
  · simp [flagKraus, h, Ne.symm h]

/-- The flag Kraus operator is real. -/
private theorem flagKraus_star {n b : ℕ} (c : ℝ) (x : Fin n → Fin 2)
    (s a : Prod (QutritString n) (BellHalf b)) :
    star (flagKraus c x s a) = flagKraus c x s a := by
  by_cases h : stringFlags a.1 = x ∧ s = a <;> simp [flagKraus, h]

/-- Entrywise action of one branch: `c` times the projection onto the flag sector. -/
private theorem flagBranch_apply {n b : ℕ} (c : ℝ) (hc : 0 ≤ c) (x : Fin n → Fin 2)
    (X : CMatrix (Prod (QutritString n) (BellHalf b)))
    (s s' : Prod (QutritString n) (BellHalf b)) :
    flagBranch c x X s s' =
      ((c : ℝ) : ℂ) * ((if stringFlags s.1 = x then (1 : ℂ) else 0) *
        (if stringFlags s'.1 = x then (1 : ℂ) else 0) * X s s') := by
  simp only [flagBranch, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.univ_punit, Finset.sum_singleton, Matrix.mul_apply, Matrix.conjTranspose_apply,
    flagKraus_star]
  rw [Finset.sum_eq_single s']
  · rw [Finset.sum_eq_single s]
    · rw [flagKraus_diag, flagKraus_diag]
      have hEq :
          (((Real.sqrt c : ℝ) : ℂ) * (if stringFlags s.1 = x then (1 : ℂ) else 0)) * X s s' *
            (((Real.sqrt c : ℝ) : ℂ) * (if stringFlags s'.1 = x then (1 : ℂ) else 0)) =
          (((Real.sqrt c : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ)) *
            ((if stringFlags s.1 = x then (1 : ℂ) else 0) *
              (if stringFlags s'.1 = x then (1 : ℂ) else 0) * X s s') := by
        ring
      rw [hEq, sqrt_cast_mul_sqrt_cast hc]
    · intro a _ ha
      rw [flagKraus_eq_zero c x s a (fun hca => ha hca.symm)]
      simp
    · simp
  · intro a _ ha
    rw [flagKraus_eq_zero c x s' a (fun hca => ha hca.symm)]
    simp
  · simp

/-- Entrywise `K†K` of the flag Kraus operator: `c` times the sector projector. -/
private theorem flagKraus_conjTranspose_mul_self_apply {n b : ℕ} (c : ℝ) (hc : 0 ≤ c)
    (x : Fin n → Fin 2) (a a' : Prod (QutritString n) (BellHalf b)) :
    (Matrix.conjTranspose (flagKraus (b := b) c x) * flagKraus (b := b) c x) a a' =
      ((c : ℝ) : ℂ) * (if stringFlags a.1 = x ∧ a = a' then (1 : ℂ) else 0) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flagKraus_star]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = a'
    · subst h
      rw [flagKraus_diag]
      have hEq :
          (((Real.sqrt c : ℝ) : ℂ) * (if stringFlags a.1 = x then (1 : ℂ) else 0)) *
            (((Real.sqrt c : ℝ) : ℂ) * (if stringFlags a.1 = x then (1 : ℂ) else 0)) =
          (((Real.sqrt c : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ)) *
            ((if stringFlags a.1 = x then (1 : ℂ) else 0) *
              (if stringFlags a.1 = x then (1 : ℂ) else 0)) := by
        ring
      rw [hEq, sqrt_cast_mul_sqrt_cast hc]
      by_cases hx : stringFlags a.1 = x <;> simp [hx]
    · rw [flagKraus_eq_zero c x a a' h]
      simp [h]
  · intro s _ hs
    rw [flagKraus_eq_zero c x s a hs]
    simp
  · simp

/-- The Kraus stack of all flag projectors is an isometry: `∑ x, P_x = 1`. -/
private theorem krausAdjoint_flagKraus_one {n b : ℕ} :
    MatrixMap.krausAdjoint (fun x : Fin n → Fin 2 => flagKraus (1 : ℝ) x)
      (1 : CMatrix (Prod (QutritString n) (BellHalf b))) = 1 := by
  ext a a'
  simp only [MatrixMap.krausAdjoint, Matrix.sum_apply, Matrix.mul_one, Matrix.one_apply,
    flagKraus_conjTranspose_mul_self_apply (1 : ℝ) (zero_le_one)]
  by_cases h : a = a'
  · rw [h]
    simp [Finset.sum_ite_eq]
  · simp [h]

/-- The flag pinching (dephasing) channel `X ↦ ∑ x, P_x X P_x`, where `P_x` is the
projector onto the flag sector `x` of Alice's qutrit string. This is the total channel
of the flag-reading instrument: reading the flags destroys coherences between distinct
flag sectors, so the total channel is this pinching, not the identity. -/
def flagPinching (n b : ℕ) :
    Channel (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b)) where
  map := MatrixMap.ofKraus (fun x : Fin n → Fin 2 => flagKraus (1 : ℝ) x)
  completelyPositive := MatrixMap.ofKraus_isCompletelyPositive _
  tracePreserving := MatrixMap.ofKraus_tracePreserving_of_krausAdjoint_one _
    krausAdjoint_flagKraus_one
  mapsPositive := MatrixMap.ofKraus_mapsPositive _

/-- The pinching channel is the sum of the unit-weight branches. -/
private theorem flagPinching_map_eq {n b : ℕ} :
    (flagPinching n b).map = ∑ x : Fin n → Fin 2, flagBranch (1 : ℝ) x := by
  refine LinearMap.ext fun X => ?_
  ext s s'
  simp only [flagPinching, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.sum_apply, Matrix.sum_apply, flagBranch, Fintype.univ_punit,
    Finset.sum_singleton]

/-- Sum of products of sector indicators. -/
private theorem sum_indicator_mul {n : ℕ} (f f' : Fin n → Fin 2) :
    (∑ x : Fin n → Fin 2, (if f = x then (1 : ℂ) else 0) * (if f' = x then (1 : ℂ) else 0)) =
      if f = f' then 1 else 0 := by
  by_cases h : f = f'
  · have key : (∑ x : Fin n → Fin 2, (if f = x then (1 : ℂ) else 0) *
        (if f' = x then (1 : ℂ) else 0)) =
        ∑ x : Fin n → Fin 2, (if f = x then (1 : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← h]
      by_cases hx : f = x <;> simp [hx]
    rw [key, Finset.sum_ite_eq]
    simp [h]
  · have hif : (if f = f' then (1 : ℂ) else 0) = 0 := by simp [h]
    rw [hif]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : f = x
    · have hne : f' ≠ x := fun hx' => h (hx.trans hx'.symm)
      simp [hx, hne]
    · simp [hx]

/-- Entrywise action of the pinching channel: it keeps the flag-block-diagonal part. -/
theorem flagPinching_apply {n b : ℕ} (X : CMatrix (Prod (QutritString n) (BellHalf b)))
    (s s' : Prod (QutritString n) (BellHalf b)) :
    (flagPinching n b).map X s s' = X s s' * (if stringFlags s.1 = stringFlags s'.1 then (1 : ℂ) else 0) := by
  rw [flagPinching_map_eq, LinearMap.sum_apply, Matrix.sum_apply]
  rw [Finset.sum_congr rfl (fun x _ => flagBranch_apply (1 : ℝ) (zero_le_one) x X s s')]
  simp only [Complex.ofReal_one, one_mul]
  rw [← Finset.sum_mul, sum_indicator_mul]
  ring

/-- On matrices that are block-diagonal with respect to the flag sectors (in particular
on the flagged inputs) the pinching channel acts as the identity. -/
theorem flagPinching_apply_of_flagBlockDiagonal {n b : ℕ}
    (X : CMatrix (Prod (QutritString n) (BellHalf b)))
    (hX : ∀ s s' : Prod (QutritString n) (BellHalf b),
      stringFlags s.1 ≠ stringFlags s'.1 → X s s' = 0) :
    (flagPinching n b).map X = X := by
  ext s s'
  rw [flagPinching_apply]
  by_cases h : stringFlags s.1 = stringFlags s'.1
  · simp [h]
  · rw [hX s s' h]
    simp [h]

/-- Each transition weight is at most one. -/
private theorem w_le_one {n : ℕ} (w : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hsum : ∀ x, ∑ y, w x y = 1) (x y : Fin n → Fin 2) :
    w x y ≤ 1 := by
  have h := Finset.single_le_sum (f := w x) (fun i _ => hw x i) (Finset.mem_univ y)
  rw [hsum x] at h
  exact h

/-- Entrywise action of the sum of all branches: the weight of the flag sector `x`
is `1` for every `x`, so only the sector indicators survive. -/
private theorem sum_flagBranch_apply {n b : ℕ} (w : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hsum : ∀ x, ∑ y, w x y = 1)
    (X : CMatrix (Prod (QutritString n) (BellHalf b)))
    (s s' : Prod (QutritString n) (BellHalf b)) :
    (∑ o : (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2),
        flagBranch (w o.1 o.2.1 * zWeight n) o.1 X s s') =
      X s s' * (if stringFlags s.1 = stringFlags s'.1 then (1 : ℂ) else 0) := by
  simp only [Fintype.sum_prod_type]
  have hterm : ∀ (x y z : Fin n → Fin 2),
      flagBranch (w (x, (y, z)).1 (x, (y, z)).2.1 * zWeight n) (x, (y, z)).1 X s s' =
        ((w x y * zWeight n : ℝ) : ℂ) *
          ((if stringFlags s.1 = x then (1 : ℂ) else 0) *
            (if stringFlags s'.1 = x then (1 : ℂ) else 0) * X s s') := by
    intro x y z
    exact flagBranch_apply _ (mul_nonneg (hw x y) (zWeight_nonneg n)) _ _ _ _
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ =>
    Finset.sum_congr rfl (fun z _ => hterm x y z)))]
  have stepA : ∀ (x y : Fin n → Fin 2) (Q : ℂ),
      (∑ _z : Fin n → Fin 2, ((w x y * zWeight n : ℝ) : ℂ) * Q) = ((w x y : ℝ) : ℂ) * Q := by
    intro x y Q
    have hz : ∀ z : Fin n → Fin 2, ((w x y * zWeight n : ℝ) : ℂ) * Q =
        ((w x y : ℝ) : ℂ) * (((zWeight n : ℝ) : ℂ) * Q) := by
      intro z
      rw [Complex.ofReal_mul]
      ring
    rw [Finset.sum_congr rfl (fun z _ => hz z), ← Finset.mul_sum, ← Finset.sum_mul,
      sum_zWeight_cast]
    simp
  have stepB : ∀ (x : Fin n → Fin 2) (Q : ℂ),
      (∑ y : Fin n → Fin 2, ((w x y : ℝ) : ℂ) * Q) = Q := by
    intro x Q
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum x]
    simp
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => stepA x y _))]
  rw [Finset.sum_congr rfl (fun x _ => stepB x _)]
  rw [← Finset.sum_mul, sum_indicator_mul]
  ring

/-- The Kraus effect `K†K = c • P_x` of one branch is at most the identity. -/
private theorem flagKraus_le_one {n b : ℕ} (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (x : Fin n → Fin 2) :
    MatrixMap.krausAdjoint (fun _ : Unit => flagKraus c x)
      (1 : CMatrix (Prod (QutritString n) (BellHalf b))) ≤ 1 := by
  rw [Matrix.le_iff]
  have hEq : (1 : CMatrix (Prod (QutritString n) (BellHalf b))) -
      MatrixMap.krausAdjoint (fun _ : Unit => flagKraus c x) 1 =
      Matrix.diagonal fun a => 1 - ((c : ℝ) : ℂ) * (if stringFlags a.1 = x then (1 : ℂ) else 0) := by
    ext a a'
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
      MatrixMap.krausAdjoint, Matrix.mul_one, Fintype.univ_punit, Finset.sum_singleton,
      flagKraus_conjTranspose_mul_self_apply c hc]
    by_cases h : stringFlags a.1 = x <;> by_cases h' : a = a' <;> simp [h, h']
  rw [hEq, Matrix.posSemidef_diagonal_iff]
  intro a
  by_cases h : stringFlags a.1 = x
  · simp only [h, ite_true, mul_one]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact_mod_cast sub_nonneg.mpr hc1
  · simp [h]

/-- A branch with weight in `[0, 1]` is trace-nonincreasing. -/
private theorem flagBranch_traceNonincreasing {n b : ℕ} (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (x : Fin n → Fin 2) :
    MatrixMap.IsTraceNonincreasing (flagBranch (b := b) c x) := by
  intro X hX
  simp only [flagBranch]
  have hdual := MatrixMap.ofKraus_trace_duality (fun _ : Unit => flagKraus c x) X
    (1 : CMatrix (Prod (QutritString n) (BellHalf b)))
  rw [Matrix.mul_one] at hdual
  rw [hdual]
  have hle := flagKraus_le_one (b := b) c hc hc1 x
  have h2 : 0 ≤ ((X * (1 - MatrixMap.krausAdjoint (fun _ : Unit => flagKraus c x) 1)).trace).re :=
    cMatrix_trace_mul_posSemidef_re_nonneg hX ((Matrix.le_iff).1 hle)
  have h1 : ((X * (1 - MatrixMap.krausAdjoint (fun _ : Unit => flagKraus c x) 1)).trace).re =
      X.trace.re - ((X * MatrixMap.krausAdjoint (fun _ : Unit => flagKraus c x) 1).trace).re := by
    simp [Matrix.mul_sub, Matrix.trace_sub]
  rw [h1] at h2
  linarith

/-- Alice's first instrument: read the flags `x`, then draw `y` with weight
`w x y` and the bit string `z` uniformly.

DEVIATION from the specification: the total channel is the flag pinching
`flagPinching n b`, not `Channel.idChannel _`. Each branch is `X ↦ c • P_x X P_x`
with `P_x` the projector onto flag sector `x`, so the sum of all branches is the
pinching `X ↦ ∑ x, P_x X P_x`, which vanishes on matrix units between distinct flag
sectors; see `flagChoiceInstrument_sum_ne_idChannel` below. On flag-block-diagonal
matrices (in particular on the flagged inputs) it coincides with the identity
(`flagPinching_apply_of_flagBlockDiagonal`). -/
def flagChoiceInstrument (n b : ℕ) (w : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hsum : ∀ x, ∑ y, w x y = 1) :
    FiniteInstrument (Prod (QutritString n) (BellHalf b))
      (Prod (QutritString n) (BellHalf b)) ((Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2)) where
  branch o := flagBranch (w o.1 o.2.1 * zWeight n) o.1
  branchTraceNonincreasingCP o :=
    { completelyPositive := MatrixMap.ofKraus_isCompletelyPositive _
      traceNonincreasing :=
        flagBranch_traceNonincreasing _ (mul_nonneg (hw o.1 o.2.1) (zWeight_nonneg n))
          ((mul_le_mul (w_le_one w hw hsum o.1 o.2.1) (zWeight_le_one n) (zWeight_nonneg n)
            (by norm_num)).trans_eq (mul_one 1)) o.1 }
  -- The specification had `total := Channel.idChannel _`, which cannot be proved
  -- (`flagChoiceInstrument_sum_ne_idChannel`); the honest total channel is the pinching.
  total := flagPinching n b
  sum_branch_eq_total := by
    refine LinearMap.ext fun X => ?_
    ext s s'
    rw [LinearMap.sum_apply, Matrix.sum_apply, sum_flagBranch_apply w hw hsum X s s',
      flagPinching_apply]

/-- The branches of `flagChoiceInstrument` are the flag branches. -/
theorem flagChoiceInstrument_branch {n b : ℕ} (w : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hsum : ∀ x, ∑ y, w x y = 1)
    (o : (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2)) :
    (flagChoiceInstrument n b w hw hsum).branch o = flagBranch (w o.1 o.2.1 * zWeight n) o.1 :=
  rfl

/-- The total channel of `flagChoiceInstrument` is the flag pinching. -/
theorem flagChoiceInstrument_total (n b : ℕ) (w : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hsum : ∀ x, ∑ y, w x y = 1) :
    (flagChoiceInstrument n b w hw hsum).total = flagPinching n b :=
  rfl

/-- Forgetting the outcome is the identity on flag-block-diagonal inputs. -/
theorem flagChoiceInstrument_sum_apply_of_flagBlockDiagonal {n b : ℕ}
    (w : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (hsum : ∀ x, ∑ y, w x y = 1) (X : CMatrix (Prod (QutritString n) (BellHalf b)))
    (hX : ∀ s s' : Prod (QutritString n) (BellHalf b),
      stringFlags s.1 ≠ stringFlags s'.1 → X s s' = 0) :
    (∑ o, (flagChoiceInstrument n b w hw hsum).branch o) X = X := by
  rw [LinearMap.sum_apply, FiniteInstrument.sum_branch_apply]
  show (flagChoiceInstrument n b w hw hsum).total.map X = X
  rw [flagChoiceInstrument_total]
  exact flagPinching_apply_of_flagBlockDiagonal X hX

/-- The specification's choice `total := Channel.idChannel _` is unprovable: whenever
`s` and `s'` lie in different flag sectors, the sum of the branches kills the matrix
unit `|s⟩⟨s'|` while the identity keeps it. -/
theorem flagChoiceInstrument_sum_ne_idChannel {n b : ℕ} (w : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hsum : ∀ x, ∑ y, w x y = 1)
    (s s' : Prod (QutritString n) (BellHalf b)) (h : stringFlags s.1 ≠ stringFlags s'.1) :
    (∑ o, (flagChoiceInstrument n b w hw hsum).branch o) ≠
      (Channel.idChannel (Prod (QutritString n) (BellHalf b))).map := by
  intro heq
  have h1 := congrArg (fun Φ => Φ (Matrix.single s s' (1 : ℂ)) s s') heq
  simp only [flagChoiceInstrument_branch, LinearMap.sum_apply, Matrix.sum_apply] at h1
  rw [sum_flagBranch_apply w hw hsum _ s s'] at h1
  have hif : (if stringFlags s.1 = stringFlags s'.1 then (1 : ℂ) else 0) = 0 := by simp [h]
  rw [hif, mul_zero] at h1
  simp only [Channel.idChannel, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.univ_punit, Finset.sum_singleton, Matrix.one_mul, Matrix.mul_one,
    Matrix.conjTranspose_one, Matrix.single_apply] at h1
  norm_num at h1

/-- The one-qutrit string of level `0` (flag `1`). -/
private def s0 : QutritString 1 := Prod.mk (0 : Fin 3) PUnit.unit

/-- The one-qutrit string of level `2` (flag `0`). -/
private def s2 : QutritString 1 := Prod.mk (2 : Fin 3) PUnit.unit

/-- There are basis states of Alice's register in different flag sectors (here for
`n = 1`, `b = 0`: level `0` has flag `1`, level `2` has flag `0`), so the counterexample
`flagChoiceInstrument_sum_ne_idChannel` applies to the instrument of the specification. -/
theorem exists_different_flags :
    ∃ s s' : Prod (QutritString 1) (BellHalf 0), stringFlags s.1 ≠ stringFlags s'.1 := by
  refine ⟨(s0, PUnit.unit), (s2, PUnit.unit), ?_⟩
  show stringFlags s0 ≠ stringFlags s2
  have h0 : stringFlags s0 = fun (_ : Fin 1) => (1 : Fin 2) := by
    funext t
    rw [Fin.fin_one_eq_zero t]
    rfl
  have h2 : stringFlags s2 = fun (_ : Fin 1) => (0 : Fin 2) := by
    funext t
    rw [Fin.fin_one_eq_zero t]
    rfl
  rw [h0, h2]
  decide

/-- The branch on a matrix unit, entrywise. -/
private theorem flagBranch_single_apply {n b : ℕ} (c : ℝ) (x : Fin n → Fin 2)
    (i i' u u' : Prod (QutritString n) (BellHalf b)) :
    flagBranch c x (Matrix.single i i' (1 : ℂ)) u u' =
      flagKraus c x i u * star (flagKraus c x i' u') := by
  simp only [flagBranch, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.univ_punit, Finset.sum_singleton, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.single_apply]
  rw [Finset.sum_eq_single i']
  · rw [Finset.sum_eq_single i]
    · simp
      rw [flagKraus_symm c x u i, flagKraus_symm c x u' i']
    · intro a _ ha
      have hne : i ≠ a := fun hca => ha hca.symm
      simp [hne]
    · simp
  · intro a _ ha
    have hne : i' ≠ a := fun hca => ha hca.symm
    have hz : (∑ j, flagKraus c x u j * (if i = j ∧ i' = a then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [hne]
    rw [hz, zero_mul]
  · simp

/-- The identity channel on a matrix unit, entrywise. -/
private theorem idChannel_single_apply {α : Type} [Fintype α] [DecidableEq α]
    (j j' u u' : α) :
    (Channel.idChannel α).map (Matrix.single j j' (1 : ℂ)) u u' =
      (if j = u ∧ j' = u' then (1 : ℂ) else 0) := by
  simp only [Channel.idChannel, MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.univ_punit, Finset.sum_singleton, Matrix.one_mul, Matrix.mul_one,
    Matrix.conjTranspose_one, Matrix.single_apply]

/-- Entrywise action of the Kronecker product of matrix maps. -/
private theorem kron_apply {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : MatrixMap a b) (Ψ : MatrixMap c d) (X : CMatrix (a × c))
    (u : b) (v : d) (u' : b) (v' : d) :
    MatrixMap.kron Φ Ψ X (u, v) (u', v') =
      ∑ j : c, ∑ j' : c, ∑ i : a, ∑ i' : a,
        X (i, j) (i', j') * Φ (Matrix.single i i' (1 : ℂ)) u u' *
          Ψ (Matrix.single j j' (1 : ℂ)) v v' := rfl

variable {n b : ℕ} (c : ℝ) (x : Fin n → Fin 2)

/-- T3c: the branch acts on Alice's register only. -/
theorem flagKraus_apply (Ψ : Prod (Prod (QutritString n) (BellHalf b))
      (Prod (QutritString n) (BellHalf b)) → ℂ)
    (s : Prod (QutritString n) (BellHalf b)) (t : Prod (QutritString n) (BellHalf b)) :
    (∑ a, flagKraus c x s a * Ψ (a, t)) =
      ((Real.sqrt c : ℝ) : ℂ) * (if stringFlags s.1 = x then Ψ (s, t) else 0) := by
  rw [Finset.sum_eq_single s]
  · simp [flagKraus]
  · intro a _ h
    have h' : s ≠ a := fun hc => h hc.symm
    simp [flagKraus, h']
  · simp

/-- T3e: on the flagged inputs the branch keeps only its own flag sector. -/
theorem flagKraus_flaggedBellAmp (x' : Fin n → Fin 2)
    (s t : Prod (QutritString n) (BellHalf b)) :
    (∑ a, flagKraus c x' s a * flaggedBellAmp n x b (a, t)) =
      if x' = x then ((Real.sqrt c : ℝ) : ℂ) * flaggedBellAmp n x b (s, t) else 0 := by
  rw [flagKraus_apply]
  by_cases h : x' = x
  · simp only [h, ite_true]
    by_cases h' : stringFlags s.1 = x
    · simp [h']
    · simp [flaggedBellAmp_eq, h']
  · by_cases h' : stringFlags s.1 = x'
    · rw [flaggedBellAmp_eq]
      have hne : stringFlags s.1 ≠ x := fun hc => h (h'.symm.trans hc)
      simp [hne]
    · simp [h', h]

/-- T3d: the branch tensored with the identity on Bob's register, on a cross matrix. -/
theorem prodIdRight_apply_cross (Ψ Ψ' : Prod (Prod (QutritString n) (BellHalf b))
      (Prod (QutritString n) (BellHalf b)) → ℂ) :
    MatrixMap.kron (flagBranch c x) (Channel.idChannel (Prod (QutritString n) (BellHalf b))).map
      (crossMatrix Ψ Ψ') =
      crossMatrix
        (fun p => ∑ a, flagKraus c x a p.1 * Ψ (a, p.2))
        (fun p => ∑ a, flagKraus c x a p.1 * Ψ' (a, p.2)) := by
  ext ⟨s, t⟩ ⟨s', t'⟩
  rw [kron_apply]
  simp only [crossMatrix, Matrix.of_apply, flagBranch_single_apply, idChannel_single_apply,
    ← Finset.sum_mul]
  rw [Finset.sum_eq_single t]
  · rw [Finset.sum_eq_single t']
    · simp only [true_and, ite_true, mul_one]
      rw [star_sum (R := ℂ), Finset.sum_mul_sum (R := ℂ)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
      rw [star_mul]
      ring
    · intro j _ hj
      simp [hj]
    · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- The flagged input is block-diagonal with respect to Alice's flag sectors. -/
theorem crossMatrix_flaggedBellAmp_flagBlockDiagonal (n : ℕ) (x : Fin n → Fin 2) (b : ℕ) :
    ∀ p p' : Prod (Prod (QutritString n) (BellHalf b)) (Prod (QutritString n) (BellHalf b)),
      stringFlags p.1.1 ≠ stringFlags p'.1.1 →
        crossMatrix (flaggedBellAmp n x b) (flaggedBellAmp n x b) p p' = 0 := by
  intro p p' h
  simp only [crossMatrix, Matrix.of_apply]
  rw [flaggedBellAmp_eq, flaggedBellAmp_eq]
  by_cases h1 : stringFlags p.1.1 = x
  · have h2 : stringFlags p'.1.1 ≠ x := fun hc => h (h1.trans hc.symm)
    simp [h2]
  · simp [h1]

/-- The pinching tensored with the identity on Bob's register is the identity on
operators that are block-diagonal with respect to Alice's flag sectors (such as the
flagged input). -/
theorem kron_flagPinching_idChannel_apply_of_flagBlockDiagonal {n b : ℕ}
    (X : CMatrix (Prod (Prod (QutritString n) (BellHalf b))
      (Prod (QutritString n) (BellHalf b))))
    (hX : ∀ p p' : Prod (Prod (QutritString n) (BellHalf b))
        (Prod (QutritString n) (BellHalf b)),
      stringFlags p.1.1 ≠ stringFlags p'.1.1 → X p p' = 0) :
    MatrixMap.kron (flagPinching n b).map
        (Channel.idChannel (Prod (QutritString n) (BellHalf b))).map X = X := by
  ext ⟨s, t⟩ ⟨s', t'⟩
  rw [kron_apply]
  simp only [flagPinching_apply, Matrix.single_apply, idChannel_single_apply, ← Finset.sum_mul]
  rw [Finset.sum_eq_single t]
  · rw [Finset.sum_eq_single t']
    · simp only [true_and, ite_true, mul_one]
      by_cases hf : stringFlags s.1 = stringFlags s'.1
      · simp only [hf, ite_true, mul_one]
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single s']
          · simp
          · intro i' _ hi'
            simp [hi']
          · simp
        · intro i _ hi
          apply Finset.sum_eq_zero
          intro i' _
          simp [hi]
        · simp
      · rw [hX (s, t) (s', t') hf]
        simp [hf]
    · intro j _ hj
      simp [hj]
    · simp
  · intro j _ hj
    simp [hj]
  · simp

end

end Decoupling.LOCC
