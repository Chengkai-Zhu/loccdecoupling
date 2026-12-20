import Decoupling.LOCC.RotationGateExponential

/-!
# Quantitative Lie product formula for Hermitian involutions

This module proves the Lie–Trotter part of the explicit `hLie` hypothesis of
`Decoupling.LOCC.simulation_by_LOCC` (issue #17, step 1 of Lemma `sm:lem:simulation`)
for a Hamiltonian that is already presented as a real combination of tensors of
Hermitian involutions:

`K = ∑ i, c i • (A i ⊗ B i)` with `A iᴴ = A i`, `A i² = 1`, `B iᴴ = B i`, `B i² = 1`.

The main theorem `exists_gateProduct_approx_exp` produces a finite list of rotation gates
with involution factors, total absolute angle **exactly** `∑ i, |c i|`, whose
product approximates `NormedSpace.exp (I • K)` to any prescribed error `δ > 0`, written in
the Loewner form `(P - e^{iK})ᴴ (P - e^{iK}) ≤ δ² • 1` of `hLie`.

Mathlib has no Lie–Trotter product formula, and no remainder estimates for the exponential
series of a general normed algebra (it has them for `ℂ` and `ℝ`, for example
`Complex.norm_exp_sub_sum_le_exp_norm_sub_sum` and `Real.norm_exp_sub_one_sub_id_le`);
all of it is proved here:

* remainder estimates `‖exp x - ∑_{k<n} x^k/k!‖ ≤ e^{‖x‖} - ∑_{k<n} ‖x‖^k/k!` in a unital
  C⋆-ring (`norm_exp_sub_sum_le_exp_norm_sub_sum` and its instances at `n = 0, 1, 2`);
* the quantitative product formula `‖∏ exp x_i - exp (∑ x_i)‖ ≤ T² e^T` with `T = ∑ ‖x_i‖`
  (`norm_expProd_sub_exp_le`), unconditional (no smallness hypothesis);
* the telescoping power estimate `‖S^N - E^N‖ ≤ N K^(N-1) ‖S - E‖` for `‖S‖, ‖E‖ ≤ K`
  (`norm_pow_sub_pow_le`);
* the bridge from the operator norm to the Loewner order
  (`conjTranspose_mul_self_le_of_norm_le`), through the C⋆-algebra structure of matrices.

**Number of rounds and error bound.** With `s = ∑ i, |c i|` and `N := max 1 ⌈s² e^s / δ⌉₊`
rounds of the `m` gates with angles `c i / N`, the total angle is exactly `s` and
`‖P - e^{iK}‖ ≤ s² e^s / N ≤ δ`. The proof covers `m = 0`, vanishing coefficients, large
`δ` and empty local types uniformly (the trivial ring case is handled by avoiding
`NormOneClass`, which fails for matrices on an empty index type).

**Order of the gates.** Each round's gate list is the index list reversed, so the gate of
index `m - 1` is applied first (`gateProduct` multiplies the head of a list on the right)
and `gateProduct round = rotationGate (c 0 / N) (A 0) (B 0) * ⋯ *
rotationGate (c (m-1) / N) (A (m-1)) (B (m-1))` as a matrix product. The full list is that
round repeated `N` times; a downstream consumer (the adaptive protocol, issues #39–#41)
reads it as the physical gate order.

The involution expansion (`Decoupling/LOCC/GateSimulationInvolution.lean`) and the adaptive
protocol (issues #39–#41) are not part of this module; it does not close issue #17.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator

open QIT

namespace Decoupling.LOCC

noncomputable section

/-! ## Remainder estimates for the exponential series in a C⋆-ring -/

section Generic

variable {𝔸 : Type*} [NormedRing 𝔸] [StarRing 𝔸] [CStarRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
/-- `‖1‖ ≤ 1` in a `C⋆`-ring, without a `NormOneClass` assumption (which would fail for the
trivial ring of matrices on an empty index type). -/
private theorem norm_one_le' : ‖(1 : 𝔸)‖ ≤ 1 := by
  have h : ‖(1 : 𝔸)‖ = ‖(1 : 𝔸)‖ * ‖(1 : 𝔸)‖ := by
    simpa using (CStarRing.norm_star_mul_self (x := (1 : 𝔸)))
  nlinarith [sq_nonneg (‖(1 : 𝔸)‖ - 1)]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
/-- `‖x ^ k‖ ≤ ‖x‖ ^ k` in a `C⋆`-ring. -/
private theorem norm_pow_le' (x : 𝔸) (k : ℕ) : ‖x ^ k‖ ≤ ‖x‖ ^ k := by
  induction k with
  | zero => simpa using norm_one_le'
  | succ k ih =>
      calc ‖x ^ (k + 1)‖ = ‖x ^ k * x‖ := by rw [pow_succ]
        _ ≤ ‖x ^ k‖ * ‖x‖ := norm_mul_le _ _
        _ ≤ ‖x‖ ^ k * ‖x‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg x)
        _ = ‖x‖ ^ (k + 1) := by rw [pow_succ]

omit [StarRing 𝔸] [CStarRing 𝔸] [CompleteSpace 𝔸] in
/-- The real exponential series, as a summable family. -/
private theorem hasSum_exp_series_real (r : ℝ) :
    HasSum (fun k => r ^ k / (Nat.factorial k : ℝ)) (Real.exp r) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) r
  rw [Real.exp_eq_exp_ℝ]
  simpa only [smul_eq_mul, div_eq_inv_mul] using h

omit [StarRing 𝔸] [CStarRing 𝔸] [CompleteSpace 𝔸] in
/-- The tail of the real exponential series. -/
private theorem hasSum_exp_series_real_tail (r : ℝ) (n : ℕ) :
    HasSum (fun k => r ^ (k + n) / (Nat.factorial (k + n) : ℝ))
      (Real.exp r - ∑ k ∈ Finset.range n, r ^ k / (Nat.factorial k : ℝ)) := by
  refine (hasSum_nat_add_iff (f := fun j => r ^ j / (Nat.factorial j : ℝ))
    (g := Real.exp r - ∑ k ∈ Finset.range n, r ^ k / (Nat.factorial k : ℝ)) n).mpr ?_
  rw [sub_add_cancel]
  exact hasSum_exp_series_real r

omit [StarRing 𝔸] [CStarRing 𝔸] in
/-- The tail of the exponential series in `𝔸`. -/
private theorem hasSum_exp_series_tail (x : 𝔸) (n : ℕ) :
    HasSum (fun k => ((Nat.factorial (k + n) : ℝ)⁻¹) • x ^ (k + n))
      (NormedSpace.exp x - ∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • x ^ k) := by
  refine (hasSum_nat_add_iff (f := fun j => ((Nat.factorial j : ℝ)⁻¹) • x ^ j)
    (g := NormedSpace.exp x - ∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • x ^ k)
    n).mpr ?_
  rw [sub_add_cancel]
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x

/-- **Remainder of the exponential series.** The error of the partial sum of order `n` is at
most the corresponding tail of the real exponential series at `‖x‖`. -/
theorem norm_exp_sub_sum_le_exp_norm_sub_sum (x : 𝔸) (n : ℕ) :
    ‖NormedSpace.exp x - ∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • x ^ k‖ ≤
      Real.exp ‖x‖ - ∑ k ∈ Finset.range n, ‖x‖ ^ k / (Nat.factorial k : ℝ) := by
  refine HasSum.norm_le_of_bounded (hasSum_exp_series_tail x n)
    (hasSum_exp_series_real_tail ‖x‖ n) fun k => ?_
  rw [norm_smul, norm_inv, norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le' x (k + n)) (by positivity)

/-- `‖exp x‖ ≤ exp ‖x‖`. -/
theorem norm_exp_le_exp_norm (x : 𝔸) : ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  have h := norm_exp_sub_sum_le_exp_norm_sub_sum x 0
  simpa using h

/-- `‖exp x - 1‖ ≤ exp ‖x‖ - 1`. -/
theorem norm_exp_sub_one_le (x : 𝔸) : ‖NormedSpace.exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
  have h := norm_exp_sub_sum_le_exp_norm_sub_sum x 1
  simpa using h

/-- `‖exp x - 1 - x‖ ≤ exp ‖x‖ - 1 - ‖x‖`. -/
theorem norm_exp_sub_one_sub_le (x : 𝔸) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ Real.exp ‖x‖ - 1 - ‖x‖ := by
  have h := norm_exp_sub_sum_le_exp_norm_sub_sum x 2
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, div_one,
    sub_add_eq_sub_sub] using h

omit [StarRing 𝔸] [CStarRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
/-- The second-order remainder of the real exponential: `exp r - 1 - r ≤ r² exp r / 2`. -/
private theorem real_exp_sub_one_sub_le {r : ℝ} (hr : 0 ≤ r) :
    Real.exp r - 1 - r ≤ r ^ 2 * Real.exp r / 2 := by
  have h2 : HasSum (fun k => r ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) (Real.exp r - 1 - r) := by
    have h := hasSum_exp_series_real_tail r 2
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, div_one, pow_zero, pow_one, sub_add_eq_sub_sub] using h
  have hmul : HasSum (fun k => (r ^ 2 / 2) * (r ^ k / (Nat.factorial k : ℝ)))
      (r ^ 2 * Real.exp r / 2) := by
    convert (hasSum_exp_series_real r).mul_left (r ^ 2 / 2) using 1
    ring
  refine hasSum_le (fun k => ?_) h2 hmul
  have hfact : 2 * (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := by
    have h : 2 ≤ (k + 2) * (k + 1) := by nlinarith
    calc 2 * (Nat.factorial k : ℝ)
        ≤ ((k + 2) * (k + 1) : ℕ) * (Nat.factorial k : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_right (Nat.factorial k) h
      _ = (Nat.factorial (k + 2) : ℝ) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  calc r ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)
      = (r ^ k * r ^ 2) / (Nat.factorial (k + 2) : ℝ) := by rw [pow_add]
    _ ≤ (r ^ k * r ^ 2) / (2 * (Nat.factorial k : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfact
    _ = (r ^ 2 / 2) * (r ^ k / (Nat.factorial k : ℝ)) := by ring

/-- Second-order remainder: `‖exp x - 1 - x‖ ≤ ½ ‖x‖² exp ‖x‖`. -/
theorem norm_exp_sub_one_sub_le' (x : 𝔸) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ / 2 :=
  le_trans (norm_exp_sub_one_sub_le x) (real_exp_sub_one_sub_le (norm_nonneg x))

/-! ## The quantitative Lie product formula -/

omit [StarRing 𝔸] [CStarRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
/-- A list sum of norms is nonnegative. -/
private theorem norm_list_sum_nonneg (xs : List 𝔸) : 0 ≤ (xs.map norm).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact add_nonneg (norm_nonneg x) ih

omit [StarRing 𝔸] [CStarRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
/-- The norm of a list sum is at most the sum of the norms. -/
private theorem norm_listSum_le (xs : List 𝔸) : ‖xs.sum‖ ≤ (xs.map norm).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.sum_cons, List.map_cons, List.sum_cons]
      exact le_trans (norm_add_le x xs.sum) (add_le_add (le_refl _) ih)

/-- First bracket: the product of the exponentials of a list is second-order close to
`1 + ∑`, measured by `exp T - 1 - T`. -/
private theorem expProd_sub_one_sub_sum_le (xs : List 𝔸) :
    ‖(xs.map NormedSpace.exp).prod - 1 - xs.sum‖ ≤
      Real.exp ((xs.map norm).sum) - 1 - (xs.map norm).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hkey : (NormedSpace.exp x * (xs.map NormedSpace.exp).prod) - 1 - (x + xs.sum) =
          NormedSpace.exp x * ((xs.map NormedSpace.exp).prod - 1 - xs.sum) +
            (NormedSpace.exp x - 1 - x) + (NormedSpace.exp x - 1) * xs.sum := by
        noncomm_ring
      rw [List.map_cons, List.prod_cons, List.sum_cons, hkey]
      have ht : 0 ≤ ‖x‖ := norm_nonneg x
      calc ‖NormedSpace.exp x * ((xs.map NormedSpace.exp).prod - 1 - xs.sum) +
            (NormedSpace.exp x - 1 - x) + (NormedSpace.exp x - 1) * xs.sum‖
          ≤ ‖NormedSpace.exp x * ((xs.map NormedSpace.exp).prod - 1 - xs.sum)‖ +
              ‖NormedSpace.exp x - 1 - x‖ + ‖(NormedSpace.exp x - 1) * xs.sum‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
        _ ≤ Real.exp ‖x‖ * ‖(xs.map NormedSpace.exp).prod - 1 - xs.sum‖ +
              ‖NormedSpace.exp x - 1 - x‖ + (Real.exp ‖x‖ - 1) * ‖xs.sum‖ := by
            refine add_le_add (add_le_add ?_ (le_refl _)) ?_
            · exact le_trans (norm_mul_le _ _)
                (mul_le_mul_of_nonneg_right (norm_exp_le_exp_norm x) (norm_nonneg _))
            · exact le_trans (norm_mul_le _ _)
                (mul_le_mul_of_nonneg_right (norm_exp_sub_one_le x) (norm_nonneg _))
        _ ≤ Real.exp ‖x‖ * (Real.exp ((xs.map norm).sum) - 1 - (xs.map norm).sum) +
              (Real.exp ‖x‖ - 1 - ‖x‖) + (Real.exp ‖x‖ - 1) * (xs.map norm).sum := by
            refine add_le_add (add_le_add ?_ (norm_exp_sub_one_sub_le x)) ?_
            · exact mul_le_mul_of_nonneg_left ih (Real.exp_pos ‖x‖).le
            · exact mul_le_mul_of_nonneg_left (norm_listSum_le xs)
                (sub_nonneg.mpr (Real.one_le_exp ht))
        _ = Real.exp (‖x‖ + (xs.map norm).sum) - 1 - (‖x‖ + (xs.map norm).sum) := by
            rw [Real.exp_add]; ring

/-- **Quantitative Lie product formula.** The product of the exponentials of a finite list of
elements of a unital C⋆-ring is within `T² exp T` of the exponential of their sum, where
`T = ∑ ‖x i‖`. No smallness hypothesis is needed. -/
theorem norm_expProd_sub_exp_le (xs : List 𝔸) :
    ‖(xs.map NormedSpace.exp).prod - NormedSpace.exp xs.sum‖ ≤
      ((xs.map norm).sum) ^ 2 * Real.exp ((xs.map norm).sum) := by
  have hT : 0 ≤ (xs.map norm).sum := norm_list_sum_nonneg xs
  have hS : ‖xs.sum‖ ≤ (xs.map norm).sum := norm_listSum_le xs
  have h1 : Real.exp ((xs.map norm).sum) - 1 - (xs.map norm).sum ≤
      ((xs.map norm).sum) ^ 2 * Real.exp ((xs.map norm).sum) / 2 := real_exp_sub_one_sub_le hT
  have h2 : ‖NormedSpace.exp xs.sum - 1 - xs.sum‖ ≤
      ((xs.map norm).sum) ^ 2 * Real.exp ((xs.map norm).sum) / 2 := by
    refine le_trans (norm_exp_sub_one_sub_le' xs.sum) ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg xs.sum) hS 2) (Real.exp_le_exp.mpr hS)
        (Real.exp_pos _).le (pow_nonneg hT 2)) (by norm_num)
  have h3 := expProd_sub_one_sub_sum_le xs
  have hid : (xs.map NormedSpace.exp).prod - NormedSpace.exp xs.sum =
      ((xs.map NormedSpace.exp).prod - 1 - xs.sum) -
        (NormedSpace.exp xs.sum - 1 - xs.sum) := by abel
  have h4 : ‖(xs.map NormedSpace.exp).prod - NormedSpace.exp xs.sum‖
      ≤ ‖(xs.map NormedSpace.exp).prod - 1 - xs.sum‖ +
        ‖NormedSpace.exp xs.sum - 1 - xs.sum‖ := by
    rw [hid]
    exact norm_sub_le _ _
  linarith

/-- The product of the exponentials of a list has norm at most `exp T`, `T = ∑ ‖x i‖`. -/
private theorem norm_expProd_le (xs : List 𝔸) :
    ‖(xs.map NormedSpace.exp).prod‖ ≤ Real.exp ((xs.map norm).sum) := by
  induction xs with
  | nil => simpa using norm_one_le'
  | cons x xs ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, Real.exp_add]
      calc ‖NormedSpace.exp x * (xs.map NormedSpace.exp).prod‖
          ≤ ‖NormedSpace.exp x‖ * ‖(xs.map NormedSpace.exp).prod‖ := norm_mul_le _ _
        _ ≤ Real.exp ‖x‖ * Real.exp ((xs.map norm).sum) :=
            mul_le_mul (norm_exp_le_exp_norm x) ih (norm_nonneg _) (Real.exp_pos _).le

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
/-- **Telescoping power estimate.** If `‖S‖, ‖E‖ ≤ K` with `0 ≤ K`, then
`‖S ^ N - E ^ N‖ ≤ N K ^ (N - 1) ‖S - E‖`. -/
theorem norm_pow_sub_pow_le (S E : 𝔸) {K : ℝ} (hK : 0 ≤ K) (hS : ‖S‖ ≤ K) (hE : ‖E‖ ≤ K)
    (N : ℕ) : ‖S ^ N - E ^ N‖ ≤ N * K ^ (N - 1) * ‖S - E‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
      show ‖S ^ (N + 1) - E ^ (N + 1)‖ ≤ ((N + 1 : ℕ) : ℝ) * K ^ (N + 1 - 1) * ‖S - E‖
      rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      have hsplit : S ^ (N + 1) - E ^ (N + 1) = (S ^ N - E ^ N) * E + S ^ N * (S - E) := by
        rw [pow_succ, pow_succ]; noncomm_ring
      have hSN : ‖S ^ N‖ ≤ K ^ N :=
        le_trans (norm_pow_le' S N) (pow_le_pow_left₀ (norm_nonneg S) hS N)
      have hkey : N * K ^ (N - 1) * K + K ^ N = (N + 1) * K ^ N := by
        cases N with
        | zero => simp
        | succ N => rw [Nat.add_sub_cancel, pow_succ]; ring
      rw [hsplit]
      calc ‖(S ^ N - E ^ N) * E + S ^ N * (S - E)‖
          ≤ ‖(S ^ N - E ^ N) * E‖ + ‖S ^ N * (S - E)‖ := norm_add_le _ _
        _ ≤ ‖S ^ N - E ^ N‖ * ‖E‖ + ‖S ^ N‖ * ‖S - E‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ (N * K ^ (N - 1) * ‖S - E‖) * K + K ^ N * ‖S - E‖ := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_right hSN (norm_nonneg _))
            exact mul_le_mul ih hE (norm_nonneg E)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hK _)) (norm_nonneg _))
        _ = (N * K ^ (N - 1) * K + K ^ N) * ‖S - E‖ := by ring
        _ = (N + 1) * K ^ N * ‖S - E‖ := by rw [hkey]

end Generic

/-! ## From the operator norm to the Loewner order -/

/-- **Operator norm to Loewner order.** For a complex matrix `A` with `‖A‖ ≤ r` (`r ≥ 0`,
operator norm) one has `Aᴴ A ≤ r² • 1` in the Loewner order. This is the bridge used to
convert the norm estimates above into the form of `hLie`. -/
theorem conjTranspose_mul_self_le_of_norm_le {s : Type} [Fintype s] [DecidableEq s]
    (A : CMatrix s) {r : ℝ} (hr : 0 ≤ r) (hA : ‖A‖ ≤ r) :
    Aᴴ * A ≤ (r ^ 2 : ℝ) • (1 : CMatrix s) := by
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self A
  have h3 : ‖Aᴴ * A‖ ≤ r ^ 2 := by
    rw [Matrix.l2_opNorm_conjTranspose_mul_self A, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg A) hA 2
  have h4 : Aᴴ * A ≤ (algebraMap ℝ (CMatrix s)) (r ^ 2) :=
    (CStarAlgebra.norm_le_iff_le_algebraMap (Aᴴ * A) (pow_nonneg hr 2) hpsd.nonneg).mp h3
  rw [Algebra.algebraMap_eq_smul_one] at h4
  exact h4

/-! ## Gate lists: bookkeeping for `gateProduct` and `gateAngleSum` -/

section Gates

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private theorem gateProduct_append (l₁ l₂ : List (Gate a b)) :
    gateProduct (l₁ ++ l₂) = gateProduct l₂ * gateProduct l₁ := by
  induction l₁ with
  | nil => simp [gateProduct]
  | cons g l ih => simp [gateProduct, ih, Matrix.mul_assoc]

private theorem gateProduct_replicate_flatten (N : ℕ) (l : List (Gate a b)) :
    gateProduct ((List.replicate N l).flatten) = gateProduct l ^ N := by
  induction N with
  | zero => simp [gateProduct]
  | succ N ih =>
      rw [List.replicate_succ, List.flatten_cons, gateProduct_append, ih, pow_succ]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
private theorem gateAngleSum_append (l₁ l₂ : List (Gate a b)) :
    gateAngleSum (l₁ ++ l₂) = gateAngleSum l₁ + gateAngleSum l₂ := by
  induction l₁ with
  | nil => simp [gateAngleSum]
  | cons g l ih => simp [gateAngleSum, ih, add_assoc]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
private theorem gateAngleSum_replicate_flatten (N : ℕ) (l : List (Gate a b)) :
    gateAngleSum ((List.replicate N l).flatten) = N * gateAngleSum l := by
  induction N with
  | zero => simp [gateAngleSum]
  | succ N ih =>
      rw [List.replicate_succ, List.flatten_cons, gateAngleSum_append, ih]
      push_cast
      ring

/-- `gateProduct` is the ordered list product of the rotation gates, in reverse order: the
head of the list acts first, hence sits rightmost. -/
private theorem gateProduct_map {ι : Type} (l : List ι) (g : ι → Gate a b) :
    gateProduct (List.map g l) =
      (List.map (fun x => rotationGate (g x).1 (g x).2.1 (g x).2.2) l).reverse.prod := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      simp only [List.map_cons, gateProduct, ih, List.reverse_cons, List.prod_append,
        List.prod_singleton]

/-- `gateProduct` of the reversal of a list is the ordered list product of its gates. -/
private theorem gateProduct_reverse_map {ι : Type} (l : List ι) (g : ι → Gate a b) :
    gateProduct (List.map g l |>.reverse) =
      (List.map (fun x => rotationGate (g x).1 (g x).2.1 (g x).2.2) l).prod := by
  rw [← List.map_reverse, gateProduct_map, List.map_reverse, List.reverse_reverse]

/-- `gateProduct` of the reversal of a list indexed by `Fin n`, as an ordered list product
in index order. -/
private theorem gateProduct_reverse_ofFn (n : ℕ) (g : Fin n → Gate a b) :
    gateProduct ((List.ofFn g).reverse) =
      (List.ofFn fun i => rotationGate (g i).1 (g i).2.1 (g i).2.2).prod := by
  rw [List.ofFn_eq_map, gateProduct_reverse_map, ← List.ofFn_eq_map]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- Congruence for ordered list products indexed by `Fin n` (matrices do not form a
commutative monoid, so this replaces `Finset.prod_congr`). -/
private theorem listProd_ofFn_congr {α : Type} [Monoid α] {n : ℕ} {f g : Fin n → α}
    (h : ∀ i, f i = g i) : (List.ofFn f).prod = (List.ofFn g).prod := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_congr_left (fun x _ => h x)]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
private theorem gateAngleSum_map {ι : Type} (l : List ι) (g : ι → Gate a b) :
    gateAngleSum (List.map g l) = (List.map (fun x => |(g x).1|) l).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [gateAngleSum, ih]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- `gateAngleSum` of the reversal of a list indexed by `Fin n`. -/
private theorem gateAngleSum_reverse_ofFn (n : ℕ) (g : Fin n → Gate a b) :
    gateAngleSum ((List.ofFn g).reverse) = ∑ i, |(g i).1| := by
  rw [List.ofFn_eq_map, ← List.map_reverse, gateAngleSum_map, List.map_reverse,
    List.sum_reverse, ← List.ofFn_eq_map, List.sum_ofFn]

/-- A Hermitian involution tensored with a Hermitian involution has operator norm at most
one (also on empty index types, where the norm is `0`). -/
private theorem kronecker_involution_norm_le (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    ‖Matrix.kronecker A B‖ ≤ 1 := by
  have hA' : Aᴴ = A := hA
  have hB' : Bᴴ = B := hB
  have hKh : (Matrix.kronecker A B)ᴴ = Matrix.kronecker A B := by
    simp only [Matrix.kronecker]
    rw [Matrix.conjTranspose_kronecker, hA', hB']
  have hK2 : Matrix.kronecker A B * Matrix.kronecker A B = 1 := by
    simp only [Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, hA2, hB2, Matrix.one_kronecker_one]
  have h1 : ‖(Matrix.kronecker A B)ᴴ * Matrix.kronecker A B‖ =
      ‖Matrix.kronecker A B‖ * ‖Matrix.kronecker A B‖ := Matrix.l2_opNorm_conjTranspose_mul_self _
  rw [hKh, hK2, ← sq] at h1
  have h2 : ‖Matrix.kronecker A B‖ ^ 2 ≤ 1 := by
    rw [← h1]; exact norm_one_le'
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h2

end Gates

/-! ## The main theorem -/

/-- **Quantitative Lie product formula for Hermitian involutions.** Let
`K = ∑ i, c i • (A i ⊗ B i)` be a real combination of tensors of Hermitian involutions and
`0 < δ`. Then there is a finite list of rotation gates with Hermitian-involution factors
whose total absolute angle is at most `∑ i, |c i|` (exactly: it equals that sum) and whose
product `P` satisfies `‖P - e^{iK}‖ ≤ δ`, written in the Loewner form
`(P - e^{iK})ᴴ (P - e^{iK}) ≤ δ² • 1` of the `hLie` hypothesis of `simulation_by_LOCC`.

The gates are `N := max 1 ⌈s² e^s / δ⌉₊` rounds (with `s = ∑ i, |c i|`) of the `m` gates
with angles `c i / N`, and the error is at most `s² e^s / N ≤ δ`.

Each round's gate list is the index list reversed, so the gate of index `m - 1` is applied
first and `gateProduct round = rotationGate (c 0 / N) (A 0) (B 0) * ⋯ *
rotationGate (c (m-1) / N) (A (m-1)) (B (m-1))` as a matrix product; `gates` is that round
repeated `N` times. A downstream consumer (the adaptive protocol, issues #39–#41) reads
`gates` as the physical gate order. -/
theorem exists_gateProduct_approx_exp (a b : Type) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (m : ℕ) (c : Fin m → ℝ) (A : Fin m → CMatrix a)
    (B : Fin m → CMatrix b)
    (hinv : ∀ i, (A i).IsHermitian ∧ A i * A i = 1 ∧ (B i).IsHermitian ∧ B i * B i = 1)
    (K : CMatrix (a × b)) (hK : K = ∑ i, (c i : ℂ) • Matrix.kronecker (A i) (B i))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ gates : List (Gate a b),
      (∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
        (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) ∧
      gateAngleSum gates ≤ ∑ i, |c i| ∧
      (gateProduct gates - NormedSpace.exp (Complex.I • K))ᴴ *
          (gateProduct gates - NormedSpace.exp (Complex.I • K)) ≤
        (δ ^ 2 : ℝ) • (1 : CMatrix (a × b)) := by
  classical
  -- the total absolute angle `s` and the number of rounds `N`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ∑ i, |c i| := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = max 1 ⌈s ^ 2 * Real.exp s / δ⌉₊ := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hN]; exact le_max_left _ _
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hNbound : s ^ 2 * Real.exp s / δ ≤ (N : ℝ) := by
    rw [hN]
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
  -- the generators of one round and the one-round list of gates
  obtain ⟨xs, hxs⟩ : ∃ xs : List (CMatrix (a × b)),
      xs = List.ofFn fun i : Fin m =>
        (Complex.I * ((c i / (N : ℝ) : ℝ) : ℂ)) • Matrix.kronecker (A i) (B i) := ⟨_, rfl⟩
  -- the gates of one round: the index list reversed, so index m - 1 is applied first
  obtain ⟨round, hround⟩ : ∃ round : List (Gate a b),
      round = (List.ofFn fun i : Fin m => (c i / (N : ℝ), A i, B i)).reverse := ⟨_, rfl⟩
  obtain ⟨gates, hgates⟩ : ∃ gates : List (Gate a b),
      gates = (List.replicate N round).flatten := ⟨_, rfl⟩
  -- `T`: the total norm of the generators of one round
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = (xs.map norm).sum := ⟨_, rfl⟩
  -- `E`: the one-round exponential, `S`: the one-round product
  set E : CMatrix (a × b) := NormedSpace.exp xs.sum with hE
  -- the sum of the generators is `I/N • K`
  have hsum : xs.sum = (Complex.I / (N : ℂ)) • K := by
    rw [hxs, List.sum_ofFn, hK, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcoeff : (Complex.I * ((c i / (N : ℝ) : ℝ) : ℂ)) =
        (Complex.I / (N : ℂ)) * (c i : ℂ) := by
      push_cast
      ring
    rw [hcoeff, smul_smul]
  -- the one-round product is the product of the exponentials
  have hprod : gateProduct round = (xs.map NormedSpace.exp).prod := by
    rw [hround, gateProduct_reverse_ofFn, hxs, List.map_ofFn]
    refine listProd_ofFn_congr fun i => ?_
    simp only [Function.comp_apply]
    rw [rotationGate_eq_exp _ _ _ _ _ (hinv i).2.1 (hinv i).2.2.2]
  -- `T ≤ s / N`
  have hT0 : 0 ≤ T := by
    rw [hTdef]; exact norm_list_sum_nonneg xs
  have hT : T ≤ s / (N : ℝ) := by
    rw [hTdef, hxs, List.map_ofFn, List.sum_ofFn, hs, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Function.comp_apply]
    have habs : |((N : ℝ))| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
    rw [norm_smul, Complex.norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_div, one_mul, habs]
    exact mul_le_of_le_one_right (by positivity) (kronecker_involution_norm_le _ _ (hinv i).1
      (hinv i).2.1 (hinv i).2.2.1 (hinv i).2.2.2)
  -- norm bounds for `S` and `E`
  have hSnorm : ‖gateProduct round‖ ≤ Real.exp T := by
    rw [hprod, hTdef]; exact norm_expProd_le xs
  have hEnorm : ‖E‖ ≤ Real.exp T := by
    rw [hE]
    refine le_trans (norm_exp_le_exp_norm xs.sum) (Real.exp_le_exp.mpr ?_)
    rw [hTdef]; exact norm_listSum_le xs
  -- the one-round error
  have herr1 : ‖gateProduct round - E‖ ≤ T ^ 2 * Real.exp T := by
    rw [hprod, hE, hTdef]; exact norm_expProd_sub_exp_le xs
  -- `E ^ N` is the target exponential
  have hEN : E ^ N = NormedSpace.exp (Complex.I • K) := by
    have h1 : E ^ N = NormedSpace.exp ((N : ℕ) • xs.sum) := by
      rw [hE]
      -- `NormedAlgebra ℚ (CMatrix s)` is not synthesizable: passed by hand, used only by `exp_nsmul`
      exact (@NormedSpace.exp_nsmul (CMatrix (a × b)) _ (NormedAlgebra.restrictScalars ℚ ℂ _) _
        N xs.sum).symm
    rw [h1, hsum, ← Nat.cast_smul_eq_nsmul (R := ℂ), smul_smul]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    have hcoeff : (N : ℂ) * (Complex.I / (N : ℂ)) = Complex.I := by field_simp
    rw [hcoeff]
  -- the telescoped error bound
  have htele : ‖gateProduct gates - NormedSpace.exp (Complex.I • K)‖ ≤
      (N : ℝ) * T ^ 2 * Real.exp ((N : ℝ) * T) := by
    rw [hgates, gateProduct_replicate_flatten, ← hEN]
    refine le_trans (norm_pow_sub_pow_le _ _ (Real.exp_pos T).le hSnorm hEnorm N) ?_
    have hexpow : Real.exp T ^ (N - 1) = Real.exp (((N - 1 : ℕ) : ℝ) * T) :=
      (Real.exp_nat_mul T (N - 1)).symm
    rw [hexpow]
    have hstep1 : (N : ℝ) * Real.exp (((N - 1 : ℕ) : ℝ) * T) * ‖gateProduct round - E‖ ≤
        (N : ℝ) * Real.exp (((N - 1 : ℕ) : ℝ) * T) * (T ^ 2 * Real.exp T) :=
      mul_le_mul_of_nonneg_left herr1 (by positivity)
    refine le_trans hstep1 (le_of_eq ?_)
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN1]; norm_num
    calc (N : ℝ) * Real.exp (((N - 1 : ℕ) : ℝ) * T) * (T ^ 2 * Real.exp T)
        = ((N : ℝ) * T ^ 2) * (Real.exp (((N - 1 : ℕ) : ℝ) * T) * Real.exp T) := by ring
      _ = ((N : ℝ) * T ^ 2) * Real.exp (((N - 1 : ℕ) : ℝ) * T + T) := by rw [Real.exp_add]
      _ = ((N : ℝ) * T ^ 2) * Real.exp ((N : ℝ) * T) := by
            rw [hcast, show ((N : ℝ) - 1) * T + T = (N : ℝ) * T from by ring]
      _ = (N : ℝ) * T ^ 2 * Real.exp ((N : ℝ) * T) := by ring
  -- the explicit error bound `s² e^s / N ≤ δ`
  have herr : ‖gateProduct gates - NormedSpace.exp (Complex.I • K)‖ ≤ δ := by
    refine le_trans htele ?_
    have hmon : T ^ 2 * Real.exp ((N : ℝ) * T) ≤
        (s / (N : ℝ)) ^ 2 * Real.exp ((N : ℝ) * (s / (N : ℝ))) := by
      have h1 : T ^ 2 ≤ (s / (N : ℝ)) ^ 2 := pow_le_pow_left₀ hT0 hT 2
      have h2 : Real.exp ((N : ℝ) * T) ≤ Real.exp ((N : ℝ) * (s / (N : ℝ))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg N))
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (sq_nonneg _)
    have hmon' : (N : ℝ) * (T ^ 2 * Real.exp ((N : ℝ) * T)) ≤
        (N : ℝ) * ((s / (N : ℝ)) ^ 2 * Real.exp ((N : ℝ) * (s / (N : ℝ)))) :=
      mul_le_mul_of_nonneg_left hmon (Nat.cast_nonneg N)
    rw [show (N : ℝ) * T ^ 2 * Real.exp ((N : ℝ) * T) =
      (N : ℝ) * (T ^ 2 * Real.exp ((N : ℝ) * T)) from by ring]
    refine le_trans hmon' ?_
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    have hcancel : (N : ℝ) * (s / (N : ℝ)) = s := by field_simp
    rw [hcancel]
    have hcalc : (N : ℝ) * ((s / (N : ℝ)) ^ 2 * Real.exp s) = s ^ 2 * Real.exp s / (N : ℝ) := by
      field_simp
    rw [hcalc]
    rw [div_le_iff₀ (Nat.cast_pos.mpr hNpos)]
    have h2 := hNbound
    rw [div_le_iff₀ hδ] at h2
    linarith
  -- assemble
  refine ⟨gates, ?_, ?_, ?_⟩
  · intro g hg
    rw [hgates, List.mem_flatten] at hg
    obtain ⟨l, hl, hgl⟩ := hg
    rw [List.mem_replicate] at hl
    obtain ⟨-, rfl⟩ := hl
    rw [hround, List.mem_reverse, List.mem_ofFn] at hgl
    obtain ⟨i, rfl⟩ := hgl
    exact hinv i
  · refine le_of_eq ?_
    calc gateAngleSum gates = (N : ℝ) * gateAngleSum round := by
          rw [hgates, gateAngleSum_replicate_flatten]
        _ = (N : ℝ) * ∑ i, |c i / (N : ℝ)| := by
          rw [hround]
          congr 1
          exact gateAngleSum_reverse_ofFn m (fun i => (c i / (N : ℝ), A i, B i))
        _ = (N : ℝ) * ((∑ i, |c i|) / (N : ℝ)) := by
          have habs : |((N : ℝ))| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
          rw [Finset.sum_div]
          refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
          rw [abs_div, habs]
        _ = ∑ i, |c i| := by
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
          field_simp
  · exact conjTranspose_mul_self_le_of_norm_le _ hδ.le herr

end

end Decoupling.LOCC
