import Decoupling.Converse.Heisenberg
import Decoupling.Converse.SubSeparable
import Decoupling.Converse.BellDiagonal
import Decoupling.LOCC.SeparablePreservation

/-!
# LocalTest interface and the composite effect

This module declares the interface of the sequential local test of Lemma
`sm:lem:gain` — the score `S` of the separating measurement, the acceptance
indicator of Eq. (line 1011), the structure `LocalTest` carrying the two error
bounds of Eq. `sm:eq:local-test` together with the product factorization and
Piani's conditional separability — and the composite effect `T'` (lines
1024–1027), with the theorem that `T'` is a genuine effect.  It also proves the `α_n`-side
estimate of lines 1029–1036 for the payoff of `T'` on `α_{m+k}`, and the
separable-side estimate of lines 1038–1049, and Lemma `sm:lem:gain` conditional on
the existence of the local test (lines 1046–1052).

The field `hpiani` of `LocalTest` is only declared here; it is discharged by the
concrete construction (`LocalTestConstruction.lean`, task T11).
-/

open scoped BigOperators ComplexOrder MatrixOrder NNReal

open QIT Matrix Decoupling.LOCC

namespace Decoupling.Converse

noncomputable section

/-- `j` pairs of the bipartite system `A : B` as one register. -/
abbrev Pair (a b : Type) (j : ℕ) := Prod (TensorPower a j) (TensorPower b j)

/-- The data of the score on one pair: `card` outcomes, a score in `[0,1]`,
its mean on `ρ` and the gap `Δ > 0` on separable states.  Fixed once for `ρ`. -/
structure LocalScore (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) where
  card : ℕ
  score : Fin card → ℝ
  mean : ℝ
  gap : ℝ
  hgap : 0 < gap
  hscore0 : ∀ o, 0 ≤ score o
  hscore1 : ∀ o, score o ≤ 1

/-- `u_ρ = Δ² / (2 ln 2)` (line 1022). -/
def scoreRate {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : LocalScore a b ρ) : ℝ :=
  S.gap ^ 2 / (2 * Real.log 2)

/-- `1` if the record `u` passes the test `k (a − Δ/2) ≤ Σ X_i` (line 1011). -/
def acceptIndicator {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} (S : LocalScore a b ρ) (k : ℕ) (u : Fin k → Fin S.card) : ℝ :=
  if (k : ℝ) * (S.mean - S.gap / 2) ≤ ∑ i : Fin k, S.score (u i) then 1 else 0

/-- The sequential local test on the first `k` of `m + k` pairs, as far as the
composite effect is concerned.  `test` is the instrument whose branch for the
record `u` produces the (subnormalized) state of the `m` remaining pairs. -/
structure LocalTest (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (S : LocalScore a b ρ) (k m : ℕ) where
  test : FiniteInstrument (Pair a b (m + k)) (Pair a b m) (Fin k → Fin S.card)
  /-- Eq. `sm:eq:local-test`, first half: `Pr_{α}(Eᶜ) ≤ 2^{−k u_ρ}` -/
  htypeI : ∑ u : Fin k → Fin S.card,
      (1 - acceptIndicator S k u) *
        (test.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re ≤
      (2 : ℝ) ^ (-(k : ℝ) * scoreRate S)
  /-- Eq. `sm:eq:local-test`, second half, on `S_{m+k}` (line 1045 uses `S_n`) -/
  htypeII : ∀ τ ∈ separableSet a b (m + k),
      ∑ u : Fin k → Fin S.card, acceptIndicator S k u * (test.branch u τ.matrix).trace.re ≤
        (2 : ℝ) ^ (-(k : ℝ) * scoreRate S)
  /-- "the unmeasured pairs are independent of the first test" (lines 1028–1029) -/
  hproduct : ∀ u : Fin k → Fin S.card,
      test.branch u (ρ.tensorPowerBipartite (m + k)).matrix =
        ((test.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re) •
          (ρ.tensorPowerBipartite m).matrix
  /-- Piani (lines 1012–1014, 1038): the conditional state of the remaining
  pairs of a separable input is separable, in subnormalized form -/
  hpiani : ∀ τ ∈ separableSet a b (m + k), ∀ u : Fin k → Fin S.card,
      SubSeparable (test.branch u τ.matrix)

/-- `T` pulled back through `Λ` on the remaining pairs and the Bell resource. -/
def resourceEffect {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {k m : ℕ} (Λ : Channel (Pair a b m) (Pair a b (m + k)))
    (T : CMatrix (Pair a b (m + k))) : CMatrix (Pair a b m) :=
  heisenberg (channelOperation Λ) T

/-- The composite effect `T'` on the `m + k` input pairs (lines 1024–1027). -/
def compositeEffect {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : State (Prod a b)} {S : LocalScore a b ρ} {k m : ℕ}
    (L : LocalTest a b ρ S k m) (Λ : Channel (Pair a b m) (Pair a b (m + k)))
    (T : CMatrix (Pair a b (m + k))) : CMatrix (Pair a b (m + k)) :=
  ∑ u : Fin k → Fin S.card,
    acceptIndicator S k u • heisenberg (L.test.branchTraceNonincreasingCP u) (resourceEffect Λ T)

/-- The composite effect `T'` is a genuine effect: `0 ≤ T' ≤ 1`. -/
theorem compositeEffect_mem_effectSet {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} {S : LocalScore a b ρ} {k m : ℕ}
    (L : LocalTest a b ρ S k m) (Λ : Channel (Pair a b m) (Pair a b (m + k)))
    {T : CMatrix (Pair a b (m + k))} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    compositeEffect L Λ T ∈ effectSet (Pair a b (m + k)) := by
  have hE0 : 0 ≤ resourceEffect Λ T := heisenberg_pos (channelOperation Λ) hT0
  have hE1 : resourceEffect Λ T ≤ 1 := heisenberg_le_one (channelOperation Λ) hT1
  have hterm0 : ∀ u : Fin k → Fin S.card,
      0 ≤ acceptIndicator S k u •
        heisenberg (L.test.branchTraceNonincreasingCP u) (resourceEffect Λ T) := by
    intro u
    by_cases h : (k : ℝ) * (S.mean - S.gap / 2) ≤ ∑ i : Fin k, S.score (u i)
    · rw [acceptIndicator, ite_eq_left h, one_smul]
      exact heisenberg_pos (L.test.branchTraceNonincreasingCP u) hE0
    · rw [acceptIndicator, ite_eq_right h, zero_smul]
  have hterm1 : ∀ u : Fin k → Fin S.card,
      acceptIndicator S k u • heisenberg (L.test.branchTraceNonincreasingCP u) (resourceEffect Λ T) ≤
        heisenberg (L.test.branchTraceNonincreasingCP u) 1 := by
    intro u
    by_cases h : (k : ℝ) * (S.mean - S.gap / 2) ≤ ∑ i : Fin k, S.score (u i)
    · rw [acceptIndicator, ite_eq_left h, one_smul]
      exact heisenberg_mono (L.test.branchTraceNonincreasingCP u) hE1
    · rw [acceptIndicator, ite_eq_right h, zero_smul]
      exact heisenberg_pos (L.test.branchTraceNonincreasingCP u) zero_le_one
  rw [effectSet, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · exact Finset.sum_nonneg fun u _ => hterm0 u
  · calc compositeEffect L Λ T
      _ ≤ ∑ u : Fin k → Fin S.card,
            heisenberg (L.test.branchTraceNonincreasingCP u) (1 : CMatrix (Pair a b m)) :=
          Finset.sum_le_sum fun u _ => hterm1 u
      _ = 1 := sum_heisenberg_branch_one L.test

/-- The factor `2^{-k u_ρ}` is at most `1`: `u_ρ = Δ²/(2 ln 2) > 0` and `k ≥ 0`. -/
private theorem rpow_two_neg_mul_scoreRate_le_one {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {S : LocalScore a b ρ} (k : ℕ) :
    (2 : ℝ) ^ (-(k : ℝ) * scoreRate S) ≤ 1 := by
  have hu : 0 < scoreRate S := by
    unfold scoreRate
    exact div_pos (sq_pos_of_pos S.hgap) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hle : -(k : ℝ) * scoreRate S ≤ 0 := by
    have hku : 0 ≤ (k : ℝ) * scoreRate S := mul_nonneg hk (le_of_lt hu)
    linarith
  calc (2 : ℝ) ^ (-(k : ℝ) * scoreRate S) ≤ (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    _ = 1 := Real.rpow_zero 2

/-- The payoff of the composite effect on `α_{m+k}`, written as the payoff of
`T` on `Λ(α_m)` weighted by the acceptance probabilities of the local test
(lines 1029–1036). -/
private theorem payoff_compositeEffect_eq {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} {S : LocalScore a b ρ} {k m : ℕ}
    (L : LocalTest a b ρ S k m) (Λ : Channel (Pair a b m) (Pair a b (m + k)))
    (T : CMatrix (Pair a b (m + k))) :
    payoff (ρ.tensorPowerBipartite (m + k)) (compositeEffect L Λ T) =
      payoff (Λ.applyState (ρ.tensorPowerBipartite m)) T *
        ∑ u : Fin k → Fin S.card, acceptIndicator S k u *
          (L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re := by
  have h1 : payoff (ρ.tensorPowerBipartite (m + k)) (compositeEffect L Λ T) =
      ∑ u : Fin k → Fin S.card, acceptIndicator S k u *
        ((L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix) *
          resourceEffect Λ T).trace.re := by
    unfold payoff compositeEffect
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_heisenberg, Complex.smul_re,
      smul_eq_mul]
  have h2 : ∀ u : Fin k → Fin S.card,
      ((L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix) *
        resourceEffect Λ T).trace.re =
      (L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re *
        payoff (Λ.applyState (ρ.tensorPowerBipartite m)) T := by
    intro u
    have hprod : (L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix) * resourceEffect Λ T =
        ((L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re) •
          ((ρ.tensorPowerBipartite m).matrix * resourceEffect Λ T) :=
      calc (L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix) * resourceEffect Λ T
          = (((L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re) •
              (ρ.tensorPowerBipartite m).matrix) * resourceEffect Λ T := by
            rw [← L.hproduct u]
        _ = ((L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re) •
              ((ρ.tensorPowerBipartite m).matrix * resourceEffect Λ T) := by
            rw [Matrix.smul_mul]
    have hpay : ((ρ.tensorPowerBipartite m).matrix * resourceEffect Λ T).trace.re =
        payoff (Λ.applyState (ρ.tensorPowerBipartite m)) T := by
      unfold payoff resourceEffect
      rw [trace_mul_heisenberg (channelOperation Λ)]
      rfl
    rw [hprod, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, hpay]
  calc payoff (ρ.tensorPowerBipartite (m + k)) (compositeEffect L Λ T)
      = ∑ u : Fin k → Fin S.card, acceptIndicator S k u *
          ((L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix) *
            resourceEffect Λ T).trace.re := h1
    _ = ∑ u : Fin k → Fin S.card,
          acceptIndicator S k u *
            ((L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re *
              payoff (Λ.applyState (ρ.tensorPowerBipartite m)) T) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [h2 u]
    _ = payoff (Λ.applyState (ρ.tensorPowerBipartite m)) T *
          ∑ u : Fin k → Fin S.card, acceptIndicator S k u *
            (L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        ring

/-- The `α_n`-side estimate of lines 1029–1036: the payoff of the composite
effect on `α_{m+k}` is at least `(1 - 2^{-k u_ρ})` times the payoff of `T` on
`α_{m+k}` penalized by half the trace-norm distance between `Λ(α_m)` and
`α_{m+k}`. -/
theorem payoff_compositeEffect_product {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} {S : LocalScore a b ρ} {k m : ℕ}
    (L : LocalTest a b ρ S k m) (Λ : Channel (Pair a b m) (Pair a b (m + k)))
    {T : CMatrix (Pair a b (m + k))} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    (1 - (2 : ℝ) ^ (-(k : ℝ) * scoreRate S)) *
      (payoff (ρ.tensorPowerBipartite (m + k)) T -
        (1 / 2) * traceNorm ((Λ.applyState (ρ.tensorPowerBipartite m)).matrix -
          (ρ.tensorPowerBipartite (m + k)).matrix)) ≤
      payoff (ρ.tensorPowerBipartite (m + k)) (compositeEffect L Λ T) := by
  have hsum1 : ∑ u : Fin k → Fin S.card,
      (L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re = 1 := by
    have h := congrArg Complex.re (L.test.sum_trace_branch (ρ.tensorPowerBipartite (m + k)).matrix)
    rw [Complex.re_sum] at h
    rw [h, (ρ.tensorPowerBipartite (m + k)).trace_eq_one, Complex.one_re]
  have hsplit : (∑ u : Fin k → Fin S.card,
        (1 - acceptIndicator S k u) *
          (L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re) +
      (∑ u : Fin k → Fin S.card, acceptIndicator S k u *
        (L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re) =
      ∑ u : Fin k → Fin S.card,
        (L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  have hs : 1 - (2 : ℝ) ^ (-(k : ℝ) * scoreRate S) ≤
      ∑ u : Fin k → Fin S.card, acceptIndicator S k u *
        (L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re := by
    have hI : ∑ u : Fin k → Fin S.card,
        (1 - acceptIndicator S k u) *
          (L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re ≤
        (2 : ℝ) ^ (-(k : ℝ) * scoreRate S) := L.htypeI
    linarith
  have hc : 0 ≤ 1 - (2 : ℝ) ^ (-(k : ℝ) * scoreRate S) := by
    linarith [rpow_two_neg_mul_scoreRate_le_one (a := a) (b := b) (ρ := ρ) (S := S) k]
  have hB : 0 ≤ payoff (Λ.applyState (ρ.tensorPowerBipartite m)) T :=
    payoff_nonneg (Λ.applyState (ρ.tensorPowerBipartite m)) hT0
  have hAB : payoff (ρ.tensorPowerBipartite (m + k)) T -
      (1 / 2) * traceNorm ((Λ.applyState (ρ.tensorPowerBipartite m)).matrix -
        (ρ.tensorPowerBipartite (m + k)).matrix) ≤
      payoff (Λ.applyState (ρ.tensorPowerBipartite m)) T := by
    have h := abs_payoff_sub_le_traceNorm (Λ.applyState (ρ.tensorPowerBipartite m))
      (ρ.tensorPowerBipartite (m + k)) hT0 hT1
    have h2 := neg_abs_le (payoff (Λ.applyState (ρ.tensorPowerBipartite m)) T -
      payoff (ρ.tensorPowerBipartite (m + k)) T)
    linarith
  calc (1 - (2 : ℝ) ^ (-(k : ℝ) * scoreRate S)) *
        (payoff (ρ.tensorPowerBipartite (m + k)) T -
          (1 / 2) * traceNorm ((Λ.applyState (ρ.tensorPowerBipartite m)).matrix -
            (ρ.tensorPowerBipartite (m + k)).matrix))
      ≤ (1 - (2 : ℝ) ^ (-(k : ℝ) * scoreRate S)) *
          payoff (Λ.applyState (ρ.tensorPowerBipartite m)) T :=
        mul_le_mul_of_nonneg_left hAB hc
    _ ≤ (∑ u : Fin k → Fin S.card, acceptIndicator S k u *
          (L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re) *
          payoff (Λ.applyState (ρ.tensorPowerBipartite m)) T :=
        mul_le_mul_of_nonneg_right hs hB
    _ = payoff (Λ.applyState (ρ.tensorPowerBipartite m)) T *
          ∑ u : Fin k → Fin S.card, acceptIndicator S k u *
            (L.test.branch u (ρ.tensorPowerBipartite (m + k)).matrix).trace.re := mul_comm _ _
    _ = payoff (ρ.tensorPowerBipartite (m + k)) (compositeEffect L Λ T) :=
        (payoff_compositeEffect_eq L Λ T).symm

/-- The composite effect is strictly better than one half on `α_{m+k}` when `T`
is feasible at error `1/4`, `Λ` moves `α_m` by at most `1/4` in trace norm and
the type-I error bound `2^{-k u_ρ} ≤ 1/8` holds (lines 1029–1036). -/
theorem payoff_compositeEffect_product_gt_half {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : State (Prod a b)} {S : LocalScore a b ρ} {k m : ℕ}
    (L : LocalTest a b ρ S k m) (Λ : Channel (Pair a b m) (Pair a b (m + k)))
    {T : CMatrix (Pair a b (m + k))}
    (hT : T ∈ feasibleEffects (ρ.tensorPowerBipartite (m + k)) (1 / 4))
    (herr : traceNorm ((Λ.applyState (ρ.tensorPowerBipartite m)).matrix -
      (ρ.tensorPowerBipartite (m + k)).matrix) ≤ 1 / 4)
    (hsmall : (2 : ℝ) ^ (-(k : ℝ) * scoreRate S) ≤ 1 / 8) :
    (1 / 2 : ℝ) < payoff (ρ.tensorPowerBipartite (m + k)) (compositeEffect L Λ T) := by
  have hT0 : 0 ≤ T := hT.1
  have hT1 : T ≤ 1 := hT.2.1
  have hpay : (3 / 4 : ℝ) ≤ payoff (ρ.tensorPowerBipartite (m + k)) T := by
    unfold payoff
    linarith [hT.2.2]
  have hA : (5 / 8 : ℝ) ≤ payoff (ρ.tensorPowerBipartite (m + k)) T -
      (1 / 2) * traceNorm ((Λ.applyState (ρ.tensorPowerBipartite m)).matrix -
        (ρ.tensorPowerBipartite (m + k)).matrix) := by
    linarith
  have hc : (7 / 8 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(k : ℝ) * scoreRate S) := by linarith
  have h1 : (7 / 8 : ℝ) * (5 / 8) ≤ (1 - (2 : ℝ) ^ (-(k : ℝ) * scoreRate S)) *
      (payoff (ρ.tensorPowerBipartite (m + k)) T -
        (1 / 2) * traceNorm ((Λ.applyState (ρ.tensorPowerBipartite m)).matrix -
          (ρ.tensorPowerBipartite (m + k)).matrix)) :=
    mul_le_mul hc hA (by norm_num) (by linarith)
  have h2 := payoff_compositeEffect_product L Λ hT0 hT1
  have h3 : (1 / 2 : ℝ) < (7 / 8 : ℝ) * (5 / 8) := by norm_num
  linarith

/-! ### Private helpers -/

/-- A complex-linear matrix map is real-linear. -/
private theorem map_real_smul {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Φ : MatrixMap X Y) (r : ℝ) (M : CMatrix X) : Φ (r • M) = r • Φ M :=
  LinearMap.map_smul_of_tower Φ r M

/-- Relabelling both indices of a matrix preserves the Loewner inequality. -/
private theorem submatrix_le_smul {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (e : X ≃ Y) (c : ℝ) {A B : CMatrix X} (h : A ≤ c • B) :
    A.submatrix e.symm e.symm ≤ c • B.submatrix e.symm e.symm := by
  rw [Matrix.le_iff] at h ⊢
  have hsub : c • B.submatrix e.symm e.symm - A.submatrix e.symm e.symm =
      (c • B - A).submatrix e.symm e.symm := by
    ext i j
    simp [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply]
  rw [hsub]
  exact h.submatrix e.symm

/-- A channel is monotone for the Loewner order. -/
private theorem channel_map_le {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (Λ : Channel X Y) {A B : CMatrix X} (hAB : A ≤ B) :
    Λ.map A ≤ Λ.map B := by
  rw [Matrix.le_iff, ← map_sub]
  exact MatrixMap.isCompletelyPositive_mapsPositive Λ.map Λ.completelyPositive _
    (Matrix.le_iff.mp hAB)

/-- Pairing with a positive semidefinite effect is monotone in the Loewner
order. -/
private theorem trace_re_mul_le_of_le {X : Type} [Fintype X] [DecidableEq X]
    {A B T : CMatrix X} (hAB : A ≤ B) (hT : 0 ≤ T) :
    (A * T).trace.re ≤ (B * T).trace.re := by
  have h : 0 ≤ ((B - A) * T).trace.re :=
    trace_mul_posSemidef_re_nonneg (Matrix.le_iff.mp hAB) (Matrix.nonneg_iff_posSemidef.mp hT)
  have htr : ((B - A) * T).trace = (B * T).trace - (A * T).trace := by
    rw [Matrix.sub_mul, Matrix.trace_sub]
  rw [htr] at h
  simp only [Complex.sub_re] at h
  linarith

/-- The real part of the trace of a real multiple of a matrix. -/
private theorem trace_re_real_smul {X : Type} [Fintype X] [DecidableEq X] (r : ℝ)
    (M : CMatrix X) : (r • M).trace.re = r * M.trace.re := by
  rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- Appending the physical Bell resource to a state is bounded, in the Loewner
order, by `2^budget` times appending the diagonal state `δ_budget`
(lines 1039–1044). -/
private theorem appendBellResource_map_le {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (σ : State (Prod a b)) (budget : ℕ) :
    (appendBellResource (a := a) (b := b) budget).map σ.matrix ≤
      (2 : ℝ) ^ (budget : ℝ) •
        ((σ.prod (bellDiagonalState budget)).reindex
          (resourceInputEquiv a b (BellHalf budget))).matrix := by
  have hkron : Matrix.kronecker σ.matrix (bellResource budget).matrix ≤
      (2 : ℝ) ^ (budget : ℝ) • Matrix.kronecker σ.matrix (bellDiagonalState budget).matrix := by
    have hpsd := σ.pos.kronecker
      (Matrix.le_iff.mp (bellResource_le_two_pow_smul_bellDiagonalState budget))
    have hk : Matrix.kronecker σ.matrix
        ((2 : ℝ) ^ budget • (bellDiagonalState budget).matrix - (bellResource budget).matrix) =
        (2 : ℝ) ^ budget • Matrix.kronecker σ.matrix (bellDiagonalState budget).matrix -
          Matrix.kronecker σ.matrix (bellResource budget).matrix := by
      ext ⟨i, j⟩ ⟨i', j'⟩
      simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Complex.real_smul]
      ring
    rw [Matrix.le_iff, Real.rpow_natCast, ← hk]
    exact hpsd
  change ((appendBellResource (a := a) (b := b) budget).applyState σ).matrix ≤ _
  rw [appendBellResource_applyState]
  simp only [State.reindex_matrix]
  exact submatrix_le_smul (resourceInputEquiv a b (BellHalf budget)) _ hkron

/-- The state `σ ⊗ δ_budget`, regrouped as `(A × Bell) : (B × Bell)`, is
separable.  This is `isSeparable_prod_pairs'` (T3) applied to
`bellDiagonalState_isSeparable`; `resourceInputEquiv` is definitionally
`Equiv.prodProdProdComm`. -/
private theorem isSeparable_appendBellResource_diag {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {σ : State (Prod a b)} (hσ : IsSeparable σ) (budget : ℕ) :
    IsSeparable ((σ.prod (bellDiagonalState budget)).reindex
      (resourceInputEquiv a b (BellHalf budget))) :=
  isSeparable_prod_pairs' hσ (bellDiagonalState_isSeparable budget)

/-! ### The separable-side estimate -/

/-- For a subnormalized separable state `Y` of the remaining pairs, the payoff of
`Λ(Y ⊗ Φ_b)` is at most `2^b · Tr Y · testingValue` (lines 1039–1044). -/
theorem resource_payoff_le_of_subSeparable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ : State (Prod a b)) (m k budget : ℕ)
    (P : MultiRoundLOCC (Prod (TensorPower a m) (BellHalf budget))
      (Prod (TensorPower b m) (BellHalf budget)) (TensorPower a (m + k)) (TensorPower b (m + k)))
    {T : CMatrix (Pair a b (m + k))} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hTopt : separableMax a b (m + k) T = testingValue a b ρ (m + k) (1 / 4))
    {Y : CMatrix (Pair a b m)} (hY : SubSeparable Y) :
    (((P.realization.comp (appendBellResource budget)).map Y) * T).trace.re ≤
      (2 : ℝ) ^ (budget : ℝ) * Y.trace.re * testingValue a b ρ (m + k) (1 / 4) := by
  rcases hY with ⟨c, σ, hσ, rfl⟩
  let Λ : Channel (Pair a b m) (Pair a b (m + k)) :=
    P.realization.comp (appendBellResource budget)
  let δ : State (Prod (Prod (TensorPower a m) (BellHalf budget))
      (Prod (TensorPower b m) (BellHalf budget))) :=
    (σ.prod (bellDiagonalState budget)).reindex
      (resourceInputEquiv (TensorPower a m) (TensorPower b m) (BellHalf budget))
  have hle : Λ.map σ.matrix ≤ (2 : ℝ) ^ (budget : ℝ) • P.realization.map δ.matrix := by
    have h1 : (appendBellResource (a := TensorPower a m) (b := TensorPower b m) budget).map
        σ.matrix ≤ (2 : ℝ) ^ (budget : ℝ) • δ.matrix := appendBellResource_map_le σ budget
    have h2 := channel_map_le P.realization h1
    rwa [map_real_smul] at h2
  have hpay : (P.realization.map δ.matrix * T).trace.re ≤
      testingValue a b ρ (m + k) (1 / 4) := by
    have hsep : IsSeparable δ := isSeparable_appendBellResource_diag hσ budget
    have hmem : P.realization.applyState δ ∈ separableSet a b (m + k) :=
      MultiRoundLOCC.isSeparable_realization_applyState P δ hsep
    have hmax : payoff (P.realization.applyState δ) T ≤ separableMax a b (m + k) T :=
      payoff_le_separableMax a b (m + k) hT1 hmem
    rw [hTopt] at hmax
    exact hmax
  have hmono : (Λ.map σ.matrix * T).trace.re ≤
      (2 : ℝ) ^ (budget : ℝ) * (P.realization.map δ.matrix * T).trace.re := by
    have h := trace_re_mul_le_of_le hle hT0
    rwa [Matrix.smul_mul, trace_re_real_smul] at h
  have hc : (0 : ℝ) ≤ (c : ℝ) := NNReal.coe_nonneg c
  calc ((Λ.map ((c : ℝ) • σ.matrix)) * T).trace.re
      = (c : ℝ) * (Λ.map σ.matrix * T).trace.re := by
          rw [map_real_smul, Matrix.smul_mul, trace_re_real_smul]
    _ ≤ (c : ℝ) * ((2 : ℝ) ^ (budget : ℝ) * (P.realization.map δ.matrix * T).trace.re) :=
          mul_le_mul_of_nonneg_left hmono hc
    _ ≤ (c : ℝ) * ((2 : ℝ) ^ (budget : ℝ) * testingValue a b ρ (m + k) (1 / 4)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpay (Real.rpow_nonneg (by norm_num) _)) hc
    _ = (2 : ℝ) ^ (budget : ℝ) * ((c : ℝ) • σ.matrix).trace.re *
          testingValue a b ρ (m + k) (1 / 4) := by
          rw [trace_re_real_smul, σ.trace_re_eq_one, mul_one]
          ring

/-- The separable-side estimate for the composite effect (lines 1038–1049):
on every separable input, the payoff of `T'` is at most
`2^{−k u_ρ} · 2^budget · testingValue`. -/
theorem separableMax_compositeEffect_le {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} {S : LocalScore a b ρ} {k m budget : ℕ}
    (L : LocalTest a b ρ S k m)
    (P : MultiRoundLOCC (Prod (TensorPower a m) (BellHalf budget))
      (Prod (TensorPower b m) (BellHalf budget)) (TensorPower a (m + k)) (TensorPower b (m + k)))
    {T : CMatrix (Pair a b (m + k))} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hTopt : separableMax a b (m + k) T = testingValue a b ρ (m + k) (1 / 4)) :
    separableMax a b (m + k)
        (compositeEffect L (P.realization.comp (appendBellResource budget)) T) ≤
      (2 : ℝ) ^ (-(k : ℝ) * scoreRate S) * (2 : ℝ) ^ (budget : ℝ) *
        testingValue a b ρ (m + k) (1 / 4) := by
  have hne : Nonempty a := ρ.nonempty.map Prod.fst
  have hne' : Nonempty b := ρ.nonempty.map Prod.snd
  have htv : 0 ≤ testingValue a b ρ (m + k) (1 / 4) := by
    rw [← hTopt]
    exact separableMax_nonneg a b (m + k) hT0 hT1
  let Λ : Channel (Pair a b m) (Pair a b (m + k)) :=
    P.realization.comp (appendBellResource budget)
  refine csSup_le ?_ ?_
  · obtain ⟨τ₀, hτ₀⟩ := separableSet_nonempty a b (m + k)
    exact ⟨payoff τ₀ (compositeEffect L Λ T), ⟨τ₀, hτ₀, rfl⟩⟩
  · intro x hx
    rcases hx with ⟨τ, hτ, rfl⟩
    have hexpand : payoff τ (compositeEffect L Λ T) =
        ∑ u : Fin k → Fin S.card, acceptIndicator S k u *
          ((Λ.map (L.test.branch u τ.matrix)) * T).trace.re := by
      rw [payoff, compositeEffect, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Matrix.mul_smul, trace_re_real_smul,
        trace_mul_heisenberg (L.test.branchTraceNonincreasingCP u) τ.matrix (resourceEffect Λ T),
        resourceEffect,
        trace_mul_heisenberg (channelOperation Λ) (L.test.branch u τ.matrix) T]
    have hbound : ∀ u : Fin k → Fin S.card,
        acceptIndicator S k u * ((Λ.map (L.test.branch u τ.matrix)) * T).trace.re ≤
          acceptIndicator S k u * ((2 : ℝ) ^ (budget : ℝ) *
            (L.test.branch u τ.matrix).trace.re * testingValue a b ρ (m + k) (1 / 4)) := by
      intro u
      have hacc : 0 ≤ acceptIndicator S k u := by
        unfold acceptIndicator
        split_ifs <;> norm_num
      exact mul_le_mul_of_nonneg_left
        (resource_payoff_le_of_subSeparable ρ m k budget P hT0 hT1 hTopt (L.hpiani τ hτ u))
        hacc
    calc payoff τ (compositeEffect L Λ T)
        = ∑ u : Fin k → Fin S.card, acceptIndicator S k u *
            ((Λ.map (L.test.branch u τ.matrix)) * T).trace.re := hexpand
      _ ≤ ∑ u : Fin k → Fin S.card, acceptIndicator S k u *
            ((2 : ℝ) ^ (budget : ℝ) * (L.test.branch u τ.matrix).trace.re *
              testingValue a b ρ (m + k) (1 / 4)) :=
          Finset.sum_le_sum fun u _ => hbound u
      _ = ((2 : ℝ) ^ (budget : ℝ) * testingValue a b ρ (m + k) (1 / 4)) *
            ∑ u : Fin k → Fin S.card,
              acceptIndicator S k u * (L.test.branch u τ.matrix).trace.re := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          ring
      _ ≤ ((2 : ℝ) ^ (budget : ℝ) * testingValue a b ρ (m + k) (1 / 4)) *
            (2 : ℝ) ^ (-(k : ℝ) * scoreRate S) :=
          mul_le_mul_of_nonneg_left (L.htypeII τ hτ)
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _) htv)
      _ = (2 : ℝ) ^ (-(k : ℝ) * scoreRate S) * (2 : ℝ) ^ (budget : ℝ) *
            testingValue a b ρ (m + k) (1 / 4) := by
          ring

/-- `u_ρ = Δ² / (2 ln 2)` is positive. -/
private theorem scoreRate_pos {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {ρ : State (Prod a b)} (S : LocalScore a b ρ) : 0 < scoreRate S := by
  unfold scoreRate
  exact div_pos (sq_pos_of_pos S.hgap) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

/-- `2^{−3} = 1/8`. -/
private theorem two_rpow_neg_three : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by norm_num

/-- Lemma `sm:lem:gain` in the `n = m + k` form: no cast anywhere. -/
theorem gain_of_localTest {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (S : LocalScore a b ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) (hMM : MinimaxIdentification a b ρ)
    (hL : ∀ k m : ℕ, LocalTest a b ρ S k m) :
    ∃ u C0 : ℝ, 0 < u ∧ 0 < C0 ∧
      ∀ (m k n budget : ℕ), 1 ≤ k → n = m + k →
        ∀ P : MultiRoundLOCC (Prod (TensorPower a m) (BellHalf budget))
            (Prod (TensorPower b m) (BellHalf budget)) (TensorPower a n) (TensorPower b n),
          traceNorm (((P.realization.comp (appendBellResource budget)).applyState
              (ρ.tensorPowerBipartite m)).matrix - (ρ.tensorPowerBipartite n).matrix) ≤ 1 / 4 →
          (budget : ℝ) ≥ (k : ℝ) * u - C0 * Real.sqrt (n : ℝ) := by
  obtain ⟨Cρ, hCρ⟩ := fixedTolerances a b ρ hGL hMM
  refine ⟨scoreRate S, max Cρ 3, scoreRate_pos S, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (le_max_right Cρ 3)
  · intro m k n budget hk hn
    subst hn
    intro P herr
    have ha : Nonempty a := ρ.nonempty.map Prod.fst
    have hb : Nonempty b := ρ.nonempty.map Prod.snd
    have hn1 : 1 ≤ m + k := by omega
    by_cases hbig : 3 ≤ (k : ℝ) * scoreRate S
    · -- The main case `k u_ρ ≥ 3`: the composite effect beats one half.
      obtain ⟨T, hT, hTopt⟩ := exists_testingValue_eq a b ρ (m + k) (ε := 1 / 4) (by norm_num)
      let Λ : Channel (Pair a b m) (Pair a b (m + k)) :=
        P.realization.comp (appendBellResource budget)
      let T' : CMatrix (Pair a b (m + k)) := compositeEffect (hL k m) Λ T
      have hT0 : 0 ≤ T := hT.1
      have hT1 : T ≤ 1 := hT.2.1
      have hsmall : (2 : ℝ) ^ (-(k : ℝ) * scoreRate S) ≤ 1 / 8 := by
        calc (2 : ℝ) ^ (-(k : ℝ) * scoreRate S) ≤ (2 : ℝ) ^ (-3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 8 := two_rpow_neg_three
      have herr' : traceNorm ((Λ.applyState (ρ.tensorPowerBipartite m)).matrix -
          (ρ.tensorPowerBipartite (m + k)).matrix) ≤ 1 / 4 := herr
      have hgt : (1 / 2 : ℝ) < payoff (ρ.tensorPowerBipartite (m + k)) T' :=
        payoff_compositeEffect_product_gt_half (hL k m) Λ hT herr' hsmall
      have hT'mem : T' ∈ effectSet (Pair a b (m + k)) :=
        compositeEffect_mem_effectSet (hL k m) Λ hT0 hT1
      have hfeas : T' ∈ feasibleEffects (ρ.tensorPowerBipartite (m + k)) (1 / 2) :=
        ⟨hT'mem.1, hT'mem.2, by unfold payoff at hgt; linarith⟩
      have hle1 : testingValue a b ρ (m + k) (1 / 2) ≤ separableMax a b (m + k) T' :=
        testingValue_le a b ρ (m + k) (1 / 2) hfeas
      have hle2 : separableMax a b (m + k) T' ≤
          (2 : ℝ) ^ (-(k : ℝ) * scoreRate S) * (2 : ℝ) ^ (budget : ℝ) *
            testingValue a b ρ (m + k) (1 / 4) :=
        separableMax_compositeEffect_le (hL k m) P hT0 hT1 hTopt.symm
      have hv : testingValue a b ρ (m + k) (1 / 2) ≤
          (2 : ℝ) ^ (-(k : ℝ) * scoreRate S) * (2 : ℝ) ^ (budget : ℝ) *
            testingValue a b ρ (m + k) (1 / 4) := hle1.trans hle2
      have hd' : 0 < dimAB a b := Nat.mul_pos (Fintype.card_pos_iff.mpr inferInstance)
        (Fintype.card_pos_iff.mpr inferInstance)
      have hd : (0 : ℝ) < (dimAB a b : ℝ) ^ (m + k) := by positivity
      have hv2 : 0 < testingValue a b ρ (m + k) (1 / 2) :=
        lt_of_lt_of_le (div_pos (by norm_num) hd)
          (testingValue_ge a b ρ (m + k) (ε := 1 / 2) (by norm_num))
      have hv4 : 0 < testingValue a b ρ (m + k) (1 / 4) :=
        lt_of_lt_of_le (div_pos (by norm_num) hd)
          (testingValue_ge a b ρ (m + k) (ε := 1 / 4) (by norm_num))
      -- Take `log2` of both sides.
      have hlog : Real.logb 2 (testingValue a b ρ (m + k) (1 / 2)) ≤
          Real.logb 2 ((2 : ℝ) ^ (-(k : ℝ) * scoreRate S) * (2 : ℝ) ^ (budget : ℝ) *
            testingValue a b ρ (m + k) (1 / 4)) := log2_mono_of_pos hv2 hv
      have hsplit : Real.logb 2 ((2 : ℝ) ^ (-(k : ℝ) * scoreRate S) * (2 : ℝ) ^ (budget : ℝ) *
            testingValue a b ρ (m + k) (1 / 4)) =
          -(k : ℝ) * scoreRate S + (budget : ℝ) +
            Real.logb 2 (testingValue a b ρ (m + k) (1 / 4)) := by
        have hA : (2 : ℝ) ^ (-(k : ℝ) * scoreRate S) ≠ 0 :=
          (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hB : (2 : ℝ) ^ (budget : ℝ) ≠ 0 :=
          (Real.rpow_pos_of_pos (by norm_num) _).ne'
        rw [Real.logb_mul (mul_ne_zero hA hB) hv4.ne', Real.logb_mul hA hB,
          Real.logb_rpow (by norm_num) (by norm_num), Real.logb_rpow (by norm_num) (by norm_num)]
      have hH : testingExponent a b ρ (m + k) (1 / 2) -
          testingExponent a b ρ (m + k) (1 / 4) =
          Real.logb 2 (testingValue a b ρ (m + k) (1 / 4)) -
            Real.logb 2 (testingValue a b ρ (m + k) (1 / 2)) := by
        unfold testingExponent
        ring
      have hmain : (k : ℝ) * scoreRate S - (budget : ℝ) ≤
          testingExponent a b ρ (m + k) (1 / 2) -
            testingExponent a b ρ (m + k) (1 / 4) := by
        linarith [hlog, hsplit, hH]
      have hC : testingExponent a b ρ (m + k) (1 / 2) -
          testingExponent a b ρ (m + k) (1 / 4) ≤ Cρ * Real.sqrt ((m + k : ℕ) : ℝ) :=
        hCρ (m + k) hn1
      have hC0 : Cρ * Real.sqrt ((m + k : ℕ) : ℝ) ≤
          max Cρ 3 * Real.sqrt ((m + k : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left Cρ 3) (Real.sqrt_nonneg _)
      linarith
    · -- The case `k u_ρ < 3`: the bound is vacuous.
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((m + k : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast hn1
        calc (1 : ℝ) = Real.sqrt 1 := by norm_num
          _ ≤ Real.sqrt ((m + k : ℕ) : ℝ) := Real.sqrt_le_sqrt h1
      have h3 : (3 : ℝ) ≤ max Cρ 3 := le_max_right Cρ 3
      have hC0 : (3 : ℝ) ≤ max Cρ 3 * Real.sqrt ((m + k : ℕ) : ℝ) := by
        calc (3 : ℝ) = 3 * 1 := by ring
          _ ≤ max Cρ 3 * Real.sqrt ((m + k : ℕ) : ℝ) :=
            mul_le_mul h3 hsqrt1 (by norm_num) (le_trans (by norm_num) h3)
      have hb : (0 : ℝ) ≤ (budget : ℝ) := Nat.cast_nonneg budget
      linarith

end

end Decoupling.Converse
