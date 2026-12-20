import Decoupling.LOCC.Purification
import Decoupling.LOCC.FlaggedPure
import Decoupling.LOCC.BlockTrace

/-!
# The flagged purification and the flag-conditional error

For the IID flagged state `ω_p^⊗n`, the reference of the purification is taken to
be the flag string `x` itself: the purification amplitude is the square-root
weight `√(p^|x| (1-p)^(n-|x|))` times the amplitude of the pure flagged string
`|φ_x⟩`.

For a channel `R` on the two registers, the flag-conditional error
`flaggedConditionalError p n R` is the average over `x` of the trace-norm error
of `R` on `|φ_x⟩⟨φ_x|`.  For every channel this average is at most the reference
error (`flaggedConditionalError_le`).  If the output never mixes different flag
strings, the output is block diagonal and the reference error equals the average
(`extensionError_eq_flaggedConditionalError`).  These are the two interfaces
intended for the converse and for the achievability proof.
-/

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- The flagged weight `p^|x| (1-p)^(n-|x|)`, written as a product over the
positions. -/
def flaggedWeight (p : unitInterval) {n : ℕ} (x : Fin n → Fin 2) : ℝ :=
  ∏ t, if x t = 1 then (p : ℝ) else 1 - (p : ℝ)

/-- Power form of the flagged weight. -/
theorem flaggedWeight_eq_pow (p : unitInterval) {n : ℕ} (x : Fin n → Fin 2) :
    flaggedWeight p x = (p : ℝ) ^ bellFlagCount x * (1 - (p : ℝ)) ^ (n - bellFlagCount x) :=
  prod_ite_flag x (p : ℝ)

/-- Product over positions of a two-valued weight. -/
theorem prod_flag_ite {n : ℕ} {M : Type} [CommMonoid M] (x : Fin n → Fin 2) (a b : M) :
    (∏ t, if x t = 1 then a else b) = a ^ bellFlagCount x * b ^ (n - bellFlagCount x) := by
  have h := prod_flagWeight x (fun c : Fin 2 => if c = 1 then a else b)
  have hite : ∀ t : Fin n, (if x t = 1 then a else b) =
      (fun c : Fin 2 => if c = 1 then a else b) (x t) := by
    intro t
    rcases (by omega : x t = 0 ∨ x t = 1) with ht | ht <;> simp [ht]
  rw [Finset.prod_congr rfl (fun t _ => hite t)]
  rw [h]
  simp

theorem flaggedWeight_nonneg (p : unitInterval) {n : ℕ} (x : Fin n → Fin 2) :
    0 ≤ flaggedWeight p x := by
  rw [flaggedWeight_eq_pow]
  exact mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)

/-- Summing a product of two-valued weights over all flag strings gives the
binomial expansion of `(a + b) ^ n`. -/
theorem sum_prod_flag {n : ℕ} {M : Type} [CommSemiring M] (a b : M) :
    (∑ x : Fin n → Fin 2, ∏ t, (if x t = 1 then a else b)) = (a + b) ^ n := by
  have h : (∑ x : Fin n → Fin 2, ∏ t, (if x t = 1 then a else b)) =
      ∏ t, ∑ c : Fin 2, (if c = 1 then a else b) :=
    (Fintype.prod_sum (fun (t : Fin n) (c : Fin 2) => if c = 1 then a else b)).symm
  rw [h]
  simp [Fin.sum_univ_two, add_comm]

theorem sum_flaggedWeight (p : unitInterval) (n : ℕ) :
    (∑ x : Fin n → Fin 2, flaggedWeight p x) = 1 := by
  have h := sum_prod_flag (n := n) ((p : ℝ)) (1 - (p : ℝ))
  show (∑ x : Fin n → Fin 2, ∏ t, if x t = 1 then (p : ℝ) else 1 - (p : ℝ)) = 1
  rw [show (∑ x : Fin n → Fin 2, ∏ t, if x t = 1 then (p : ℝ) else 1 - (p : ℝ)) =
    ∑ x : Fin n → Fin 2, ∏ t, (if x t = 1 then (p : ℝ) else 1 - (p : ℝ)) from rfl]
  rw [h]
  ring

/-- The square root of the flagged weight. -/
def flagRootWeight (p : unitInterval) {n : ℕ} (x : Fin n → Fin 2) : ℝ :=
  ∏ t, if x t = 1 then Real.sqrt (p : ℝ) else Real.sqrt (1 - (p : ℝ))

theorem flagRootWeight_eq (p : unitInterval) {n : ℕ} (x : Fin n → Fin 2) :
    flagRootWeight p x =
      (Real.sqrt (p : ℝ)) ^ bellFlagCount x * (Real.sqrt (1 - (p : ℝ))) ^ (n - bellFlagCount x) :=
  prod_flag_ite x _ _

theorem flagRootWeight_sq (p : unitInterval) {n : ℕ} (x : Fin n → Fin 2) :
    flagRootWeight p x ^ 2 = flaggedWeight p x := by
  have hp : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt p.2.1
  have hq : Real.sqrt (1 - (p : ℝ)) ^ 2 = 1 - (p : ℝ) := Real.sq_sqrt (sub_nonneg.mpr p.2.2)
  rw [flagRootWeight_eq, flaggedWeight_eq_pow]
  calc
    ((Real.sqrt (p : ℝ)) ^ bellFlagCount x *
        (Real.sqrt (1 - (p : ℝ))) ^ (n - bellFlagCount x)) ^ 2 =
        ((Real.sqrt (p : ℝ)) ^ 2) ^ bellFlagCount x *
          ((Real.sqrt (1 - (p : ℝ))) ^ 2) ^ (n - bellFlagCount x) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        simp only [Nat.mul_comm]
        rw [pow_mul, pow_mul]
    _ = _ := by rw [hp, hq]

/-- The square of the square-root weight, as a complex number. -/
lemma flagRootWeight_coe_mul_self (p : unitInterval) {n : ℕ} (x : Fin n → Fin 2) :
    ((flagRootWeight p x : ℝ) : ℂ) * ((flagRootWeight p x : ℝ) : ℂ) =
      ((flaggedWeight p x : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← pow_two, flagRootWeight_sq]

lemma flagRootWeight_coe_star (p : unitInterval) {n : ℕ} (x : Fin n → Fin 2) :
    star ((flagRootWeight p x : ℝ) : ℂ) = ((flagRootWeight p x : ℝ) : ℂ) := by
  simp

/-- The flagged purification: the reference stores the flag string. -/
def flaggedPurification (p : unitInterval) (n : ℕ) :
    PureVector ((Fin n → Fin 2) × (QutritString n × QutritString n)) where
  amp z := ((flagRootWeight p z.1 : ℝ) : ℂ) * flaggedPureAmp n z.1 z.2
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    show (∑ z : (Fin n → Fin 2) × (QutritString n × QutritString n),
        ((flagRootWeight p z.1 : ℝ) : ℂ) * flaggedPureAmp n z.1 z.2 *
          star (((flagRootWeight p z.1 : ℝ) : ℂ) * flaggedPureAmp n z.1 z.2)) = 1
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin n → Fin 2,
        (∑ s, ((flagRootWeight p x : ℝ) : ℂ) * flaggedPureAmp n x s *
          star (((flagRootWeight p x : ℝ) : ℂ) * flaggedPureAmp n x s)) =
        ((flaggedWeight p x : ℝ) : ℂ) := by
      intro x
      have hentry : ∀ s, ((flagRootWeight p x : ℝ) : ℂ) * flaggedPureAmp n x s *
          star (((flagRootWeight p x : ℝ) : ℂ) * flaggedPureAmp n x s) =
          ((flaggedWeight p x : ℝ) : ℂ) *
            (flaggedPureAmp n x s * star (flaggedPureAmp n x s)) := by
        intro s
        calc
          ((flagRootWeight p x : ℝ) : ℂ) * flaggedPureAmp n x s *
              star (((flagRootWeight p x : ℝ) : ℂ) * flaggedPureAmp n x s) =
            ((flagRootWeight p x : ℝ) : ℂ) * ((flagRootWeight p x : ℝ) : ℂ) *
              (flaggedPureAmp n x s * star (flaggedPureAmp n x s)) := by
              rw [star_mul, flagRootWeight_coe_star]
              ring
          _ = _ := by rw [flagRootWeight_coe_mul_self]
      simp only [hentry, ← Finset.mul_sum, flaggedPureAmp_norm n x, mul_one]
    simp only [hinner, ← Complex.ofReal_sum, sum_flaggedWeight]
    norm_num

theorem flaggedPurification_amp (p : unitInterval) (n : ℕ)
    (z : (Fin n → Fin 2) × (QutritString n × QutritString n)) :
    (flaggedPurification p n).amp z =
      ((flagRootWeight p z.1 : ℝ) : ℂ) * flaggedPureAmp n z.1 z.2 := rfl

/-- The flagged purification purifies the IID flagged state. -/
theorem flaggedPurification_purifies (p : unitInterval) (n : ℕ) :
    (flaggedPurification p n).Purifies ((flaggedQutritState p).tensorPowerBipartite n) := by
  rw [PureVector.purifies_iff]
  ext s s'
  simp only [PureVector.state_matrix, partialTraceA, rankOneMatrix_apply,
    flaggedPurification_amp]
  rw [flaggedTensorPowerBipartite_matrix]
  apply Finset.sum_congr rfl
  intro x _
  calc
    ((flagRootWeight p x : ℝ) : ℂ) * flaggedPureAmp n x s *
        star (((flagRootWeight p x : ℝ) : ℂ) * flaggedPureAmp n x s') =
      ((flagRootWeight p x : ℝ) : ℂ) * ((flagRootWeight p x : ℝ) : ℂ) *
        (flaggedPureAmp n x s * star (flaggedPureAmp n x s')) := by
        rw [star_mul, flagRootWeight_coe_star]
        ring
    _ = _ := by
      rw [flagRootWeight_coe_mul_self, flaggedWeight_eq_pow]

/-- The pure-flag overlap in the order in which it arises from a partial trace. -/
lemma sum_flaggedPureAmp_mul_star (n : ℕ) (x y : Fin n → Fin 2) :
    (∑ s, flaggedPureAmp n x s * star (flaggedPureAmp n y s)) =
      if x = y then 1 else 0 := by
  rw [show (∑ s, flaggedPureAmp n x s * star (flaggedPureAmp n y s)) =
      PureVector.overlap (flaggedPureVector n y) (flaggedPureVector n x) from by
        rw [show PureVector.overlap (flaggedPureVector n y) (flaggedPureVector n x) =
          (∑ s, star (flaggedPureAmp n y s) * flaggedPureAmp n x s) from rfl]
        apply Finset.sum_congr rfl
        intro s _
        rw [mul_comm]]
  rw [flaggedPureVector_overlap n y x]
  by_cases h : x = y
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- The reference marginal is the flagged weight law in the computational basis. -/
theorem flaggedPurification_marginalA_matrix (p : unitInterval) (n : ℕ)
    (x y : Fin n → Fin 2) :
    (flaggedPurification p n).state.marginalA.matrix x y =
      if x = y then ((flaggedWeight p x : ℝ) : ℂ) else 0 := by
  classical
  simp only [State.marginalA, partialTraceB, PureVector.state_matrix, rankOneMatrix_apply,
    flaggedPurification_amp]
  have hfactor : (∑ s, ((flagRootWeight p x : ℝ) : ℂ) * flaggedPureAmp n x s *
      star (((flagRootWeight p y : ℝ) : ℂ) * flaggedPureAmp n y s)) =
      (((flagRootWeight p x : ℝ) : ℂ) * ((flagRootWeight p y : ℝ) : ℂ)) *
        (∑ s, flaggedPureAmp n x s * star (flaggedPureAmp n y s)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [star_mul, flagRootWeight_coe_star]
    ring
  rw [hfactor, sum_flaggedPureAmp_mul_star]
  by_cases h : x = y
  · subst h
    rw [ite_eq_left (t := (1 : ℂ)) rfl, mul_one, flagRootWeight_coe_mul_self]
    rw [ite_eq_left (t := ((flaggedWeight p x : ℝ) : ℂ)) rfl]
  · rw [ite_eq_right (t := (1 : ℂ)) h, mul_zero,
      ite_eq_right (t := ((flaggedWeight p x : ℝ) : ℂ)) h]

/-- The ideal output is block diagonal with the target state in every block. -/
theorem flaggedTarget_eq_blockState (p : unitInterval) (n : ℕ) :
    (flaggedPurification p n).state.marginalA.prod ((flaggedQutritState p).tensorPowerBipartite n) =
      blockState (flaggedWeight p) (fun _ : Fin n → Fin 2 => (flaggedQutritState p).tensorPowerBipartite n)
        (flaggedWeight_nonneg p) (sum_flaggedWeight p n) := by
  apply State.ext
  ext ⟨x, i⟩ ⟨y, i'⟩
  rw [blockState_matrix_def, blockDiagonal_apply, State.prod]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  rw [flaggedPurification_marginalA_matrix]
  by_cases h : x = y
  · rw [ite_eq_left (t := ((flaggedWeight p x : ℝ) : ℂ)) h]
    rw [ite_eq_left (t := ((flaggedWeight p x : ℝ) : ℂ) *
      ((flaggedQutritState p).tensorPowerBipartite n).matrix i i') h]
  · simp [h]

/-- The flag-conditional block of the output of a channel. -/
theorem flaggedOutput_block (p : unitInterval) (n : ℕ)
    (R : Channel (QutritString n × QutritString n) (QutritString n × QutritString n))
    (x : Fin n → Fin 2) :
    stateBlock (((Channel.idChannel (Fin n → Fin 2)).prod R).applyState
      (flaggedPurification p n).state) x =
      ((flaggedWeight p x : ℝ) : ℂ) • (R.applyState (flaggedPureVector n x).state).matrix := by
  ext i i'
  have hslice : (fun j j' : QutritString n × QutritString n =>
      (flaggedPurification p n).state.matrix (x, j) (x, j')) =
      ((flaggedWeight p x : ℝ) : ℂ) • (flaggedPureVector n x).state.matrix := by
    ext j j'
    simp only [PureVector.state_matrix, rankOneMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      flaggedPurification_amp]
    calc
      ((flagRootWeight p x : ℝ) : ℂ) * flaggedPureAmp n x j *
          star (((flagRootWeight p x : ℝ) : ℂ) * flaggedPureAmp n x j') =
        ((flagRootWeight p x : ℝ) : ℂ) * ((flagRootWeight p x : ℝ) : ℂ) *
          (flaggedPureAmp n x j * star (flaggedPureAmp n x j')) := by
          rw [star_mul, flagRootWeight_coe_star]
          ring
      _ = _ := by
          rw [flagRootWeight_coe_mul_self]
          show ((flaggedWeight p x : ℝ) : ℂ) * (flaggedPureAmp n x j *
            star (flaggedPureAmp n x j')) = _
          rfl
  have h1 : (((Channel.idChannel (Fin n → Fin 2)).prod R).applyState
      (flaggedPurification p n).state).matrix (x, i) (x, i') =
      R.map (fun j j' : QutritString n × QutritString n =>
        (flaggedPurification p n).state.matrix (x, j) (x, j')) i i' := by
    simp only [Channel.applyState, Channel.prod]
    exact MatrixMap.kron_idChannel_left_apply_slice _ _ _ _
  show ((((Channel.idChannel (Fin n → Fin 2)).prod R).applyState
    (flaggedPurification p n).state).matrix (x, i) (x, i')) = _
  rw [h1, hslice, map_smul]
  rfl

/-- Average conditional error of a channel on the flagged strings. -/
def flaggedConditionalError (p : unitInterval) (n : ℕ)
    (R : Channel (QutritString n × QutritString n) (QutritString n × QutritString n)) : ℝ :=
  ∑ x : Fin n → Fin 2, flaggedWeight p x *
    traceNorm ((R.applyState (flaggedPureVector n x).state).matrix -
      ((flaggedQutritState p).tensorPowerBipartite n).matrix)

/-- Lower bound valid for every channel: the average flag-conditional error is
at most the reference error on the flagged purification (which equals the
worst-case reference error over all purifications). -/
theorem flaggedConditionalError_le (p : unitInterval) (n : ℕ)
    (R : Channel (QutritString n × QutritString n) (QutritString n × QutritString n)) :
    flaggedConditionalError p n R ≤
      extensionError R ((flaggedQutritState p).tensorPowerBipartite n) (flaggedPurification p n).state := by
  set tau : State ((Fin n → Fin 2) × (QutritString n × QutritString n)) :=
    ((Channel.idChannel (Fin n → Fin 2)).prod R).applyState (flaggedPurification p n).state
    with htau
  set sigma : State ((Fin n → Fin 2) × (QutritString n × QutritString n)) :=
    (flaggedPurification p n).state.marginalA.prod ((flaggedQutritState p).tensorPowerBipartite n)
    with hsigma
  have h := sum_block_traceNorm_le (ι := Fin n → Fin 2) (α := QutritString n × QutritString n)
    tau sigma
  have hσ : ∀ x : Fin n → Fin 2,
      stateBlock ((flaggedPurification p n).state.marginalA.prod
        ((flaggedQutritState p).tensorPowerBipartite n)) x =
        ((flaggedWeight p x : ℝ) : ℂ) • ((flaggedQutritState p).tensorPowerBipartite n).matrix := by
    intro x
    ext i i'
    simp only [stateBlock, State.prod, Matrix.kronecker, Matrix.kroneckerMap_apply,
      flaggedPurification_marginalA_matrix, Matrix.smul_apply, smul_eq_mul]
    simp
  have hnorm : ∀ x : Fin n → Fin 2,
      traceNorm (stateBlock (((Channel.idChannel (Fin n → Fin 2)).prod R).applyState
          (flaggedPurification p n).state) x -
        stateBlock ((flaggedPurification p n).state.marginalA.prod
          ((flaggedQutritState p).tensorPowerBipartite n)) x) =
      flaggedWeight p x * traceNorm ((R.applyState (flaggedPureVector n x).state).matrix -
        ((flaggedQutritState p).tensorPowerBipartite n).matrix) := by
    intro x
    rw [flaggedOutput_block p n R x, hσ x, ← smul_sub,
      traceNorm_real_smul_eq (flaggedWeight_nonneg p x)]
  unfold flaggedConditionalError extensionError
  calc
    (∑ x : Fin n → Fin 2, flaggedWeight p x * traceNorm ((R.applyState (flaggedPureVector n x).state).matrix -
        ((flaggedQutritState p).tensorPowerBipartite n).matrix)) =
      ∑ x : Fin n → Fin 2, traceNorm (stateBlock (((Channel.idChannel (Fin n → Fin 2)).prod R).applyState
          (flaggedPurification p n).state) x -
        stateBlock ((flaggedPurification p n).state.marginalA.prod
          ((flaggedQutritState p).tensorPowerBipartite n)) x) :=
      Finset.sum_congr rfl fun x _ => (hnorm x).symm
    _ ≤ _ := h

/-- If different flag strings never leak into each other, the output is block
diagonal with the flag-conditional outputs as blocks. -/
theorem flaggedOutput_eq_blockState (p : unitInterval) (n : ℕ)
    (R : Channel (QutritString n × QutritString n) (QutritString n × QutritString n))
    (h : ∀ x y : Fin n → Fin 2, x ≠ y → ∀ i i' : QutritString n × QutritString n,
      (((Channel.idChannel (Fin n → Fin 2)).prod R).applyState
        (flaggedPurification p n).state).matrix (x, i) (y, i') = 0) :
    ((Channel.idChannel (Fin n → Fin 2)).prod R).applyState (flaggedPurification p n).state =
      blockState (flaggedWeight p) (fun x => R.applyState (flaggedPureVector n x).state)
        (flaggedWeight_nonneg p) (sum_flaggedWeight p n) := by
  apply State.ext
  ext ⟨x, i⟩ ⟨y, i'⟩
  rw [blockState_matrix_def, blockDiagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    show stateBlock (((Channel.idChannel (Fin n → Fin 2)).prod R).applyState
        (flaggedPurification p n).state) x i i' = _
    rw [flaggedOutput_block p n R x]
    simp
  · rw [ite_eq_right (t := (((flaggedWeight p x : ℝ) : ℂ) •
        (R.applyState (flaggedPureVector n x).state).matrix) i i') hxy, h x y hxy i i']

/-- If different flag strings never leak into each other, the reference error
is exactly the average flag-conditional error. -/
theorem extensionError_eq_flaggedConditionalError (p : unitInterval) (n : ℕ)
    (R : Channel (QutritString n × QutritString n) (QutritString n × QutritString n))
    (h : ∀ x y : Fin n → Fin 2, x ≠ y → ∀ i i' : QutritString n × QutritString n,
      (((Channel.idChannel (Fin n → Fin 2)).prod R).applyState
        (flaggedPurification p n).state).matrix (x, i) (y, i') = 0) :
    extensionError R ((flaggedQutritState p).tensorPowerBipartite n) (flaggedPurification p n).state =
      flaggedConditionalError p n R := by
  unfold extensionError flaggedConditionalError
  rw [flaggedOutput_eq_blockState p n R h, flaggedTarget_eq_blockState p n]
  exact traceNorm_blockState_sub_same_weight _ _ _
    (flaggedWeight_nonneg p) (sum_flaggedWeight p n)

/-- The identity on the reference tensored with a replacer channel: a
re-proval of the replacer product formula, since the analogous lemma in
`Decoupling.LOCC.Purification` is private. -/
theorem id_prod_replacer_applyState {r a : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] (ρ : State a) (τ : State (Prod r a)) :
    ((Channel.idChannel r).prod (Channel.replacer ρ)).applyState τ =
      τ.marginalA.prod ρ := by
  apply State.ext
  ext rx rx'
  change MatrixMap.kron (Channel.idChannel r).map (Channel.replacer ρ).map
    τ.matrix rx rx' = (τ.marginalA.prod ρ).matrix rx rx'
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  change (Channel.replacer ρ).map
      (fun j j' : a => τ.matrix (rx.1, j) (rx'.1, j')) rx.2 rx'.2 =
    (∑ j, τ.matrix (rx.1, j) (rx'.1, j)) * ρ.matrix rx.2 rx'.2
  have hmap := Channel.replacer_map (a := a) ρ
    (fun j j' : a => τ.matrix (rx.1, j) (rx'.1, j'))
  have hentry := congrFun (congrFun hmap rx.2) rx'.2
  calc
    _ = (Matrix.trace (fun j j' : a => τ.matrix (rx.1, j) (rx'.1, j')) • ρ.matrix)
        rx.2 rx'.2 := hentry
    _ = _ := by simp [Matrix.trace, Matrix.diag]

/-- Output of the replacer channel on the flagged purification. -/
theorem flaggedReplacer_output (p : unitInterval) (n : ℕ) :
    ((Channel.idChannel (Fin n → Fin 2)).prod
      (Channel.replacer ((flaggedQutritState p).tensorPowerBipartite n))).applyState
        (flaggedPurification p n).state =
      (flaggedPurification p n).state.marginalA.prod
        ((flaggedQutritState p).tensorPowerBipartite n) :=
  id_prod_replacer_applyState _ _

/-- The replacer channel never mixes different flag strings, so it satisfies
the hypothesis of the exact error formula. -/
theorem flaggedReplacer_offDiagonal (p : unitInterval) (n : ℕ) {x y : Fin n → Fin 2}
    (hxy : x ≠ y) (i i' : QutritString n × QutritString n) :
    (((Channel.idChannel (Fin n → Fin 2)).prod
      (Channel.replacer ((flaggedQutritState p).tensorPowerBipartite n))).applyState
        (flaggedPurification p n).state).matrix (x, i) (y, i') = 0 := by
  classical
  rw [flaggedReplacer_output]
  simp only [State.prod, Matrix.kronecker, Matrix.kroneckerMap_apply,
    flaggedPurification_marginalA_matrix]
  rw [ite_eq_right (t := ((flaggedWeight p x : ℝ) : ℂ)) hxy, zero_mul]

/-- For the replacer, the reference error equals the (vanishing) flag-conditional
error. -/
theorem extensionError_replacer_eq_flaggedConditionalError (p : unitInterval) (n : ℕ) :
    extensionError (Channel.replacer ((flaggedQutritState p).tensorPowerBipartite n))
        ((flaggedQutritState p).tensorPowerBipartite n) (flaggedPurification p n).state =
      flaggedConditionalError p n
        (Channel.replacer ((flaggedQutritState p).tensorPowerBipartite n)) :=
  extensionError_eq_flaggedConditionalError p n _ (fun _x _y hxy _ _ => flaggedReplacer_offDiagonal p n hxy _ _)

end

end Decoupling.LOCC
