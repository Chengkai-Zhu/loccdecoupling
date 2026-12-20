import QIT.States.Purification.ReferenceUnitary
import QIT.States.TraceNorm.Variational

/-!
# Ray projectors and reflection tests

For a pure vector `u`, `rayProjector u` is `|u⟩⟨u|` and `rayWeight u X` is
`⟨u|X|u⟩`.  For an orthonormal family, the projectors are mutually orthogonal,
and the reflection `1 - 2 ∑_{i ∈ t} |u_i⟩⟨u_i|` through any set of rays is
unitary.  The trace-norm variational bound therefore gives
`|Tr X - 2 ∑_{i ∈ t} ⟨u_i|X|u_i⟩| ≤ ‖X‖₁`, a lower bound on the trace norm in
terms of ray weights.
-/

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- The rank-one projector onto a pure vector. -/
def rayProjector {S : Type} [Fintype S] [DecidableEq S] (u : PureVector S) : CMatrix S :=
  rankOneMatrix u.amp

/-- Weight of an operator on a ray: `⟨u|X|u⟩`. -/
def rayWeight {S : Type} [Fintype S] [DecidableEq S] (u : PureVector S) (X : CMatrix S) : ℂ :=
  ∑ s, ∑ s', star (u.amp s) * X s s' * u.amp s'

theorem rayProjector_apply {S : Type} [Fintype S] [DecidableEq S]
    (u : PureVector S) (s s' : S) :
    rayProjector u s s' = u.amp s * star (u.amp s') := rfl

/-- The ray projectors are Hermitian. -/
theorem star_rayProjector {S : Type} [Fintype S] [DecidableEq S] (u : PureVector S) :
    star (rayProjector u) = rayProjector u :=
  (rankOneMatrix_pos u.amp).isHermitian.eq

/-- The ray projectors have trace one. -/
theorem trace_rayProjector {S : Type} [Fintype S] [DecidableEq S] (u : PureVector S) :
    (rayProjector u).trace = 1 :=
  u.trace_rankOne_eq_one

/-- The trace of an operator against a ray projector is the ray weight. -/
theorem trace_mul_rayProjector {S : Type} [Fintype S] [DecidableEq S]
    (u : PureVector S) (X : CMatrix S) :
    (X * rayProjector u).trace = rayWeight u X := by
  unfold rayWeight
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rayProjector,
    rankOneMatrix_apply]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro s' _
  ring

/-- The weight of a pure state on a ray is the squared overlap. -/
theorem rayWeight_state {S : Type} [Fintype S] [DecidableEq S] (u v : PureVector S) :
    rayWeight u v.state.matrix = Complex.normSq (u.overlap v) := by
  classical
  simp only [rayWeight, PureVector.state_matrix, rankOneMatrix_apply, PureVector.overlap]
  rw [Complex.normSq_eq_conj_mul_self]
  have hstar : (starRingEnd ℂ) (∑ i, star (u.amp i) * v.amp i) =
      ∑ i, star (v.amp i) * u.amp i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    show star (star (u.amp i) * v.amp i) = _
    rw [star_mul, star_star]
  rw [hstar]
  rw [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro s' _
  ring

/-- The weight of a rank-one operator on a ray is the squared overlap with its
amplitude. -/
theorem rayWeight_rankOne {S : Type} [Fintype S] [DecidableEq S]
    (u : PureVector S) (v : S → ℂ) :
    rayWeight u (rankOneMatrix v) = Complex.normSq (∑ s, star (u.amp s) * v s) := by
  classical
  simp only [rayWeight, rankOneMatrix_apply]
  rw [Complex.normSq_eq_conj_mul_self]
  have hstar : (starRingEnd ℂ) (∑ i, star (u.amp i) * v i) =
      ∑ i, star (v i) * u.amp i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    show star (star (u.amp i) * v i) = _
    rw [star_mul, star_star]
  rw [hstar]
  rw [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro s' _
  ring

/-- Orthogonal rays have orthogonal projectors. -/
theorem rayProjector_mul_of_orthonormal {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Type} [Fintype S] [DecidableEq S] (u : ι → PureVector S)
    (hu : ∀ i j, (u i).overlap (u j) = if i = j then 1 else 0) (i j : ι) :
    rayProjector (u i) * rayProjector (u j) =
      if i = j then rayProjector (u i) else 0 := by
  have hdot : ∀ i j : ι, (star (u i).amp) ⬝ᵥ (u j).amp = if i = j then 1 else 0 :=
    fun i j => hu i j
  by_cases hij : i = j
  · subst hij
    show Matrix.vecMulVec (u i).amp (star (u i).amp) *
        Matrix.vecMulVec (u i).amp (star (u i).amp) = _
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, hdot i i]
    simp
    rfl
  · show Matrix.vecMulVec (u i).amp (star (u i).amp) *
      Matrix.vecMulVec (u j).amp (star (u j).amp) = _
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, hdot i j]
    simp [hij]

/-- The sum of a finite set of ray projectors is Hermitian. -/
theorem star_sum_rayProjector {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Type} [Fintype S] [DecidableEq S] (u : ι → PureVector S) (t : Finset ι) :
    star (∑ i ∈ t, rayProjector (u i)) = ∑ i ∈ t, rayProjector (u i) := by
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => star_rayProjector (u i)

/-- The sum of a finite set of pairwise orthogonal ray projectors is
idempotent. -/
theorem sum_rayProjector_mul_sum_rayProjector {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Type} [Fintype S] [DecidableEq S] (u : ι → PureVector S)
    (hu : ∀ i j, (u i).overlap (u j) = if i = j then 1 else 0) (t : Finset ι) :
    (∑ i ∈ t, rayProjector (u i)) * (∑ j ∈ t, rayProjector (u j)) =
      ∑ i ∈ t, rayProjector (u i) := by
  rw [Finset.sum_mul_sum]
  simp only [rayProjector_mul_of_orthonormal u hu]
  calc
    (∑ i ∈ t, ∑ j ∈ t, (if i = j then rayProjector (u i) else 0)) =
        ∑ i ∈ t, rayProjector (u i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        have hij : i ≠ j := fun h => hj h.symm
        simp [hij]
      · intro hnot
        exact absurd hi hnot

/-- Reflection through the rays indexed by a finite set. -/
def rayReflection {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Type} [Fintype S] [DecidableEq S] (u : ι → PureVector S) (t : Finset ι) : CMatrix S :=
  1 - (2 : ℂ) • ∑ i ∈ t, rayProjector (u i)

/-- The reflection through a Hermitian idempotent is unitary. -/
theorem one_sub_two_smul_mul_star {S : Type} [Fintype S] [DecidableEq S]
    (Q : CMatrix S) (hQ : Q * Q = Q) (hstar : star Q = Q) :
    (1 - (2 : ℂ) • Q) * star (1 - (2 : ℂ) • Q) = 1 := by
  have h2 : star (2 : ℂ) = 2 := by norm_num
  rw [star_sub, star_one, star_smul, h2, hstar]
  rw [mul_sub, sub_mul, sub_mul, one_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQ]
  norm_num
  module

/-- The reflection through a set of orthonormal rays is unitary. -/
theorem rayReflection_mem_unitaryGroup {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Type} [Fintype S] [DecidableEq S] (u : ι → PureVector S)
    (hu : ∀ i j, (u i).overlap (u j) = if i = j then 1 else 0) (t : Finset ι) :
    rayReflection u t ∈ Matrix.unitaryGroup S ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  exact one_sub_two_smul_mul_star _ (sum_rayProjector_mul_sum_rayProjector u hu t)
    (star_sum_rayProjector u t)

/-- Trace of an operator against the reflection. -/
theorem trace_mul_rayReflection {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Type} [Fintype S] [DecidableEq S] (u : ι → PureVector S) (t : Finset ι)
    (X : CMatrix S) :
    (X * (rayReflection u t : CMatrix S)).trace =
      X.trace - 2 * ∑ i ∈ t, rayWeight (u i) X := by
  simp only [rayReflection, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.mul_one, Matrix.trace_sum, smul_eq_mul,
    Finset.mul_sum, trace_mul_rayProjector]

/-- Trace-norm lower bound by the reflection test. -/
theorem traceNorm_ge_abs_trace_sub {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Type} [Fintype S] [DecidableEq S] (u : ι → PureVector S)
    (hu : ∀ i j, (u i).overlap (u j) = if i = j then 1 else 0) (t : Finset ι)
    (X : CMatrix S) :
    Complex.abs (X.trace - 2 * ∑ i ∈ t, rayWeight (u i) X) ≤ traceNorm X := by
  have h := traceNorm_variational_unitary_abs_trace_le X
    ⟨rayReflection u t, rayReflection_mem_unitaryGroup u hu t⟩
  rw [trace_mul_rayReflection] at h
  exact h

end

end Decoupling.LOCC
