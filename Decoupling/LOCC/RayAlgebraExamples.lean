import Decoupling.LOCC.RayAlgebra

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

section Examples

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Type} [Fintype S] [DecidableEq S]

/-- Orthogonal rays have orthogonal projectors. -/
example (u : ι → PureVector S)
    (hu : ∀ i j, (u i).overlap (u j) = if i = j then 1 else 0) (i j : ι) :
    rayProjector (u i) * rayProjector (u j) =
      if i = j then rayProjector (u i) else 0 :=
  rayProjector_mul_of_orthonormal u hu i j

/-- The ray projectors are Hermitian and have trace one. -/
example (u : ι → PureVector S) (i : ι) :
    star (rayProjector (u i)) = rayProjector (u i) :=
  star_rayProjector (u i)

example (u : ι → PureVector S) (i : ι) :
    (rayProjector (u i)).trace = 1 :=
  trace_rayProjector (u i)

/-- The trace of an operator against a ray projector is the ray weight. -/
example (u : ι → PureVector S) (i : ι) (X : CMatrix S) :
    (X * rayProjector (u i)).trace = rayWeight (u i) X :=
  trace_mul_rayProjector (u i) X

/-- The weight of a rank-one operator on a ray is the squared overlap. -/
example (u : ι → PureVector S) (i : ι) (v : PureVector S) :
    rayWeight (u i) (v.state.matrix) = Complex.normSq ((u i).overlap v) :=
  rayWeight_state _ _

/-- The weight of a rank-one operator on a ray is the squared overlap. -/
example (u : ι → PureVector S) (i : ι) (v : S → ℂ) :
    rayWeight (u i) (rankOneMatrix v) =
      Complex.normSq (∑ s, star ((u i).amp s) * v s) :=
  rayWeight_rankOne _ _

/-- The reflection through a set of orthonormal rays is unitary. -/
example (u : ι → PureVector S)
    (hu : ∀ i j, (u i).overlap (u j) = if i = j then 1 else 0) (t : Finset ι) :
    rayReflection u t ∈ Matrix.unitaryGroup S ℂ :=
  rayReflection_mem_unitaryGroup u hu t

/-- Trace of an operator against the reflection. -/
example (u : ι → PureVector S) (t : Finset ι) (X : CMatrix S) :
    (X * (rayReflection u t : CMatrix S)).trace =
      X.trace - 2 * ∑ i ∈ t, rayWeight (u i) X :=
  trace_mul_rayReflection u t X

/-- Trace-norm lower bound by the reflection test. -/
example (u : ι → PureVector S)
    (hu : ∀ i j, (u i).overlap (u j) = if i = j then 1 else 0) (t : Finset ι)
    (X : CMatrix S) :
    Complex.abs (X.trace - 2 * ∑ i ∈ t, rayWeight (u i) X) ≤ traceNorm X :=
  traceNorm_ge_abs_trace_sub u hu t X

/-- Regression: the reflection through no ray is the identity. -/
example (u : ι → PureVector S) :
    (rayReflection u ∅ : CMatrix S) = 1 := by
  simp [rayReflection]

/-- Regression: for a single orthonormal ray, the reflection is `1 - 2 P`. -/
example (u : ι → PureVector S) (i : ι) :
    (rayReflection u {i} : CMatrix S) = 1 - (2 : ℂ) • rayProjector (u i) := by
  simp [rayReflection]

end Examples

end Decoupling.LOCC
