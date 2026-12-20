import Decoupling.LOCC.SchmidtRankOverlap

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

universe u

example {a : Type u} [Fintype a] [DecidableEq a]
    (M : CMatrix a) {r : ℝ}
    (hrank : (Module.finrank ℂ (LinearMap.range M.toEuclideanLin) : ℝ) ≤ r) :
    Complex.normSq M.trace ≤ r * hilbertSchmidtSq M :=
  normSq_trace_le_rankBound_mul_hilbertSchmidtSq M hrank

example {a : Type u} [Fintype a] [DecidableEq a]
    (ψ : PureVector (Prod a a)) :
    hilbertSchmidtSq ψ.amplitudeMatrix = 1 :=
  hilbertSchmidtSq_amplitudeMatrix ψ

example {a : Type u} [Fintype a] [DecidableEq a] [Nonempty a]
    (ψ : PureVector (Prod a a)) :
    (PureVector.maximallyEntangled (Equiv.refl a)).overlapSq ψ =
      Complex.normSq ψ.amplitudeMatrix.trace / (Fintype.card a : ℝ) :=
  maximallyEntangled_overlapSq_eq ψ

example {a : Type u} [Fintype a] [DecidableEq a] [Nonempty a]
    (ψ : PureVector (Prod a a)) {r : ℝ}
    (hrank : (Module.finrank ℂ
      (LinearMap.range ψ.amplitudeMatrix.toEuclideanLin) : ℝ) ≤ r) :
    (PureVector.maximallyEntangled (Equiv.refl a)).overlapSq ψ ≤
      r / (Fintype.card a : ℝ) :=
  maximallyEntangled_overlapSq_le_of_rankBound ψ hrank

end

end Decoupling.LOCC
