import Decoupling.Achievability.PairCoordinates

/-!
Regression checks for the pair-coordinate interface (task T19): the public
declarations, verbatim restatements of the four main theorems, concrete
instances of the compactness, measure and representative statements, and the
kernel-axiom audit of the exported theorems.
-/

open scoped Matrix.Norms.Frobenius MatrixOrder BigOperators ComplexOrder Matrix
  InnerProductSpace

open Decoupling.Representation MeasureTheory Metric Set QIT QIT.TensorPower

namespace Decoupling.Achievability

#check PairCompact
#check isCompact_pairCompact
#check polarPair_mem_pairCompact
#check pairMeasure
#check isProbabilityMeasure_pairMeasure
#check integral_pairMeasure
#check exists_continuous_pair_representative

/-- The pair space is compact, restated verbatim. -/
example (r : ℕ) : IsCompact (PairCompact r) :=
  isCompact_pairCompact r

/-- The polar pair of every sphere point lies in the pair space, restated
verbatim. -/
example {r : ℕ} (C : PolarControl r) (A : MatSphere r) :
    polarPair C.control A ∈ PairCompact r :=
  polarPair_mem_pairCompact C A

/-- The pushforward pair measure is a probability measure, restated verbatim. -/
example {r : ℕ} (hr : 0 < r) (C : PolarControl r) :
    IsProbabilityMeasure (pairMeasure r C) :=
  isProbabilityMeasure_pairMeasure hr C

/-- Integral transfer, restated verbatim at `E = ℂ`. -/
example {r : ℕ} (C : PolarControl r) (g : Mat r × Mat r → ℂ) (hg : Measurable g) :
    ∫ xQ, g xQ ∂(pairMeasure r C) =
      ∫ A : MatSphere r, g (polarPair C.control A) ∂(sphereMeasure r) :=
  integral_pairMeasure C g hg

/-- Integral transfer for the constant function `1`. -/
example {r : ℕ} (C : PolarControl r) :
    ∫ _xQ : Mat r × Mat r, (1 : ℂ) ∂(pairMeasure r C) =
      ∫ _A : MatSphere r, (1 : ℂ) ∂(sphereMeasure r) :=
  integral_pairMeasure C (fun _ => (1 : ℂ)) measurable_const

/-- The canonical control gives a probability pair measure on `Mat 1 × Mat 1`. -/
example : IsProbabilityMeasure (pairMeasure 1 (sphereControl_polarControl 1)) :=
  isProbabilityMeasure_pairMeasure (by norm_num) (sphereControl_polarControl 1)

/-- Every vector of `regE`, in particular `0`, admits a bounded continuous
representative on `PairCompact r`. -/
example {r n s : ℕ} (D : Mat r) (C : PolarControl r) (_u : Register r)
    (hu : _u ∈ regE r n s D C) :
    ∃ (g : Mat r × Mat r → ℂ) (B : ℝ), ContinuousOn g (PairCompact r) ∧
      (∀ xQ ∈ PairCompact r, ‖g xQ‖ ≤ B) ∧
      g ∘ polarPair C.control =ᵐ[sphereMeasure r] (_u : MatSphere r → ℂ) :=
  exists_continuous_pair_representative D C _u hu

example {r n s : ℕ} (D : Mat r) (C : PolarControl r) :
    ∃ (g : Mat r × Mat r → ℂ) (B : ℝ), ContinuousOn g (PairCompact r) ∧
      (∀ xQ ∈ PairCompact r, ‖g xQ‖ ≤ B) ∧
      g ∘ polarPair C.control =ᵐ[sphereMeasure r] ((0 : Register r) : MatSphere r → ℂ) :=
  exists_continuous_pair_representative (n := n) (s := s) D C 0 (Submodule.zero_mem _)

/-- The pair measure is definitionally the pushforward of the sphere measure. -/
example (r : ℕ) (C : PolarControl r) :
    pairMeasure r C = (sphereMeasure r).map (polarPair C.control) := rfl

#print axioms isCompact_pairCompact
#print axioms polarPair_mem_pairCompact
#print axioms isProbabilityMeasure_pairMeasure
#print axioms integral_pairMeasure
#print axioms exists_continuous_pair_representative

end Decoupling.Achievability
