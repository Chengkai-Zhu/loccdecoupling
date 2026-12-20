import Decoupling.Achievability.FiniteQuadrature

open MeasureTheory Decoupling.Achievability

-- One set of nodes and weights works for every coordinate.
example {ι : Type} [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) (f : ℝ → ι → ℂ) (hf : Continuous f) :
    ∃ (M : ℕ) (y : Fin M → Set.Icc (0 : ℝ) 1) (w : Fin M → ℝ), (∀ l, 0 < w l) ∧
      ∑ l, w l = 1 ∧ ∀ i, ∑ l, w l • f (y l) i = ∫ x, f x i ∂μ :=
  exists_finite_quadrature μ id aemeasurable_id isCompact_Icc hs f hf

#print axioms exists_finite_quadrature
