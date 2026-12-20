# Representation theory, shuffle information and the threshold

## #7 · Decoupling.Representation

`CoefficientDecoder` proves `exists_coefficient_notMem L U P hne hz` by lifting
rows orthogonally to the kernel of the coefficient map. Its specialization is

```lean
occupied_exists_coefficient_notMem (s h : ℕ) (D : Mat r) (C : PolarControl r)
    (P : CMatrix (EIndex r (s+h) s D C)) (hne : P ≠ 0)
    (hz : P * occupiedProjection s h D C = 0) :
    ∃ i j, (fun U ↦ (P * (occupiedShift s h D C U).1) i j) ∉
      Submodule.span ℂ (Set.range fun ab : Word r h × Word r h ↦
        fun U ↦ diagUnitaryMatrix r h U ab.1 ab.2)
```

- `CoefficientDecoderBridge` gives `mul_decoderProjection_eq_iff_coefficients_mem`
  and `occupied_exists_coefficient_notMem_of_failure s h D C P hP hne hf` for
  `hP : 0 ≤ P`, `hne : P ≠ 0`, `hf : (1 - occupiedProjection s h D C) * P = P`.
- `CoefficientHomogeneous` gives `coefficient_mem_of_scaling f p hp hs` by extracting
  degree `h` on the unit circle. It uses `RegularDensity.infinite_unit_phases`.
  `Achievability.Universal` already uses this and the preceding failure lemma.
- `CoefficientDecoderPolynomial` gives `mul_occupiedProjection_eq_iff_polynomial`
  for arbitrary matrices. Regression suite in `CoefficientDecoderExamples`.
- `Isotypic` and `IsotypicCount` give unique joint blocks and
  `exists_bounded_isotypic_decomposition r n hr` with at most `(n+1)^(r-1)`
  blocks for positive `r`. The classification below uses this count.
  Regression suite in `IsotypicCountExamples`.

### Young diagrams and complex Specht modules

Import `Decoupling.Representation.SchurWeyl` for the entire new chain or
`Decoupling.Representation.SpechtResolution` for the symmetric-group classification alone.
These additions are independent of the proof of `eqFree_general`.

- `YoungShapes` and `YoungIsotypic` give
  `youngDiagramBlockEquiv r n : BoundedYoungDiagram r n ≃ IsotypicProjection r n`.
  The source uses mathlib diagrams with `Y.card = n` and `Y.colLen 0 ≤ r`.
  The target consists of the actual joint projections, with no chosen enumeration.
- `YoungColumns`, `YoungDominance`, `SpechtVector` and `SpechtModule` construct the
  row-tabloid model and the cyclic span of a column-antisymmetrized tabloid.
  `SpechtCyclic` and `SpechtIrreducible` prove irreducibility by Maschke splitting
  and uniqueness of the column-sign line. `SpechtSupport` separates blocks by dominance.
- `SpechtRegular` and `SpechtClassification` prove `diagramSpecht_irreducible` and
  `specht_classification ρ`. For any irreducible complex representation of
  `Equiv.Perm (Fin n)`, exactly one diagram of size `n` gives an equivalent
  Specht representation. No finite-dimensionality input is required.
- `SpechtShape` and `SpechtIsotypic` give `specht_equiv_iff_shape` across alphabet
  sizes and `diagramSpecht_embeds_iff` for occurrence in the tensor power.
  `SpechtResolution` proves `spechtProjection_orthogonal`, `sum_spechtProjection`
  and `range_spechtProjection`. Each range is the sum of all intertwiner images
  from the corresponding Specht module.

### Tensor decomposition and the Weyl bound

- `SpechtDirectSum` proves that the projection ranges form an internal direct
  sum. `SpechtTensor` proves injectivity of evaluation by Schur's lemma and
  Jacobson density. In `SchurWeyl`, the map `schurWeylEquiv` is the linear equivalence
  from the sum of `SpechtFactor Y ⊗[ℂ] WeylFactor Y` to `WordSpace r n`.
  `schurWeylEquiv_joint` separates both actions on pure tensors.
  `sum_specht_weyl_finrank` gives the dimension identity.
- `WeylMultiplicity` realizes the collective factor as a space of permutation
  intertwiners. `weyl_irreducible` and `weyl_shape_eq_of_equiv` give irreducibility
  and separation for the labels occurring here.
- `WeylHighest`, `WeylTriangular`, `WeylCount` and `WeylDimension` prove
  `weyl_dimension_le p` by reducing the orbit to lower unitriangular matrices.
  The resulting bound is `(n + 1) ^ (r * (r - 1) / 2)`. This argument does
  not need the product formula for the exact dimension.
- `WeylLog` and `WeylShuffle` give `shuffle_dimension_log_le r n hr`, the second
  inequality in `sm:eq:shuffleinfo` for positive rank.

The regression modules include `SpechtResolutionExamples`,
`WeylShuffleExamples` and `SchurWeylExamples`.

### Shuffle information

Both inequalities of `sm:eq:shuffleinfo` are proved, in bits. Import
[`ShuffleInformationPhysical`](../Decoupling/Representation/ShuffleInformationPhysical.lean).
For a single-pair state `ω`, an arbitrary finite reference and any extension
`ρ` with `hρ : ρ.marginalA = ω.tensorPowerBipartite n`, use
`physicalShuffle_mutualInformation_le n ω ρ hρ` for the diagram bound and
`physicalShuffle_mutualInformation_le_log n ω ρ hρ` for the final bound.
The state `physicalShuffledState n ρ` applies the shared permutation channel
to both laboratories and the identity to the reference. With $r$ the rank of
$ω$ and $d_Y$ the dimension of the collective factor, the bounds are

$$
I(X^n:R) \le \log_2\sum_Y d_Y^2
\le \log_2\#\{Y\}+2\max_Y\log_2 d_Y
\le (r^2-1)\log_2(n+1).
$$

- `ShuffleSSA`, `ShufflePurification` and `ShufflePurificationBound` apply
  strong subadditivity to the canonical purification. The entropy across
  the two copies of the physical register bounds the original mutual information.
- `ShuffleEntropyRank` restricts the spectrum to its nonzero eigenvalues.
  `ShuffleRank` shows that every reference slice of the shuffled square root
  belongs to the permutation commutant. `ShuffleCommutant` embeds this space
  into the product of endomorphism spaces on the diagram multiplicities.
- [`ShuffleInformation`](../Decoupling/Representation/ShuffleInformation.lean)
  proves `shuffle_mutualInformation_le_log_sum` for every word-space input.
  For positive support dimension, `shuffle_mutualInformation_le_weyl` uses
  the exact `WeylFactor` of `schurWeylEquiv`.
- `ShuffleSpectralSupport`, `ShufflePromise`, `ShufflePhysical` and
  `ShuffleIsometry` transfer the result to the physical channel. The proof
  allows rank one, repeated eigenvalues and arbitrary correlations with the reference.

[ShuffleInformationExamples](../Decoupling/Representation/ShuffleInformationExamples.lean)
checks the two bounds, the physical channel, rank one and the empty word.

## #24 · Decoupling.Converse

`ThresholdExtension` separates the necessary lower bounds from the upper bounds
using `eqFree`. `ThresholdGeneral` applies `Achievability.eqFree_general`.


- `budgetUpper_general`, `threshold_sufficient_general` and
  `threshold_minBudget_upper_general` work for every state.
- `threshold_match_general`, `threshold_iff_general` and
  `threshold_minBudget_theta_general` give the three parts of Corollary
  `cor:threshold` under entanglement and a product vector in the support.
- `threshold_moderate_log_general` and `threshold_moderate_isTheta_general`
  require square-root ratio tending to infinity and budget ratio tending to zero.
  `threshold_minBudget_uniform_general` and `threshold_minBudget_isTheta_general`
  allow independent limits in length and positive tolerance.

See the [protocol review](ACCEPTANCE-PROTOCOLS.md) and [verification record](VERIFICATION.md).
