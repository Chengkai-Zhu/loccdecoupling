# Integration notes

[Verification record](VERIFICATION.md) · [Reliability](RELIABILITY.md) · [Mixed-state conversion](COST.md)

The sections below explain how the protocol components connect. The historical
module notes record what intermediate lemmas require. For the final statements
and their assumptions see the [result table](../README.md#main-results).

## Decoder and joint Haar law · #14, #16 and #19

- [x] [ShuffleTransfer](../Decoupling/Representation/ShuffleTransfer.lean)
  proves classical communication of the two-outcome instrument and
  exact replacement on failure. The success branch teleports only data.
- [x] [ShuffleDecoder](../Decoupling/Representation/ShuffleDecoder.lean)
  supplies `exists_vacancy_post` and `exists_finiteDecoder_post` at
  $h\lceil\log_2 |B|\rceil$ Bell pairs. Both
  [UniversalReduction](../Decoupling/Achievability/UniversalReduction.lean)
  and [UniversalPower](../Decoupling/Achievability/UniversalPower.lean)
  use this coefficient. The older in-band flag construction remains
  available separately.
- [x] [DetectionByAveraging](../Decoupling/Achievability/DetectionByAveraging.lean)
  proves the joint Dirichlet law in all positive complex dimensions.
  See [the distribution and its tests](ACCEPTANCE-REPRESENTATION.md#joint-distribution-in-line-811).
- [x] The [central audit](../Decoupling/Audit.lean) includes all 22 additions.
  The [comparator](../comparator/README.md) checks the decoder budget and the
  Haar law, including their dependencies.

## Reliability and conversion

[CostGeneral](../Decoupling/LOCC/CostGeneral.lean) establishes continuity
and attainment. [Direct repair](ORACLE.md) and [collective measurement](COST.md)
both give the conversion theorem for arbitrary targets and distillable
sources. The [acceptance review](ACCEPTANCE-PROTOCOLS.md) specifies the
order of limits and exact marginal return.

<details>
<summary>Historical module notes and intermediate hypotheses</summary>

## #30 marginal reciprocal

- `MixedRepairMarginal` and `MixedRepairMarginalExamples` are ready.
  `MixedMarginalBlock.append` and `.repeatBlock` preserve the maximum
  marginal error. `.tile` uses exact teleportation for the short remainder.
- `MixedRepairDiagonal` and `MixedRepairDiagonalExamples` are ready.
  `achievableMarginalPrepRate_inv_of_lt` selects one near-minimizing protocol
  per output length. `conversionRateMarginal_phi2_eq_inv` proves
  R_m(Φ₂ → σ) = C_m(σ)⁻¹ without assumptions, including zero and infinity.
  This argument does not bound the sum of joint errors from repeated blocks.

## #26 binary mixtures

- `ReliabilityRouting` and `ReliabilityRoutingExamples` are ready.
  `reliabilityRoute` gives a free LOCC tree for each binary string when both
  input stocks suffice. `reliabilityString_average` proves that the weighted
  average is the IID mixture. A single randomized protocol with overflow
  control and the limiting cost estimate are still needed for convexity.

## #30 physical inputs

- `ConversionPhysical` and `ConversionPhysicalExamples` are ready. The theorem
  `MultiRoundLOCC.exists_zeroLabel_realization` reconstructs a tree with unchanged
  instruments and realization. Cost labels in Core do not supply any physical
  inputs. `protocolEffectiveChannel_realizable` keeps the full physical budget
  and proves `BellRealizable` for arbitrary output registers. No extra hypothesis.
  This alone does not give column separation or repair.

## #25 and #26

- `ReliabilityEntropy` and `ReliabilityEntropyExamples` are ready.
  `reliabilityECFinite`, `reliabilityRelativeEntropy_nonneg` and
  `reliabilityRelativeEntropy_convex` prove finiteness of the operational cost,
  nonnegativity of relative entropy, and convexity in the first argument
  unconditionally, including singular references. The final cost reduction is described below.

## #30 preparation

- `MixedRepairPreparation` and `MixedRepairPreparationExamples` are ready.
  `exists_bellPreparation_of_schmidtNumber` exactly prepares any mixed state
  of Schmidt number at most 2^k from k physical Bell pairs with no extra
  resource. `schmidtNumber_le_repair_budget` supplies the dimension bound for
  every number of copies including zero. Both are unconditional.

## #30 steps

- `ConversionSteps` and `ConversionStepsExamples` are ready. `ConversionStep`
  includes a Bell-realizable channel. The lemmas `trans`, `before`, `after`,
  `idle` and `separate` implement composition with additive error, local
  changes of layout, an idle bipartite register and a single column step on
  an arbitrary extension. The last uses the specified protocol's error bound.
  Iteration and the identification of the ideal comparison states are separate.

## #25

- `ReliabilityFaithful` and `ReliabilityFaithfulExamples` are ready.
  `reliabilityRelativeEntropy_faithful` proves that zero relative entropy
  implies equality without a full-rank or nondegeneracy assumption.

## #28

- `ExactInfimumCompact`, `ExactInfimumComponent` and both matching
  `Examples` are ready. The Schmidt number sublevel sets are compact and
  have positive minimum distance to an outside target when nonempty.
  `exists_weighted_schmidtNumber_one` uses a product vector in the support.
  `weighted_tensorPowerBipartite_le` and `schmidtNumber_tensorPowerBipartite_le_pow`
  pass the bounds to powers. The operational lower bound follows in `ExactInfimum`.

## #30 repair

- `MixedRepair` and `MixedRepairExamples` are ready.
  `exists_appendCopies_realizable` and `exists_mixedRepair_finite` implement the
  two append operations and the given tree with budget k+(2a+1)L. The final
  error is bounded by the input error plus the ideal-input error.
  `mixedRepair_of_distance_zero` needs no external conversion result.
  `mixedRepair_of_schmittSutter` is conditional on `SchmittSutterLemma21`.
  `MixedRepair.protocols` gives actual adaptive trees with a uniform bound
  over inputs. See `schmittSutterNear_general` and `mixedRepair_modulus` for the general case.

## #28 operational gap

- `ExactInfimum` and `ExactInfimumExamples` are ready.
  `exists_binary_schmidtNumber_gap` and `exists_weighted_iidOperationalError_lower`
  give the quantitative bound with a single positive weight before choosing
  n and b, using a true minimizer in the Schmidt class. The product vector
  assumption yields `iidOperationalError_pos_of_lt_exactBellBudget`,
  `iidOperationalError_eq_zero_iff_exactBellBudget_le` and
  `iidOperationalError_eq_zero_iff_zeroErrorBudget`. No LOCC closure assumption.

## #30 tensor products and rows

- `ConversionTensor` and `ConversionTensorExamples` are ready. The local
  rearrangements `bipartiteProd_join` and `bipartiteProd_exch` and the physical
  steps `ConversionStep.tensor`, `idleLeft`, `copies` are unconditional.
- `ConversionRow` and `ConversionRowExamples` are ready. `rowParts_head` and
  `rowParts_tail` identify every marginal before and after splitting off the
  first pair. The proof uses the same swap convention as `pairMarginal`.

## #28 thresholds

- `ExactInfimumBudget` and `ExactInfimumBudgetExamples` are ready.
  `exists_isLeast_thresholdMinBudget` and `thresholdMinBudget_le_nat_iff`
  hold for every state at nonnegative tolerance. Under the product-vector
  assumption, `thresholdMinBudget_eq_exactBellBudget_near_zero` is local at
  each fixed n. `thresholdMinBudget_zero_eq_ceilLog2` and
  `n_mul_entanglementCost_le_thresholdMinBudget_zero` give the exact formula
  and cost lower bound at zero tolerance.

## #30 column lemma

- `ConversionColumnLayout` and its Examples are ready. `groupedRows_layout`
  is local, `groupedRows_head` gives the exact product column and
  `groupedRows_tail` the independent residual rows.
- `ConversionColumnProtocol` and its Examples are ready. `conversionColumnProtocol`
  is unconditional for any given one-column decoupler and its error bound.
  `conversionColumns_of_eqFree` proves the physical LOCC column lemma
  (sm:lem:columns) conditional only on eqFree for the common marginal. It
  chooses K,C,c before q,N,h and the row, uses (q−1)Kh Bell pairs and has
  full trace error at most (q−1)C exp(−ch²/N), including q=1. `ConversionStep`
  provides the tree via BellRealizable.
- `MixedRepairSchedule` and its Examples are ready. `MixedRepair.compose`
  and `MixedRepair.achievable` combine sublinear separation with repair
  and exact-length distillation, trimming unused input at each length.
  They need the fixed-block separation family, MixedRepair, and positive
  distillability. The global error includes the distillation error once.

## #25 and #26 reductions

- `ReliabilityReduction` and its Examples are ready. The mixture continuity
  argument and the two converse forms now require only
  `ReliabilityCostProperties` (copy additivity, adaptive monotonicity,
  Bell subadditivity and Winter continuity).
- `ReliabilityAttainment` and its Examples are ready.
  `reliabilityFeasible_compact`, `reliabilityReverseAttainment` at finite
  reverse divergence, and `reliabilityReverse_zero_iff` are unconditional.
  `reliabilityCost_continuous`, `reliabilityFeasibleAttainment` and
  `reliabilityMinimum` use the four cost properties.

## #27

- `ReliabilityDistill` and its Examples are ready.
  `preparation_distill_error_lower` bounds the sum of errors below by
  2(1−2^budget/2^q). `achievableDistillRate_le_achievablePrepRate` yields
  `distillableLeEntanglementCost` unconditionally. In particular
  `distillation_flaggedQutritState_eq` gives both rates equal to p.

## #30 fixed blocks and the outer limit

- `ConversionColumnFamily` and its Examples are ready. For fixed q, μ and
  an actual block producing a row with common marginal μ, given eqFree μ,
  `conversionColumnFamily` gives a physical family on mN source copies with
  B(N)/N → 0 and vanishing joint error. `ConversionStep.repeatBlock`
  supplies independent repetitions and `conversion_column_exp` handles the
  ceiling at N^(2/3).
- `MixedRepairLimit` and its Examples are ready. `MixedRepairBlocks.rate_le`
  takes the outer block limit under MixedRepairBlocks and positive
  distillability. The comparison also covers unbounded rates.

## Additional reliability results

- `ReliabilitySeparable` and its Examples are ready. Separable states have
  Schmidt number one and zero cost. `reliabilityCost_saturated` is unconditional.
  Its converse uses the four cost properties and faithfulness of the cost.
- `ReliabilityBounds` and its Examples are ready. The root and reverse
  bounds under cost properties also require the indicated convexity.
  Infinite reverse divergence is included.
- `ReliabilityDistillBell` and its Examples are ready. Both entanglement
  cost and distillable entanglement of phi2State equal one unconditionally.

## #30 public permutations

- `ConversionCoordinates`, `ConversionShuffle`, `ConversionAppend`,
  `ConversionSymmetry` and the four corresponding Examples are ready.
  `pairMarginal_coordinate` encodes a single coordinate update.
  `exists_conversionShuffle` constructs the physical broadcast protocol.
  `pairMarginal_permute` and `conversionSymmetrize` give a common marginal
  at full trace error no larger than the original maximum.
  `marginalError_append_le` applies to arbitrary correlated blocks.
  All results here are unconditional.
- `MixedRepairCatalyst` and its Examples are ready.
  `exists_mixedCatalyst_preparation` and `exists_mixedCatalyst_substitution`
  use positive distillability. A single finite source length works uniformly
  over all input lengths and all subsequent trees, with one approximation error.

## #25 monotonicity

- `ReliabilityMonotone` and its Examples are ready. `entanglementCost_realization_le`
  and `reliabilityEffective_mono` prove the adaptive monotonicity input
  unconditionally, including changes of input and output spaces.

## #30 marginal rate comparison

- `ConversionMarginal` and its Examples are ready.
  `mixedRepairBlocks_of_eqFree` connects arbitrary marginal trees to
  symmetrization, independent repetitions, column separation and repair.
  `conversionRateMarginal_le_of_eqFree` proves R_m ≤ R assuming E_D > 0,
  eqFree for states on the target systems, and `SchmittSutterNear` for the
  target. The latter states the external small-distance SS guarantee with
  its vanishing slope; the zero-distance branch is proved independently.
- `MixedRepairAmortization` and its Examples are ready.
  `MixedCatalystReuse.rate_le` handles the outer limit at positive
  distillability given the finite reuse tree property.

## #30 catalytic reuse and Bell-source preparation

- `ConversionCatalystLayout` and `ConversionCatalystReuse` and both Examples
  are ready. `CatalystLayout.idle_marginals`, `fresh_marginals`, `feed_state`
  and `prepend` keep the earlier output idle while passing the exact catalyst
  marginal to the next block. `mixedCatalystReuse` is unconditional.
  `conversionRateCatalyticMarginal_le_of_distillable` proves R_mc ≤ R_m
  assuming only E_D > 0. No eqFree or SS input is used for amortization.
- `MixedRepairBell` and `MixedRepairReciprocal` and both Examples are ready.
  `ConversionStep.bellPreparation`, `exists_mixedBell_conversion` and
  `inv_marginalPreparationCost_le_rate` are unconditional. Under
  MixedRepairBlocks for phi2State, `mixedRepair_dense_cost` supplies
  preparation at all lengths from dense fixed-block protocols;
  `MixedRepairBlocks.reciprocal` and `.cost_eq` follow.

## #25 Bell budget and grouping

- `ReliabilityBell` and `ReliabilityBlocks` and both Examples are ready.
  `entanglementCost_le_add_of_conversion` and `entanglementCost_appendBell_le`
  remove the Bell subadditivity hypothesis. `reliabilitySplit`, `reliabilityDiscard`,
  `reliabilityTrim`, `reliabilityGroup` and `reliabilityUngroup` give free
  IID rearrangements in both directions.

## #30 assembled conclusions

- `MixedConversion` and `MixedConversionExamples` are ready. This file imports
  the column, repair, amortization and fixed-block reciprocal proofs. `mixedConversion_of_eqFree` proves the four
  rate equalities for E_D > 0. `reciprocalRateIdentifications_of_eqFree` and
  `marginalPreparationCost_eq_of_eqFree` prove the Bell-source identities
  and C_m = E_C, with no distillability assumption on the target.
  All three results still require eqFree for all states on the target
  spaces and SchmittSutterNear for the target. No independent amortization,
  symmetrization, scheduling, cost or reciprocal hypothesis remains.

## #25 final cost reduction

- `ReliabilityAdditivity` and its Examples are ready.
  `entanglementCost_tensorPowerBipartite` proves identical-copy additivity
  for every positive copy number. `reliabilityCostProperties_of_winter`
  supplies all four cost properties using only `ReliabilityWinter`.
  `reliabilityRate_ge_of_winter` then yields the general converse.

## Second round — verified modules for integration

Every listed module has a matching compiled `Examples` module.

- #26 `ReliabilityConvexMix`, `ReliabilityConvexProtocol`, `ReliabilityConvex`.
  `entanglementCost_convex` is unconditional. Public sampling, two independent
  supplies, routing and binomial count concentration use a sublinear
  n^(3/4) allowance. Each branch satisfies the same hard budget.
- #26 `ReliabilityFaithfulness`. `reliabilityECFaithfulness` and
  `entanglementCost_pos_of_not_isSeparable` are unconditional.
- #25 `ReliabilityWinterOperational`, `ReliabilityWinterBoundary`.
  The strict operational bound holds for the limsup. The boundary reduction
  only needs cost convexity, supplied above. This argument does not prove
  the Winter continuity modulus itself.
- #30 `MixedSmallMixture`. `mixedRepair_binary` constructs LOCC repair
  from μ to (1−p)μ+pτ at slope p times the one-copy teleportation cost,
  with a uniform trace-distance estimate even on perturbed inputs.
- #25 `ReliabilityWinterFree`. `reliabilityConverseCost`,
  `reliabilityRate_ge_operational` (γ ≥ 0) and
  `reliabilityConverse_oneBit_limsup` are unconditional.
- #30 `MixedSmallStep`. `MixedRepair.schmittSutterLemma21` recovers
  the block lengths M+⌈M^(2/3)⌉+1 and M−⌈M^(2/3)⌉ from uniform repair.
  `schmittSutter_binary` gives the fixed-length result for binary mixtures.
- #26 `ReliabilityFaithfulnessScore` and `ReliabilityFaithfulnessSaturation`.
  `reliabilityScore_le_entanglementCost` bounds cost below by the squared
  local testing gap divided by 2 ln 2. Compactness gives uniform positivity
  below the reverse threshold. `reliabilityCost_saturated_iff_reverse`
  and `reliabilityCostMin_zero_iff_reverse` are unconditional for γ ≥ 0,
  including infinite reverse threshold. They do not use minimum attainment.
- #30 `MixedSmallOrder`. `mixedEigenvalueFloor`, `mixedDifferenceBound`,
  `mixedDomination` and `mixedResidual` give the spectral and mixture
  estimates from normalized trace distance.
- #26 `ReliabilityConvexBounds` proves the support and weight forms of
  the root bound, finite positive attained reverse threshold under the
  product-support hypotheses, the reverse rate bounds and positivity.
- #25 `ReliabilityWinterMarginal` proves unconditional lower semicontinuity
  of marginal preparation cost and `marginalPreparationCost_le_of_sparse`.
- #30 `MixedSmallNear`. `schmittSutterNear_posDef` proves the complete
  small-distance statement for positive definite targets. The radius
  is p times a positive spectral floor, with pL < η.
  `schmittSutterNear_separable` covers all separable targets at zero cost.
  Neither proof assumes eqFree. The general case follows in `RepairOracleGeneral`.
- #25 `ReliabilityWinterLiminf`. The marginal-cost liminf is unconditional.
  The original liminf follows from C_m = E_C at the target, and attainment
  follows from that equality throughout the feasible set.
- #30 `MixedSmallRates` proves `conversionRate_top_separable`,
  `mixedConversion_separable` and `marginalPreparationCost_eq_separable`
  without distillability or extension assumptions on the source.
- #30 `MixedUniversal` imports `Decoupling.Achievability.Universal`.
  `mixedConversion_fullRank` needs only a distillable source and a positive
  definite target. `reciprocalRateIdentifications_fullRank` and
  `marginalPreparationCost_eq_fullRank` need only target positivity.
  For arbitrary targets all three `_of_schmittSutter` versions have
  discharged eqFree. SchmittSutterNear remains explicit.
- #25 `ReliabilityLift` proves a purification approximation by amplitudes
  with each branch of Schmidt rank ≤ D, with norm error ≤ √‖σ−ρ‖₁.
- #25 `ReliabilityWinterNear` supplies `MixedRepair.cost_le`, local lower
  semicontinuity from correction, and `reliabilityMinimum_of_near` with
  only the singular entangled feasible targets requiring repair.
- #30 `MixedSmallRay` constructs `mixedRepair_to_ray` for arbitrary σ and
  a positive definite noise state ξ. For normalized distance ≤ p r, where
  ξ ≥ rI, the cost of reaching (1−p)σ+pξ is at most pL.
- #25 `ReliabilityLiftNormalize` recovers a normalized state with the
  prescribed Schmidt-number cap from branchwise approximations. The
  trace-norm error is ≤ 2ε. `ReliabilityWinterRank` derives the preparation
  liminf from the quantitative rank estimate.
- #30 `MixedEnvelope`. `marginalPreparationCost_eq_liminf` gives
  C_m(σ) = liminf_{μ→σ} E_C(μ) for every finite-dimensional state,
  including singular entangled states. The limit is over the neighborhood
  filter, with σ included. `marginalPreparationCost_eq_iff_lsc` proves
  that equality at σ is equivalent to lower semicontinuity of E_C at σ.
  The approximants come from symmetrizing a marginal preparation and
  applying eqFree to its actual common marginal. No repair assumption.
- #25 `ReliabilityConvexTruncate` supplies the tensor expansion with
  branchwise Schmidt-rank and amplitude error bounds. The revised
  `ReliabilityWinterNear` and its Examples have also passed targeted
  compilation with the direct import of `MixedUniversal`.
- #25 `ReliabilityConvexEstimate` proves the unconditional bound
  `entanglementCost_le_of_close_rank`. If SN(σ) ≤ 2^s, dim A ≤ 2^d,
  L is a positive integer and ‖σ−ρ‖₁ ≤ 2^(−2(L+1)), then
  E_C(ρ) ≤ s+1+d/L. `entanglementCost_upperSemicontinuous` holds on
  the entire state space, including singular states. This is the upper
  direction of continuity only.
- #25 `ReliabilityWinterJoint` closes the joint liminf unconditionally.
  `entanglementCost_le_liminf`, `reliabilityCostAccounting_liminf`,
  `reliabilityConverse_oneBit_liminf` and `reliabilityConverse_liminf`
  use the rank estimate above. The last two take γ > 0, with the γ = 0
  endpoint checked in Examples. No Winter, eqFree or local repair
  assumption enters this argument.

</details>
