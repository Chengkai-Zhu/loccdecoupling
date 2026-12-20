# Certified content and module reference

This guide supplements the [overview](../README.md). The [verification record](VERIFICATION.md)
summarizes the final checks. Numerical labels such as #19 identify historical
proof tasks. Conditional reductions in the module descriptions record their
own inputs. The final statements and hypotheses appear in the [proof guide](DEVELOPMENT.md).
For the complete import list see [Decoupling.lean](../Decoupling.lean). The acceptance reviews
cover [representation and decoding](ACCEPTANCE-REPRESENTATION.md),
[adaptive simulation](ACCEPTANCE-SIMULATION.md) and
[operational protocols](ACCEPTANCE-PROTOCOLS.md).

## Lean module map

### Core operational semantics (`Decoupling/LOCC/`)

| Module | What it certifies |
|---|---|
| `Core.lean` | `MultiRoundLOCC` finite adaptive two-party tree (`.alice`/`.bob`/`.terminal`); `realization` is a constructed CPTP channel (no postselection); `ofOneWay_realization_map`; pathwise `maxBellCost` labels; local pre/post-processing closure |
| `Purification.lean` | every admissible finite-reference extension is a channel image of the canonical purification; `sSup_extensionErrorSet` = `canonicalPurificationError`; `extensionError_eq_canonicalPurificationError_of_purifies` |
| `Operational.lean` | `bellResource`, `appendBellResource`, `effectiveChannel`, `protocolError`, `operationalError`, `iidOperationalError`; `0 ≤ · ≤ 2`; both infimum principles |
| `ResourceMonotonicity.lean` | discarding unused physical Bell pairs (`discardHeadBellResource_*`, `enlargeProtocolSucc_*`); `operationalError_antitone`, `iidOperationalError_antitone` |
| `Preparation.lean` | exact-replacer interface (`protocolError_eq_zero_of_effectiveChannel_eq_replacer`); `operationalError_product_zero`, `iidOperationalError_product_zero` |
| `Teleportation.lean`, `TeleportationPreparation.lean`, `TeleportationPreparationProtocol.lean` | physical-resource identification `bellResource_eq_teleportationEntanglementResource`; lifted teleportation; exact preparation of every target whose Bob register is the supplied Bell tensor power (`teleportationPreparationProtocol_effectiveChannel`, `operationalError_teleportationTarget_zero`) |
| `GateSimulation.lean` (issue #17, partial) | unconditional rotation-gate/unitarity and finite-product algebra, operator-norm-to-full-trace-norm conversion on every finite reference, zero-additional-Bell majorization with a local phase, and exact stock preparation. `simulation_by_LOCC` is only a conditional assembly with fully explicit `hLie` and `hSim` hypotheses. The general theorem is in `GateSimulationComplex`. |
| `RotationGateExponential.lean` | `exp_involution`: for `K²=1`, `NormedSpace.exp ((I*x) • K) = cos x • 1 + I sin x • K` by exact even/odd exponential-series summation; `rotationGate_eq_exp` identifies every involution rotation gate with its matrix exponential. No Hermiticity, nonzero-angle or nonempty-type assumption is added |
| `GateSimulationLie.lean` (issue #17, `hLie` part B) | `exists_gateProduct_approx_exp`: for `K = ∑ᵢ cᵢ Aᵢ ⊗ Bᵢ` with Hermitian involution factors and every `δ > 0`, a finite list of rotation gates with involution factors, total absolute angle exactly `∑ᵢ |cᵢ|`, and `(gateProduct gates − exp(I·K))ᴴ (gateProduct gates − exp(I·K)) ≤ δ²·𝕀`. The exponential remainder estimates, the product estimate `‖∏ exp xᵢ − exp(∑ xᵢ)‖ ≤ T² eᵀ` (no smallness or commutativity assumption), the telescoping power estimate and the operator-norm-to-Loewner bridge are all proved in the module. This discharges the Lie product formula part of `hLie` for involution-form Hamiltonians. |
| `GateSimulationInvolution.lean` (issue #17, `hLie` part A) | `exists_involutionExpansion`: for `H = ∑ⱼ aⱼ Uⱼ ⊗ Vⱼ` Hermitian with unitary factors, an expansion `H = ∑ᵢ cᵢ Aᵢ ⊗ Bᵢ` in Hermitian involutions with `∑ᵢ |cᵢ| ≤ 2 ∑ⱼ |aⱼ|`. Building blocks: `unitary_hermPart_antiHermPart_contraction` (the Hermitian and anti-Hermitian parts of a unitary are Hermitian contractions in Loewner form), `exists_involutionExpansion_of_contraction` (a Hermitian contraction is a real combination of Hermitian involutions with total absolute coefficient at most `1`, by the spectral theorem and a product-weight convex combination of sign matrices), `hermitianPart_kronecker_identity`, `kronecker_involutionExpansion`. The Kronecker factor order is never swapped. No `Nonempty` hypothesis is added |
| `GateSimulationAssembly.lean` (issue #17, conditional on `hSim`) | `exists_hLie_gates` (the `hLie` witness: a gate list with involution factors, total absolute angle at most `2 ∑ⱼ |aⱼ|` and product `ε/6`-close to `exp(I·H)` in the Loewner form) and `simulation_by_LOCC_of_hSim`: Lemma `sm:lem:simulation` with `hLie` discharged, whose only hypothesis is `hSim`, copied verbatim from `simulation_by_LOCC` with its uniform constant `C₁ ≥ 1`; the exported constant is `3·C₁`. The protocol is supplied in `GateSimulationComplete`. |
| `SignCorrectionIdentity.lean` (issues #39–#41, `hSim` task T7) | the arc bound `gateProduct_re_ge_cos` (for a gate list with involution factors and total angle `T ≤ π`, `2·cos T · 𝕀 ≤ G + Gᴴ`), its integrated form `traceNorm_conj_sub_le_four_sin_half` (`‖τ − (𝕀 ⊗ G)τ(𝕀 ⊗ G)ᴴ‖₁ ≤ 4·sin(T/2)`), the corner inequality `identity_corner`, and the two small-angle cases of the literal `hSim` body, `exists_hSim_of_two_le` (`δ ≥ 2`) and `exists_hSim_of_small_M` (`0 < δ < 2`, `M < 1/32`), both witnessed by `Operational.identityProtocol` at budget `⌈2500·M⌉₊`, with local constant `C3 = 2500`. |
| `GateSimulationTree.lean` (issues #39–#41, `hSim` task T0) | `MultiRoundLOCC.seq'` (a verbatim public copy of the private sequential composition of the high-angle branch, with `seq'_realization_map` and `seq'_maxBellCost_le`), `MultiRoundLOCC.withIdle` (with `withIdle_realization_map` and `withIdle_maxBellCost`), `MultiRoundLOCC.reindex` (with `reindex_realization_map` and `reindex_maxBellCost`), `aliceBob_realization_map`, `realization_map_kronecker`, `traceNorm_channel_map_le'` (a channel between two systems is trace-norm contractive), `appendBellResource_map`, `inputEquiv`, `inOf`, `inOf_reindex_slots`, `inOf_reindex_slots_whole`, and the layout equivalence `idleEquiv`. The names `seq`, `seq_realization_map`, `seq_maxBellCost_le` and `traceNorm_channel_map_le` are taken by `Converse/ForcedInsertion` and `LOCC/ReliabilityConverse`, which is why four names here carry a prime |
| `SignCorrectionStage.lean` (issue #39, first component only) | zero-Bell LOCC preparation of `cos x |00⟩ + i sin x |11⟩` from a canonical Bell pair, a two-round four-outcome controlled-measurement instrument, exact signed-rotation branch action on every finite reference, branch probability `1/4` and fair parity law, exact identification of the actual adaptive-tree transcripts/realization with the instrument branches/total channel, and success/failure angle-doubling recursions. |
| `HighAngleBranch.lean` (issue #39, second component) | the exact high-angle route for `1/2 < |x|` as a finite adaptive `MultiRoundLOCC` tree `highAngleProtocol` (coherent eigenspace label of `B`, teleportation of the label to Alice, controlled local rotation, teleportation back, uncompute); `highAngleProtocol_effectiveChannel`: the physical two-Bell effective channel `effectiveChannel 2 P` equals the unitary channel `X ↦ rotationGate x A B * X * (rotationGate x A B)ᴴ` for every real `x`, with no nonzeroness assumption on either eigenspace of `B`; `highAngleProtocol_maxBellCost_le` (`≤ 2`). |
| `SignCorrectionSlot.lean` (issues #39–#41, `hSim` task T1) | normalized slot configurations `SlotCfg` with Bell, weak and dead amplitudes; `consume`, `withAngle` and `teleport` with exact local-amplitude, alive-count and split identities; `slotSplit`, `slotSplitTwo`, `shiftTwo`; the cross-laboratory `bellResource_two_eq`; `groupOf` with `groupOf_spec` for `0 < |θ| ≤ 1`, doubling and request-probability estimates; constants `C1'`, `C2`, `C3`, `m0`, `reserve`, `teleReserve`, `hmax`, `stockList` and their counting lemmas; `findGroup` with its specifications. `withAngle_alive_sub` is the general exact angle-update law; `withAngle_alive` additionally assumes old-angle nonmembership |
| `SignCorrectionNode.lean` (issues #39–#41, `hSim` task T2) | `weakPairConversion` (`weakPair_stockAngle_schmidtMajorizedBy`, `weakPairConversion_maxBellCost`, `weakPairConversion_map`), the corrected `resetXKraus`/`resetXInstrument` with `resetXKraus_krausAdjoint_one`, `resetReferenceKraus_weakPair`, `addressedResetXKraus`/`addressedResetXInstrument_branch`, `addressedStage_branch`, `conversionNode`/`conversionNode_maxBellCost`/`conversionNode_map`, `highAngleProtocol_maxBellCost`, and `highAngleNode`/`highAngleNode_maxBellCost`/`highAngleNode_map` |
| `SignCorrectionState.lean` (issues #39–#41, `hSim` task T3) | `LoopState` with `theta`, `advance`, `double`, `consume`, `teleport`, `idealUnitary`, `measure`; well-founded `om`, `mgf`, `mgfTel` with all branch equations (`om_nil`, `om_zero_angle`, `om_overflow_weak`, `om_stage`, `om_overflow_tele`, `om_highAngle`, and the `mgf`/`mgfTel` analogues), `one_le_mgf`, `one_le_mgfTel`; `rootSize`, `rootCfg`, `rootCfg_alive`, `rootCfg_tele`, `rootState`, `rootState_idealUnitary` |
| `SignCorrectionLoop.lean` (issues #39–#41, `hSim` task T4) | `overflowState`, the adaptive `MultiRoundLOCC` tree `loopTree`, `loopTree_maxBellCost`, `loopTree_closedForm` for arbitrary matrices `X`, and `loopTree_error_le` |
| `SignCorrectionOverflow.lean` (issues #39–#41, `hSim` task T5) | `om_le_potential`, `mgf_le_prod`, `mgf_root_le`, `mgfTel_root_le`, `overflow_root_le` (`om (rootState M gates) ≤ δ / 4`), and the real-analysis helpers `geom_sum_le_two_mul`, `one_add_le_two_rpow_div_log`, `two_rpow_one_sub_le_delta_quarter`. See the stock preparation results below for step 4 |
| `Reliability.lean` (issue #2) | `errTerm`, `errExponent`, `ReliabilityAdmissible`, `reliabilityRate`; `reliabilityRate_mono`; eventual-equality invariance; `protocolReliabilityRate_eq_reliabilityRate` |
| `ReliabilityConverse.lean` (issue #25, conditional) | full adaptive-LOCC assembly of `reliabilityConverse`, `reliabilityRate_ge_reliabilityCost`, and the strengthened `reliabilityConverse_oneBit`, using prescribed-component AEP, a one-bit flagged extension, Winter continuity and `E_C` accounting. Finite costs, identical-copy additivity, adaptive-channel monotonicity, Bell-resource subadditivity, Winter continuity, relative-entropy properties and mixture continuity remain explicit hypotheses. `reliabilityCost` uses a real-valued `sInf`; the literal-minimum forms additionally require an explicit feasible minimizer. This does not claim an unconditional proof of Theorem `sm:thm:converse` |
| `ReliabilityPositiveRate.lean` (issue #26, conditional) | Proposition `sm:prop:positive`: unconditional `binaryDivergence_le_sq` and the data-processing bound `relativeEntropy_convexMix_le_paper` (Eq. `sm:eq:small`); definitions `reverseRelativeEntropy` ($E_{\mathrm{rev}}(\rho) = \bigwedge_{\chi\ \mathrm{separable}} D(\chi\Vert\rho)$ using `QIT.IsSeparable` and `State.relativeEntropy`), `converseCost`/`converseCostMin` ($L_\rho(\gamma)$), with `converseCost_eq_reliabilityCost` identifying it with #25's `reliabilityCost`; named hypotheses `ConverseCostHypothesis`, `ECConvexityHypothesis`, `RelativeEntropyConvexityHypothesis`, `ECFaithfulness`, `ECFiniteHypothesis`, `ReverseEntropyAttainmentHypothesis`, `FeasibleCostAttainmentHypothesis`; conditional theorems `reliabilityRate_ge_converseCost`, `reliabilityRate_ge_root` (Eq. `sm:eq:root`), `reliabilityRate_ge_reverseEntropy` (Eq. `sm:eq:rev`), `converseCostMin_eq_zero_iff_reverseRelativeEntropy`, `converseCost_eq_entanglementCost_iff_reverseRelativeEntropy`, the bridge `converseCostHypothesis_of_reliabilityConverse` deriving `ConverseCostHypothesis` from `reliabilityRate_ge_reliabilityCost` of #25, and the direct corollaries `reliabilityRate_ge_root_of_reliabilityConverse` and `reliabilityRate_ge_reverseEntropy_of_reliabilityConverse` taking the explicit #25 hypotheses directly; helper lemmas `convexMix_zero`, `convexMix_one`, `relativeEntropy_convexMix_le_binary`, `relativeEntropy_convexMix_le`, `reverseRelativeEntropy_le_of_isSeparable`, `converseCost_eq_sub`, `converseCostMin_nonneg`, `converseCostMin_le_of_feasible` |
| `ReliabilityPositiveRateExamples.lean` (issue #26) | regression checks for every exported theorem/definition, concrete `binaryDivergence_le_sq` instances, and `#print axioms` lines |
| `FlaggedState.lean` | physical qutrit state `flaggedQutritState p`; entries; endpoints `flaggedQutritState_zero`, `flaggedQutritState_one` |
| `FlaggedMeasurement.lean`, `FlaggedMeasurementTensor.lean`, `FlaggedCount.lean` | local binary flag POVM, joint product law, complete IID string law, binomial count law (`flaggedCountPOVM_prob_some`, `flaggedCountPOVM_prob_none`) |
| `FlaggedPure.lean` | pure flagged strings `\|φ_x⟩` (`flaggedPureVector`), orthonormality, expansion `flaggedTensorPowerBipartite_eq_sum` |
| `BlockTrace.lean`, `FlaggedPurification.lean` | block-diagonal trace-norm calculus (`traceNorm_blockDiagonal`); flag-string purification; conditional-error lower bound and exact formula under vanishing off-diagonal blocks |
| `SchmidtRankOverlap.lean`, `SchmidtClass.lean`, `SchmidtRankDiagonal.lean` | amplitude matrix / overlap with maximally entangled vector; `schmidtClass_realization`; diagonal-indicator Schmidt rank |
| `SeparablePreservation.lean` (issue #21 component) | `MultiRoundLOCC.isSeparable_realization_applyState`: every adaptive multi-round LOCC tree sends natively separable input states to natively separable output states, by induction on the protocol tree in a private subnormalized separable cone; zero-probability outcomes contribute zero and no branch is normalized |
| `FlaggedInput.lean`, `RayAlgebra.lean`, `FlaggedRays.lean` | Schmidt-class bound for every flagged input with Bell resource; ray-reflection test; gain `min{1, 2^{j+b−k}}` |
| `SlotModel.lean`, `SectorStates.lean`, `SectorStates2.lean` | slot product operators; one- and two-register sector states and trace-norm estimates |
| `FlagRouting.lean`, `IndKraus.lean`, `AppendMatrix.lean`, `FlagBlocks.lean`, `FlagRoute.lean`, `FlagInstrument.lean`, `FlagLeaves.lean`, `FlagChoice.lean` | routing combinatorics, indicator Kraus maps, append formula, Alice's flag instrument, leaves, greedy choice law |
| `FlaggedConverse.lean` | `flaggedError_le_iidOperationalError`: the converse half of Theorem `sm:thm:flag` |
| `FlagAchievability.lean` | achievability protocol; `iidOperationalError_le_flaggedError`; exact equality `iidOperationalError_eq_flaggedError` |
| `FlaggedOperational.lean` | operational consequences: zero-error criterion `iidOperationalError_flagged_eq_zero_iff` (`b ≥ n`), Gaussian limits, tail bounds, `tendsto_iidOperationalError_flagged_zero_iff` |
| `FlaggedErrorExponent.lean` (deviation batch) | `independentTail_succ_le_iidOperationalError` (the `s = 1` lower sandwich has constant one) and `tendsto_iidOperationalError_flagged_neg_log_div_of_independentTail`, transferring any normalized log tail limit at threshold `b + 1` to the operational error |
| `FlaggedDeviationPrinciples.lean` | operational moderate and large deviations for the flagged state under the paper's original budget hypotheses: `tendsto_iidOperationalError_flagged_neg_log_div_rate` (`b_n/n → β < 1`), `..._md` (`b_n/n → 0`, `b_n²/n → ∞`), and the base-two forms `..._neg_logb_div_rate`, `..._neg_logb_div_md`, `..._neg_logb_div_quarter` |
| `FlaggedInverseBudget.lean` | Eq. `sm:eq:inverse-budget` for the flagged state: `reliabilityRate_flaggedQutritState_of_lt` (inverse rate below the maximal exponent), `..._of_ge` (value one at or above it, including `⊤`), `..._baseTwo` (the paper's base-two exponent `γ` enters as `γ · log 2`) |
| `FlaggedTwoRates.lean` | Both balanced curves, operational minimizer and reverse relative entropy at the balanced flagged state. |
| `FlaggedBalancedRates.lean` | first balanced rate curve of Eq. `sm:eq:two-rates`: `rateFunction2Inv_quarter` and `reliabilityRate_flaggedQutritState_half`, `β_{ω_{1/2}}(γ) = 1 − 2 h₂⁻¹(max{0, 1−γ/2})` for `0 ≤ γ`; for the second curve, `isLeast_balancedCostFeasible`, `sInf_balancedCostFeasible` and `balancedLowerCurve_eq` prove the exact minimizer `h₂⁻¹(max{0,1−γ})` and analytic curve `1/2 − h₂⁻¹(max{0,1−γ})`. The operational identification follows from `reliabilityCost_flaggedHalf` in `FlaggedTwoRates`. |
| `FlaggedRelativeEntropy.lean` | `relativeEntropy_flaggedQutritState_half` and its canonical-half corollary: QIT's support-aware base-two `EReal` relative entropy satisfies `D(ω_p ‖ ω_{1/2}) = 1 − h₂(p)` for every `p ∈ [0,1]`, including endpoints. The proof embeds the binary spectrum `p,1−p` through the Bell/`|22⟩` support isometry and uses DPI plus the isometry-compression inequality |

### Variational and probability modules (`Decoupling/Flagged/`, `Decoupling/Probability/`)

| Module | What it certifies |
|---|---|
| `Flagged/Basic.lean` | `binomialWeight`, `gain`, `ProbabilitySimplex`, `conditionalScore`, `conditionalOptimum`, `flaggedError`, `independentTailGE` |
| `Flagged/Attainment.lean` | `isCompact_probabilitySimplex`, `continuous_conditionalScore`, extreme value theorem: `exists_conditionalScore_eq_conditionalOptimum`, `isGreatest_conditionalOptimum` |
| `Flagged/Greedy.lean` | water-filling optimizer: `greedyMass_optimal`, `exists_greedy_optimum`, `conditionalOptimum_eq_greedyAllocation`, `flaggedError_eq_two_sum_one_sub_greedyAllocation` |
| `Flagged/Tails.lean` | `flaggedError_le_two_independentTail`, `two_mul_one_sub_zpow_mul_independentTail_le_flaggedError`, `flaggedError_eq_zero_iff` |
| `Probability/IndependentCounts.lean` | two independent binomial counts on an infinite product space; `independentTailGE_eq_measure_signedCountSum` |
| `Probability/SignedCLT.lean` | signed count `S_n = K − J`, mean `0`, variance `2p(1−p)`, one-dimensional CLT, moving-threshold Portmanteau (`tendsto_independentTailGE_of_tendsto_budget`) |
| `Probability/GaussianTail.lean` | `standardNormalCDF`, scaling and complement formulas, `gaussianReal_real_Ioi_pos` |
| `Flagged/Asymptotics.lean`, `Flagged/GaussianAsymptotics.lean` | `tendsto_flaggedError_clt`, `tendsto_flaggedError_clt_cdf`, `tendsto_flaggedError_clt_cdf_of_eq_half` |
| `Probability/Concentration.lean` | exact variance, Chebyshev `independentTailGE_le_variance_div_sq`, `tendsto_flaggedError_zero_iff` |
| `Probability/ShiftedBudgets.lean` (issue #1) | shifted-threshold asymptotics `(b_n + 1)` and `4 v n` denominators; `tendsto_succ_div_nat`, `tendsto_succ_sq_div_nat_of_sq_div_nat`, `tendsto_succ_sq_div_nat_atTop`, `tendsto_succ_sq_div_sq`, `tendsto_succ_sq_div_four_mul_n*` |
| `Probability/FiniteFlagModel.lean`, `ExponentialTilt.lean`, `CumulantGeneratingFunction.lean`, `RateFunction.lean`, `BinaryEntropy.lean` (deviation batch) | finite signed-increment product law (`flagProb_tail_eq_independentTailGE`); MGF, Markov bound, exponential tilting and tilted moments; CGF derivatives and large-tilt limits; natural-log Legendre rate `rateFunction` (continuity, strict increase, balanced closed form) and `binaryEntropy` |
| `Probability/FiniteFlagBounds.lean`, `ModerateExponentBounds.lean`, `TiltRateBridge.lean`, `DeviationHypotheses.lean`, `ExponentLimits.lean` (deviation batch) | event and all-`+1` atom bounds; explicit moderate-deviation bounds; tilt/rate bridge; concrete hypotheses for the deviation principles; normalized logarithmic limit helpers |
| `Probability/DeviationPrinciples.lean`, `ConcreteDeviationPrinciples.lean` (deviation batch) | generic Markov and tilt halves of the moderate/large-deviation principles; discharged hypotheses: `tendsto_flagProb_neg_log_div_rate`, `tendsto_flagProb_neg_log_div_md`, their base-two forms `tendsto_flagProb_neg_logb_div_rate` / `_md` / `_quarter`; the `independentTailGE` forms exist in natural log only (`tendsto_independentTail_neg_log_div_rate` / `_md`); balanced large-deviation closed form |
| `Probability/RateFunctionBaseTwo.lean`, `RateFunctionInverse.lean` (issue #5, on main) | `rateFunction2 v β = rateFunction v β / log 2` (base-two Legendre rate via tilt rescaling `t ↦ t * log 2`, monotonicity, continuity, balanced closed form `2 (1 - binaryEntropy ((1+β)/2) / log 2)` and maximizing tilt); `rateFunctionInv` / `rateFunction2Inv` (continuous strictly increasing rate on `[0,1]` onto `[0, -log v]`, unique preimage, piecewise conventions) |
| `Probability/BinaryEntropyInverse.lean` (issue #4) | total inverse `binaryEntropyInv` of the natural-log binary entropy on `[0,1/2]` (unique preimage on `[0, log 2]`, `0` below, `1/2` above) with both inverse identities, range, endpoints, strict increase and continuity; the base-two entropy `binaryEntropy2 q = binaryEntropy q / log 2` and its inverse `binaryEntropy2Inv h = binaryEntropyInv (h · log 2)` with the transferred identities |

### Entanglement cost modules (`Decoupling/LOCC/`)

| Module | What it certifies |
|---|---|
| `EntanglementCost.lean` (issue #3) | reference-free worst-case preparation error `preparationError` (sup over inputs of the trace-norm distance; no reference extension), protocol infimum `operationalPreparationError`, IID version `iidOperationalPreparationError`; `achievablePrepRate` and `entanglementCost` (infimum of rates, `⊤` for the empty set); `entanglementCost_le_of_protocols[_ofReal]`; `operationalPreparationError_product_zero` |
| `FlaggedPreparation.lean` (issue #3, helper) | the shared-random-flag preparation protocol as a genuine adaptive `MultiRoundLOCC` tree: Alice samples the flag string `y` with the binomial product law, broadcasts it, and each party either routes one physical Bell pair per `Φ` flag or prepares `\|22⟩`; branch output and error `preparationError_flaggedPreparationProtocol_le_two_tail`; exact zero error when `\|y\| ≤ n` budget (`..._eq_zero_of_budget_ge_n`) |
| `FlaggedEntanglementCost.lean` (issue #3) | mean/variance and Chebyshev bound for the tail weight `flaggedTailWeight_le_chebyshev`; budget `flaggedPreparationBudget p n = ⌈n p + √n·√(√n)⌉` with `tendsto_flaggedBudgetPad_div_nat`; `entanglementCost_flaggedQutritState_le : E_C(ω_p) ≤ p`, `..._zero : E_C(ω_0) = 0`, `..._one_le : E_C(ω_1) ≤ 1` |

### Information module (`Decoupling/Information/`)

| Module | What it certifies |
|---|---|
| `PrescribedComponent.lean` (issue #8) | the prescribed-component AEP lemma (Lemma `sm:lem:component`) in base-two units matching QIT: spectral threshold projectors in the eigenbases of `ξ` and `ρ` (`state_spectral_decomposition`), a finite-product Chebyshev bound for the log-likelihood score (`tendsto_seqWeight_dev_lower_zero`, `tendsto_seqWeight_dev_upper_zero`), Loewner domination (`prescribedComponent_le_scaled`), and the purification / partial-trace Schatten-1 estimate (`traceNorm_prescribedComponentFin_sub_le`, `tendsto_traceNorm_prescribedComponentFin_sub`); main theorem `exists_prescribedComponent_sequence`; also `relativeEntropy_self` and `relativeEntropyPSDReferenceTraceLogFinite_eq_spectral` |

### Pure-state majorization module (`Decoupling/LOCC/`)

| Module | What it certifies |
|---|---|
| `PureStateMajorization.lean` (issue #6) | sorted Schmidt probabilities and prefixes (`schmidtProb`, `schmidtPrefix`, `SchmidtMajorizedBy`) and their permutation/padding compatibility with `QIT.Majorizes` (`schmidtMajorizedBy_iff_majorizes_padded`); necessity for every finite adaptive multi-round LOCC tree (`MultiRoundLOCC.averagePrefix_ge`, `averagePrefix_eq_of_pure`, `schmidtMajorizedBy_of_realization_map`, `schmidtMajorizedBy_of_applyState`); the explicit canonical one-way protocol from permutation weights (`exists_perm_weights_of_majorizes`, `canonicalProtocol_realization_action`, `exists_canonicalProtocol_of_majorizes`) for canonical diagonal states, the inverse-channel helper `exists_coisometry_channel`, and the general-state sufficiency via local `ReferenceIsometry` diagonalization and Gram transport (`exists_diag_transport`, `transport_channels_forward`, `exists_multiRoundLOCC_of_schmidtMajorizedBy`); the full theorem is `nielsen_pureStateMajorization_iff : (∃ P : MultiRoundLOCC a b c d, P.maxBellCost = 0 ∧ P.realization.applyState ψ.state = φ.state) ↔ SchmidtMajorizedBy ψ φ` |

### Representation-theory modules (`Decoupling/Representation/`, issue #7)

| Module | What it certifies |
|---|---|
| `TensorPowerAction.lean` | the permutation action of `Equiv.Perm (Fin n)` on words `Fin n → α`, on functions and on matrices (`permRepresentation`, `permMatrix`); the collective unitary action `V ↦ V^{⊗n}` (`diagRepresentation`, `diagUnitaryMatrix`); functoriality and unitarity, compatibility with QIT's `TensorPower` matrices, and commutation of the two representations |
| `DoubleCentralizer.lean` | commutants and spans (`permutationCommutant`, `unitaryCommutant`, `collectiveUnitarySpan`, `collectiveUnitarySubalgebra`); inclusions `collectiveUnitarySpan ≤ permutationCommutant` and `permutationSpan ≤ unitaryCommutant`; exact one-copy equality via `CStarAlgebra.span_unitary`; exact two-copy unitary commutant equality `unitaryCommutant r 2 = permutationSubalgebra r 2` for `r ≥ 2` (the `r = 1` case is `unitaryCommutant_fin_one_eq_permutationSubalgebra` in `SmallCases.lean`); two-copy isotypic decomposition `H^{⊗2} = Sym² ⊕ ∧²` (`symProjector`, `altProjector`, idempotence, orthogonality, `IsCompl`, sector invariance, block-diagonal permutation commutant, traces `r(r±1)/2`) |
| `SymmetricSector.lean` | the permutation-averaging projector `wordSymmetricProjector`, the symmetric subspace `wordSymmetricSubspace` (permutation-invariant vectors), profile-count trace `choose(n+r−1, n)` and bound `(n+1)^r`, finite-dimensionality of the symmetric subspace (`finiteDimensional_wordSymmetricSubspace`), and Schur-lemma scalarization `wordSymmetricProjector_schur` for unitarily invariant operators on the symmetric sector |
| `SmallCases.lean` | exact degenerate double-centralizer equalities: `n = 0` (empty tensor power, all `r`) and `r = 1` (one-dimensional local space, all `n`), both `unitaryCommutant = permutationSubalgebra` and `collectiveUnitarySpan = permutationCommutant` |
| `GeneralStructure.lean` | conjugation form of `unitaryCommutant` (`unitaryCommutant_invariance`), profile-block structure (`unitaryCommutant_entry_eq_zero_of_wordProfile_ne`, `unitaryCommutant_preserves_wordProfileSupport`), preservation of and Schur scalar action on the symmetric subspace (`unitaryCommutant_mul_wordSymmetricProjector_eq_smul`), and stars-and-bars profile bound `#profiles ≤ (n+1)^(r−1)` (`tensorPowerProfile_card_le_pow_pred`, `wordSymmetricProjector_trace_re_le_pow_pred`) |
| `AlternatingSector.lean` | the sign isotypic sector for all `n`: sign-weighted permutation projector `wordAlternatingProjector`, idempotence, Hermiticity, permutation action by the sign character, invariance under collective unitaries, finite-dimensionality (`finiteDimensional_alternatingSector`), and orthogonality to the symmetric sector for `n ≥ 2` |
| `HighestWeight.lean` (issue #7, third milestone) | word weights (`wordProfile_sum`), `DominantWeight r n` with the diagram-count bound `#dominant weights ≤ (n+1)^(r−1)` for `r > 0` (`dominantWeight_card_le_pow`, `dominantWeightDrop_injective`); diagonal-torus profile characters (`wordProfileCharacter`, `diagUnitaryMatrix_diagonalPhase_apply`, `fin_prod_phase_eq_wordProfileCharacter`, `diagUnitaryMatrix_diagonalPhase_mulVec_wordBasisDelta`); finite-dimensional weight subspaces `wordProfileSubmodule p` (`mem_wordProfileSubmodule_iff`, `wordBasisDelta_mem_wordProfileSubmodule`, pairwise disjoint `wordProfileSubmodule_disjoint`, spanning `iSup_wordProfileSubmodule_eq_top`, scalar torus action `diagUnitaryMatrix_diagonalPhase_eq_scalar_on_wordProfileSubmodule`); the unitary commutant preserves every profile subspace (`unitaryCommutant_mulVec_mem_wordProfileSubmodule`); star-closure of all four subspaces/subalgebras in `GeneralStructure` (`collectiveUnitarySpan_star_mem`, `permutationSpan_star_mem`, `unitaryCommutant_star_mem`, `permutationCommutant_star_mem`) |
| `Examples.lean` | 97 regression checks for the public interface, including explicit `n = 0, 1, 2`, qubits (`Fin 2`), two-copy swap sector, permutation-invariance tests, and the three third-milestone checks (word weights, dominant-weight bound, profile subspaces, star-closure) |

The two general commutant equalities are in `CollectiveSpan` and
`PermutationSpan`. The joint isotypic decomposition in `Isotypic` is
unlabelled. For positive dimension, `IsotypicCount` bounds the number of
blocks by $(n+1)^{r-1}$. `YoungIsotypic` labels the blocks by
Young diagrams. `SpechtClassification`, `SchurWeyl` and `WeylDimension`
prove the classification, joint decomposition and polynomial dimension
bound. See [the detailed statements](REPRESENTATION.md). The negative-frequency proof uses polynomial
extension and the maximal decoder.

### Converse modules (`Decoupling/Converse/`, issues #20, #21, #22, #23 and #24)

| Module | What it certifies |
|---|---|
| `FixedTolerances.lean` (#20) | Compactness, optimizer attainment, finite-length estimates and the fixed-tolerance reduction. `Minimax` and `IIDBlurring` supply both inputs. |
| `BellDiagonal.lean` (issue #21, isolated component) | constructs `δ_D = D⁻¹∑ᵢ|ii⟩⟨ii|` as a genuine normalized state and proves native `QIT.IsSeparable`; `maximallyEntangled_le_card_smul_diagonalState` proves the exact matrix Loewner bound `Φ_D ≤ Dδ_D` by a PSD covariance decomposition. `bellResource_le_two_pow_smul_bellDiagonalState` specializes to the actual physical Bell resource for every budget, including `b = 0`. This does not prove the sequential test, Piani conditioning, LOCC-output separability or the full additional-copies lemma |
| `SequentialTest.lean` (issue #21, isolated component) | the analytic core of the sequential local test of Lemma `sm:lem:gain`: for a finite sequential instrument with nonnegative, not necessarily normalized leaf weights and `[0,1]`-valued scores, `weighted_hoeffding` (one-step weighted Hoeffding inequality with constant `1/8`), `expMoment_le` (exponential-moment bound, unconditional), `typeI_error` and `typeII_error` (both error bounds `≤ exp(−kΔ²/2)` under `μ = a` and `μ ≤ a − Δ` at every prefix of positive mass), and their base-two forms. The value of the conditional mean at zero-mass prefixes is an arbitrary parameter in every statement. No statement connects the model to concrete instruments, and the separating measurement, Piani conditioning, composite effect and final inequality are not proved |
| `InstrumentOps.lean` (issue #21, combinators) | `instrumentReindex` (input/output transport of a finite instrument, with branch and trace lemmas), `instrumentReindexOutcome`, `instrumentSeq` (total = `instrumentChannel`) and `povmReindexOutcome`; completeness is preserved by each. These are the combinators the concrete local test of `sm:lem:gain` is built from; the test itself is not proved here |
| `Heisenberg.lean` (issue #21, Heisenberg image) | `heisenberg hΦ E = MatrixMap.krausAdjoint hΦ.kraus E` for a trace-nonincreasing completely positive map, with `trace_mul_heisenberg`, `heisenberg_pos`, `heisenberg_le_one`, `heisenberg_mono`, `heisenberg_add`, `heisenberg_smul`, `heisenberg_one`, `heisenberg_eq_of_trace_dual` and `sum_heisenberg_branch_one`. These are the facts the composite effect of `sm:lem:gain` is built from; that effect is not proved here |
| `SubSeparable.lean` (issue #21, subnormalized separability) | `SubSeparable` with its closures (nonnegative scalars, finite sums, local Kraus sandwich, relabelling, tensor products, discarding one register from each side of the cut), the invariance of `IsSeparable` under relabelling, and counterexample theorems for the closure statements that are false as printed (plain partial trace over one whole side; sum and sandwich for empty registers). The cone-to-state normalization is proved from the public QIT API; the private cone of `LOCC/SeparablePreservation.lean` is not used |
| `LocalTest.lean` (issue #21, local-test interface) | `Pair`, `LocalScore`, `scoreRate`, `acceptIndicator`, the structure `LocalTest` (instrument plus the two error bounds, the product factorization and Piani's conditional separability as fields), `resourceEffect`, `compositeEffect`, `compositeEffect_mem_effectSet` (the composite effect `T'` is a genuine effect), and `payoff_compositeEffect_product` with `payoff_compositeEffect_product_gt_half` (the `α_n`-side estimate of lines 1029–1036: the payoff of `T'` on `α_{m+k}` is at least `(1 − 2^{−k u_ρ})` times the payoff of `T` on `α_{m+k}` penalized by half the trace-norm distance between `Λ(α_m)` and `α_{m+k}`, and it is strictly more than `1/2` when `T` is feasible at error `1/4`, `Λ` moves `α_m` by at most `1/4` in trace norm and `2^{−k u_ρ} ≤ 1/8`). `resource_payoff_le_of_subSeparable` and `separableMax_compositeEffect_le` (the separable-side estimate of lines 1038–1049: on every separable input the payoff of `T'` is at most `2^{−k u_ρ} · 2^budget · testingValue`, the Bell resource being bounded in the Loewner order by `2^budget` times the diagonal state). `gain_of_localTest` (Lemma `sm:lem:gain` conditional on the local test: for a fixed score `S` and `hL : ∀ k m, LocalTest a b ρ S k m`, the constants `u = scoreRate S` and `C₀ = max C_ρ 3` satisfy `budget ≥ k·u − C₀·√n` for every protocol that turns `m` pairs and `budget` Bell pairs into `n = m + k` pairs within trace-norm distance `1/4` of `ρ^{⊗n}`). The concrete test and the discharge of `hpiani` are not proved here |
| `LocalTestConstruction.lean` (issue #21, concrete local test and sequential bridge, tasks T10–T11) | the wire calculus in the function model `FunPair a b n` (`wireProd`, `embedFirst`, `testedWires`, `recordOp`, `prefixOp`, `wireKraus`, `wireInstrument`, `krausOfPOVM`, `recordEquiv`, `pairTestedFirstEquiv`, `pairFunEquiv`), the instrument `testFun`, the two-node tree `localTestProtocolFun` and its classical paths `localTestBranchFun`; `testFun_total_eq_localTestProtocolFun`, `localTestProtocolFun_maxBellCost` (no Bell pair), `testFun_branch_eq_localTestBranchFun`, `localTestProtocolFun_realization_eq_sum_branchFun`; and the T11 bridge: `testFun_branch_eq_ofKraus`, `sum_kronecker_wireKraus_conjTranspose_mul_self_of_prefix`, `sum_prefixKraus_conjTranspose_mul_self_of_prefix`, `mass_eq_trace_prefix`, `branch_subSeparable`, `pairWireOp`, `prefixKraus_snoc`, `condMean_eq_marginal_law`, `score_eq_sum`, `condMean_le_of_separable` (Piani), `branch_product`, `condMean_eq_of_product`, and `localTestOfScore : LocalTest a b ρ S.score k m` with `test := instrumentReindex (testFun S k m) (pairTestedFirstEquiv a b k m).symm (pairFunEquiv a b m)` and all four fields discharged |
| `AdditionalCopies.lean` (issue #21, task T12) | `additionalCopies`: Lemma `sm:lem:gain` (lines 989–997) in the paper's form — for every `ρ` with `¬ IsSeparable ρ`, `∃ u C₀ > 0`, for `1 ≤ k ≤ n` every adaptive multi-round LOCC protocol converting `α_{n−k}` to within `1/4` of `α_n` with `budget` physical Bell pairs satisfies `budget ≥ k u − C₀ √n`; hypotheses exactly `hent`, `hGL : GLSmoothingEstimate`, `hMM : MinimaxIdentification`; does not import `Threshold.lean` |
| `GainBridge.lean` (issue #21, task T13′) | `gainHypothesisCore_of_additionalCopies` and `gainHypothesis_of_additionalCopies : GainHypothesis ρ`, connecting `additionalCopies` to `Converse/Threshold.lean`'s `GainHypothesisCore` / `GainHypothesis` with no new definitions or weakening |
| `SeparatingScore.lean` (issue #21, informationally complete measurement) | the explicit POVM `icPOVM` on `a ⊕ (a × a × Fin 4)` with effects `(8|a|+1)⁻¹|e_i + ω e_j⟩⟨e_i + ω e_j|`, its completeness and separating property, `exists_infoCompletePOVM`, `pairOneEquiv`, `localLaw`, and `product_law_injective` (the product outcome law of two informationally complete local measurements separates states); and `SeparatingMeasurement` and `exists_separatingMeasurement` (for every state `ρ` that is not separable, two local measurements and a score in `[0,1]` whose mean on `ρ` exceeds its mean on every separable state of one pair by a positive gap, by Hahn–Banach on the compact convex set of separable outcome laws) |
| `ForcedInsertion.lean` (issue #23) | Eq. `sm:eq:forced`: `exists_state_decomposition_of_support` (`ρ = wχ + (1−w)ω` with `0 < w < 1` below the positive spectrum, for a product pure vector in the support); `bernoulliEnsemble_averageState_eq_tensorPower`; `subsetAverageState_eq_permutationAverageState` (uniform `k`-subset insertion average = uniform permutation average of `α_{n−k} ⊗ χ^{⊗k}`) and `subsetAverageState_eq_forcedMixtureState` (`β_k = E[Wρ_z]`, `W(z) = E_S w^{−k} 1_{z_i=1 ∀ i∈S}`); `forcedSecondMoment{eq_union, eq_inter, le_pow, le_exp}` (`V = E_{S,T} w^{−\|S∩T\|} ≤ (1+(w^{−1}−1)k/n)^k ≤ exp((w^{−1}−1)k²/n)`); the explicit adaptive zero-Bell-cost tree `insertionShuffleProtocol` (`insertionShuffleProtocol_maxBellCost`, `insertionShuffleProtocol_realization_map`, `insertionShuffleProtocol_realization_applyState_beta`); and sequential composition of adaptive trees `Decoupling.LOCC.MultiRoundLOCC.seq` (`seq_realization_map`, `seq_realization_applyState`, `seq_maxBellCost_le`, `seq_withinBellBudget`) |
| `Reweighting.lean` (issue #22) | Lemma `sm:lem:reweight` / Eq. `sm:eq:reweight`: for a finite ensemble `α = ∑ p_z ρ_z`, nonnegative weights `W` with `∑ p_z W_z = 1`, `β = ∑ p_z W_z ρ_z`, `V = ∑ p_z W_z²` and an arbitrary channel `R`, `‖R(β) − α‖₁² ≤ 2 V · sSup (extensionErrorSet R α)` (`reweighting_inequality`), plus the tensor-power and `protocolError` forms (`reweighting_inequality_tensorPower`, `reweighting_inequality_protocolError`); the classical-record step (`ensembleRecordState`, `extensionError_ensembleRecordState`); and the one-bit refinement: for every channel `R` there exists a block-diagonal classical one-bit extension `τ` on `Bool × X` with `τ.marginalB = α` and `‖R(β) − α‖₁² / (2V) ≤ extensionError R α τ` (`exists_oneBitExtension_error_ge`), hence `reweighting_inequality_oneBit` and `oneBitExtension_sSup_le` (no equality of suprema is claimed; the bit may depend on `R`) |
| `Threshold.lean` (#24) | Abstract assembly. `ThresholdConverse` proves the operational and one-bit converse under the manuscript state assumptions. `ThresholdGeneral` applies `eqFree_general` for the two-sided statements. |

### Achievability modules (`Decoupling/Achievability/`, issues #11 and #12)

| Module | What it certifies |
|---|---|
| `SphereMeasure.lean` | `Mat r := Matrix (Fin r) (Fin r) ℂ` with the Hilbert–Schmidt norm, `MatSphere r` its unit sphere, and `sphereMeasure r`, the uniform probability measure on the sphere (transport of `volume.toSphere` of `EuclideanSpace ℂ (Fin (r*r))` along an isometry); `MeasurePreserving` for `A ↦ UA`, `A ↦ AU`, `A ↦ UAU†`, `A ↦ Aᴴ` and for the action of every unitary of `ℂ^{r²}` on the entries; `integrable_of_continuous`; the entry equivalence `matWordEquiv` with continuity, isometry and `wordUnitary` compatibility |
| `SymmetricMoment.lean` | Eq. `sm:eq:sym`: `integral_tensorPowerProjector` (`∫ |A^{⊗j}⟩⟨A^{⊗j}| dγ = (symDim r j)⁻¹ • wordSymmetricProjector (r*r) j`) and its entrywise form `integral_tensorPowerProjector_apply`, proved from symmetric support, collective-unitary invariance, `wordSymmetricProjector_schur` and the trace |
| `TargetExpectations.lean` | Lemma `sm:lem:char`: `Register r = L²(MatSphere r, sphereMeasure r)`, `regVec r n D(A) = √(symDim r n) Tr(AᴴD)ⁿ`, and `regShift r V` by measure-preserving precomposition with `A ↦ VᴴA`; `regFun r n D(A) = √(symDim r n) Tr(AᴴD)ⁿ` with `memLp_regFun` and `coeFn_regShift_regVec`; `regShift_one`, `regShift_mul`, the exact collective expectation `inner_regVec_regShift = Tr(D²V)ⁿ` for Hermitian `D` and `0 < r`, and `regVec_norm` when `Tr(D²)=1` |
| `ConcentrationModuloPhase.lean` (issue #12) | Lemma `sm:lem:packet`: `phaseDistance` (operator-norm distance to the scalar unitaries, minimum attained), `opNorm_le_frobenius`, the measurable polar-maximizing control `sphereControl` (`measurable_sphereControl`, `sphereControl_maximizes`), the law `dπ = |f|²dγ` (`packetMeasure`, `isProbabilityMeasure_packetMeasure`) and its pushforward under `A ↦ (x, xᴴA)` (`packetPairMeasure`), `polar_phase_bound` (`p Δ(x)² ≤ 8(1−y)`), `pow_mul_exp_le_floor_pow`, `symDim_div_floor_two_le` (`D_n/D_⌊n/2⌋ ≤ 2^(r²−1)`), and `concentration_modulo_phase_sphereControl` / `concentration_modulo_phase_pair_sphereControl`: `E_π exp(n p Δ(x)²/16) ≤ 2^(r²−1)` for every `r ≥ 1`, `n ≥ 1`, `0 < p` and positive semidefinite `D` with `Tr(D²)=1` and `√p·𝕀 ≤ D`, with no hypothesis on the control |
| `ConcentrationPolarPair.lean` (issue #42) | follow-ups to `sm:lem:packet`: `polar_phase_intermediate` (`p Δ(x)² ≤ 4‖A − zD‖₂²`); `sphereControl_polarPair_posSemidef` / `_mul` / `_eq_psdSqrt` (the second coordinate `Q = xᴴA` of the canonical pair is positive semidefinite, `A = xQ`, `Q = (AᴴA)^{1/2}`); `isProbabilityMeasure_packetPairMeasure_sphereControl` (the pushforward law is a probability measure); the spectral admissibility `sqrt_smul_one_le_psdSqrt`, `smul_one_le_state_matrix`, `sqrt_smul_one_le_psdSqrt_state_matrix`, with the least eigenvalue characterized by the Rayleigh quotient; and `concentration_modulo_phase_leastEigenvalue`: the concentration bound with the exponent `p_*` for `D = √ρ` of a full-rank state |
| `HaarCap.lean` (issues #13–#16, step A5) | `UnitVec`, `unitVecMul`, `norm_toLp_mulVec_unitary'`, `haarVec` (normalized Haar probability measure on the unit sphere of `ℂ^r`), `isProbabilityMeasure_haarVec`, `measurePreserving_haarVec_unitary`, and `haarVec_cap`: the cap `1 − |v_r|² ≤ b` has measure `b^{r−1}` for `r ≥ 2`, `0 ≤ b ≤ 1`. Mathlib-only imports |
| `PolarControl.lean` (issues #13–#16, step A3) | the structure `PolarControl r` (a Borel measurable control, maximization of `polarObjective` at every point, almost-everywhere equivariance under left multiplication), its inhabitant `sphereControl_polarControl` for the canonical control of #12, `sphereMeasure_det_eq_zero` (the singular locus is null), `ae_isUnit_sphereMeasure`, `sphereControl_equiv_of_isUnit` and `sphereControl_equiv` (`sphereControl (V⁻¹A) = V⁻¹ * sphereControl A` for almost every `A` and every unitary `V`) |
| `PolynomialModel.lean` (issues #13–#16, step A3, task T2) | `Word`, `PolyWord`, `rowOf`, `colOf`, `polyFun`, `polyToLp`, `polySym`, `inner_polyToLp` (the Gram form with no integral in its statement), `fPoly`, `polyToLp_fPoly` (`polyToLp (fPoly D) = regVec D`), `shiftMat` with `polyToLp_shiftMat` (the intertwining with `regShift`) and its algebraic laws, `inner_fPoly_shiftMat`, `cyclicPoly` and its lemmas, `finrank_polySym`, `diagUnitaryGroup`, and the count calculus `letterOp` (with the column constraint), `wordProj`, `bidegProj`, `countMat` with their identities |
| `OccupiedRegister.lean` (issues #13–#16, step A3, task T3) | `regMul` (bounded measurable multipliers on the register, with `coeFn_regMul`, `norm_regMul_le`, `mulReg_add`, `mulReg_smul`, `mulReg_star`), `mulEntry` with `measurable_mulEntry` and `norm_mulEntry_le`, the occupied subspace `regF` with `regVec_mem_regF`, `regF_le_polySym`, `polyToLp_symm` (a surjection of `cyclicPoly r n D` onto `regF r n D`; no injectivity is claimed), `range_polyToLp_symm`, `finiteDimensional_regF`, `finrank_regF_le`, `regShift_mem_regF`, the occupied subspace `regE` with `FIndex`, `EIndex`, `finiteDimensional_regE`, `regShift_mem_regE`, and `p_le_one_div_r` (`p ≤ 1/r` for positive semidefinite `D` with `Tr(D²) = 1` and `√p·𝕀 ≤ D`); the orthonormal bases `bF` and `bE` and the coordinates `fCoeff`; `shiftMatF` and `shiftMatE` with `shiftMatF/E_mem_unitaryGroup` and `shiftMatF/E_mul`; `Wmat` with `Wmat_conjTranspose_mul_self` (`Wmatᴴ Wmat = 1`), `finrank_regF_le_finrank_regE`, `finrank_regE_le`, `finrank_regE` (`dim F ≤ dim E ≤ r^{2s} · dim F`), `Wmat_mul_conjTranspose` (`Wmat Wmatᴴ` is an orthogonal projection), `Wmat_mul_conjTranspose_iff_finrank_regE` (`Wmat Wmatᴴ = 1` iff `dim E = dim F`), `Wmat_mul_conjTranspose_of_finrank_regE` and `Wmat_conjTranspose_compression`; `PiE_mul_Wmat`; and `omegaMat`, `omegaMat'`. The generator, the cancellation lemma and the decoding side are not proved here |
| `Cancellation.lean` (issues #13–#16, step A3, task T7) | Lemma `sm:lem:cancel`: `cancellation` and `cancellation_test` for every unitary, `1 ≤ h`, `1 ≤ s`, and every input with the stated tensor-power marginal; `traceEXs_eq_omegaR`; `traceB_eq_partialTraceA` (the entrywise scalar Bochner-integral bridge); `omegaMat_marginal_sites` (the packet-measure average of `(U D² Uᴴ)^{⊗s}`); `rotVec_mem_regE`; the phase actions `shiftMatF_phaseUnitary` and `shiftMatE_phaseUnitary`; the partial-trace/unitary and rotated-entry helpers; and `cancellation_sphereControl`. Only the rectangular-isometry law `Wmatᴴ Wmat = 1` is used; no surjectivity or dimension equality is assumed |
| `OccupiedRegisterCounterexample.lean` (issues #13–#16, task T4b) | `unitaryPositiveCompacts`, `unitaryHaar`, `isProbabilityMeasure_unitaryHaar`; `finrank_regF_two_zero`, `sphereControl_diagonal_independent`, `two_le_finrank_regE_two_zero_one`, `finrank_regF_lt_finrank_regE`, `Wmat_mul_conjTranspose_ne_one_two_zero_one`; constructs the concrete counterexample to `dim E = dim F` |
| `Generator.lean` (issue #15 precursor, task T5) | `projMat`, `expUnitary` (`expUnitary_add`, `expUnitary_two_pi`, `expUnitary_conj`), `pv`, `pvX`; `shiftMat_expUnitary`, `countMat_maps_cyclicPoly`, `bidegProj_maps_cyclicPoly`, `bidegProj_comm_wordSymmetricProjector_any`, `polyToLp_symm_bidegProj_eq_zero`, `fBideg`/`fBideg_polyToLp_symm`; `bidegMatF`, `JvMatF`, `shiftMatF_expUnitary`, `bidegMatF_isHermitian`/`_mul`/`sum_bidegMatF`, `JvMatF_isHermitian`; `siteProjHS`, `wordProjHS`, `bidegMatHS`, `Kv`, `diagUnitaryMatrix_expUnitary`, `bidegMatHS_isHermitian`/`_mul`/`sum_bidegMatHS`, `Kv_eq_sum_bidegMatHS`, `Kv_isHermitian`; `genProjF`, `genProjF_isHermitian`, `sum_genProjF`; `transportHS` (`Wmat_conjTranspose_transportHS`, `transportHS_mul`, `transportHS_isHermitian`), `KvE`, `genProjE`, `genProjE_le`, `JvMat`, and the corrected bare-output `NvMat`. The false per-projection transport identities of v5 §2.2 are not asserted; the generator follows the corrected brief |
| `PairCoordinates.lean` (issue #18 precursor, task T19) | `PairCompact`, `isCompact_pairCompact`, `polarPair_mem_pairCompact`, `pairMeasure`, `isProbabilityMeasure_pairMeasure`, `integral_pairMeasure`, and `exists_continuous_pair_representative` (a continuous representative on `PairCompact r` matching `u ∈ regE` almost everywhere, with a uniform bound). The interface to `sm:lem:finite` is unchanged; the basis/decoder/continuity construction remains in #18 |
### Distillation modules (`Decoupling/LOCC/`, issue #27)

| Module | What it certifies |
|---|---|
| `DistillableEntanglement.lean` (issue #27) | the operational distillation error `distillError`, the achievable rate `achievableDistillRate` and `distillableEntanglement` (`E_D`) as the supremum over adaptive multi-round LOCC protocols with a deterministic physical Bell cap `0`, no postselection and no catalyst — a modelling choice matching line 1699, documented as such. Isolates the manuscript's unproved inequality `E_D ≤ E_C` as the explicit named hypothesis `DistillableLeEntanglementCost` (`DistillableLeEntanglementCostAt` pointwise; `distillableEntanglement_le_entanglementCost_of`) |
| `FlaggedDistillation.lean` (issue #27) | the genuine adaptive `MultiRoundLOCC` distillation tree `flaggedDistillProtocol` for `ω_p`: both parties measure all local flags, exchange the outcomes classically, and keep the first `q` Bell-support positions on the event `J ≥ q` (discarding the rest). On a successful string the output is exactly `Φ₂^⊗q` (`distillLeaf_kron_flagged_eq_bellResource`); on failure the fallback error is at most 2; `distillError_flaggedDistillProtocol_le` gives error `≤ 2 Pr(\|Z\| < q)` for `q ≤ n`, Chebyshev gives `achievableDistillRate_ofReal_flagged` for every `0 ≤ a < p`, hence `distillableEntanglement_flaggedQutritState_ge : ENNReal.ofReal p ≤ E_D(ω_p)` (unconditional). `distillation_flaggedQutritState_eq_of_le_cost` takes the pointwise `E_D(ω_p) ≤ E_C(ω_p)`; under the named hypothesis `DistillableLeEntanglementCost` its corollaries give `distillableEntanglement_flaggedQutritState_eq`, `entanglementCost_flaggedQutritState_eq : E_C(ω_p) = p`, and `entanglementCost_flaggedQutritState_one_eq` |
| `FlaggedDistillationExamples.lean` (issue #27) | regression checks for the flag-measurement, exact selection and target-output interfaces |

### Conversion modules (`Decoupling/LOCC/`, issue #30)

| Module | What it certifies |
|---|---|
| `ConversionRates.lean` (issue #30, operational interfaces) | the operational conversion rates `conversionRate` ($R$), `conversionRateMarginal` ($R_m$), `conversionRateCatalytic` ($R_c$), `conversionRateCatalyticMarginal` ($R_{mc}$) as suprema of achievable `liminf q/m` over adaptive multi-round LOCC protocol sequences with exact-marginal-return catalysts (Eq. `sm:eq:return`), and the marginal preparation cost `marginalPreparationCost` ($C_m$); `jointError`, `marginalError`, `marginalError_le_jointError` ($R\le R_m$), `conversionRate_le_conversionRateMarginal`, `conversionRateCatalytic_le_conversionRateCatalyticMarginal` ($R_c\le R_{mc}$), `marginalPreparationCost_le_entanglementCost` ($C_m\le E_{\mathrm C}$); and the conditional reductions `ConversionTheoremConclusion`, `marginalPreparationCost_eq_entanglementCost_of_reciprocal` (the reduction `conversionRates_eq_of_main_inequalities` lives in `ConversionColumns.lean`); additionally `phi2State`, `distillableEntanglement_phi2_ge_one`, `distillableEntanglement_phi2_pos` ($E_D(\Phi_2)\ge 1$), the named hypotheses `MarginalConversionHypothesis`, `GKSAmortizationHypothesis`, `ReciprocalRateIdentifications`, and `marginalPreparationCost_eq_entanglementCost_of_reciprocal_identifications` |
| `ConversionColumns.lean` (issue #30, operational interfaces) | `MultiRoundLOCC.liftSpectator`, the adaptive-LOCC spectator lift running a tree on a column with two spectators untouched, with `liftSpectator_realization_map`; gives the trivial-catalyst embedding `conversionRate_le_conversionRateCatalytic` ($R\le R_c$) and `conversionRates_eq_of_main_inequalities` (conditional on $R_m\le R$ and $R_{mc}\le R_m$); `extensionError_protocolEffectiveChannel_le`; `eqFree_extensionError_le` (`ProductOptimality.eqFree` applied to arbitrary reference extensions); the channel telescope `conversionTelescope_error`; the column/rest decomposition (`rowColumnBipartiteEquiv`, `columnState`, `columnRestState`, `replaceColumnState`, `columnState_replaceColumnState`); and `conversionTheoremConclusion_of_hypotheses`, `marginalPreparationCost_eq_entanglementCost_of_hypotheses` |
| `ConversionRepair.lean` (issue #30, operational interfaces) | Schmitt–Sutter Lemma 2.1 recorded as the explicit named hypothesis `SchmittSutterLemma21`; `repairBlockSize` ($a_M=\lceil M^{2/3}\rceil$) with `repairBlockSize_ratio_tendsto_zero`; the $o(M)$ cost arithmetic `repair_cost_remainder`, `repair_cost_rem_ceiling`; and the channel-level error propagation `repair_error_bound_of_channels`, `repair_error_eventually_le`; `SmLemRepairStatement` is an explicit channel-level interface predicate (a weakening: it does not impose LOCC or a coupling between the channels `A_M` and the scalars `k_M`, so it is trivially satisfiable and is not Lemma `sm:lem:repair` itself), and `smLemRepairStatement_of_schmittSutter` derives it from `SchmittSutterLemma21` at channel level (append `a_M+1` fresh copies of `μ` via `appendPairStateChannel`, apply the Schmitt–Sutter channel, append `a_M` copies of `σ`; cost `repairTeleportationCost`, `repairBlockSize_le_self`, `tensorPowerBipartite_prod_reindex_pairAppend`) |
| `RepairReadoutGeneral.lean` and `RepairOracleGeneral.lean` (issue #30) | Collective IID readout and two proofs of four-way rate equality for every distillable source and every target. |
| `ConversionRatesExamples.lean` (issue #30, operational interfaces) | `convertRateArithmetic` (the scalar rate arithmetic of Eq. `sm:eq:convert-rate`) and 14 regression examples (including small-`q` concrete instances) |

The physical column telescope, append operations and catalytic reuse are
proved in `ConversionColumnProtocol`, `MixedRepair` and
`ConversionCatalystReuse`. `MixedConversion` still assumes universal
decoupling on the target systems and the small-distance Schmitt–Sutter
estimate. `conversionRateMarginal_phi2_eq_inv` holds unconditionally.

### Product optimality module (`Decoupling/LOCC/`, issue #29)

| Module | What it certifies |
|---|---|
| `ProductOptimality`, `ProductGeneral` (#29) | `entanglementCost_productOptimality_general` proves the product lower bound. `entanglementCost_product_isLeast` identifies a minimizer at fixed marginals. |
| `ProductOptimalityExamples.lean` (issue #29) | concrete instances of the cut rearrangement equivalences and of the conditional corollary |

### Entanglement modules (`Decoupling/Entanglement/`, issue #31)

| Module | What it certifies |
|---|---|
| `Icosahedral.lean` (issue #31) | Proposition `sm:prop:ico`: six axes `a_i` and Galois conjugates `b_i` over `ℚ(√5)` with `⟨a_i\|a_j⟩⟨b_i\|b_j⟩ = −1/5`, `\|⟨a_i\|a_j⟩\|² = \|⟨b_i\|b_j⟩\|² = 1/5`, product Gram matrix `(6I−J)/5` (`prodGram_eq_formula`, `prodGram_rank`); `icoQ = (5/6) Σ A_i ⊗ B_i`, `icoP = I − icoQ` are orthogonal projections of ranks 5 and 4 (`icoQ_isProj`, `icoP_isProj`, `rank_icoQ`, `rank_icoP`), fixed by partial transposition (`partialTransposeB_icoQ`, `partialTransposeB_icoP`), and `ico_isPPT_sigma` (PPT for every `σ_p`, `p ∈ [0,1]`); explicit 60-element icosahedral rotation data over `ℤ[φ]` (the matrices `2 U_g`; the rotations `U_g` have entries in `½ℤ[φ] ⊂ ℚ(√5)`; closed under multiplication and inverse, `icoRotations_mul_closed`, `icoRotations_inv_closed`; action on the six axes up to signs `icoAxis_action_summary`; order counts 1,15,20,24 `icoOrder_counts`; traces 9,1,0,−1 `trace_icoW_eq_int`, `icoTraceW_counts`; Galois automorphism `icoVc_eq_automorphism`); the group average equals the twirl (`icoTwirlLin_eq_twirl`, rank 2 via `trace_icoTwirlLin`, `icoTwirlLin_range_eq_span`) and is realized by an adaptive multi-round LOCC tree with Bell cap 0 (`icoTwirlProtocol_realization_apply`, `icoTwirlProtocol_maxBellCost`, `icoTwirl_implemented_by_LOCC`); separability threshold: `separable_P_weight_le`, `sigmaZero_separable`, `sigma89_separable` (overlap `1/45` in `squared_overlap_1_45`), and `isSeparable_sigma_iff : QIT.IsSeparable (σ_p) ↔ p ≤ 8/9` for all `p ∈ [0,1]` |
| `IcosahedralExamples.lean` (issue #31) | 37 regression checks for the public interface |

### Exact replacement modules (`Decoupling/LOCC/`, issue #28)

| Module | What it certifies |
|---|---|
| `SchmidtNumber.lean` (issue #28) | `schmidtNumber σ`: least `D` with `σ.matrix ∈ SchmidtClass D` (`schmidtNumber_spec`, `schmidtNumber_le_iff`, positive for states, `one_le_schmidtNumber`), identified with the paper's pure-state decomposition definition (`schmidtClass_iff_pureDecomposition`), `SchmidtClass.{eq_zero_of_zero, mono, of_smul_pos}`, rank bounds (`schmidtRank_le_card_left/right`, `schmidtRank_eq_rank`, `schmidtRank_tensorAmplitude_le`), existence of a Schmidt factorization (`exists_schmidt_factorization`), tensor-product submultiplicativity (`schmidtNumber_bipartiteProd_le`), LOCC monotonicity `schmidtNumber_realization_applyState_le`, and the Bell-pair bound `schmidtNumber_bipartiteProd_bellResource_le` (`SN(σ ⊗ Φ_2^⊗b) ≤ 2^b · SN(σ)`, via `bellResource_schmidtClass` and `appendBellResource_applyState_eq_bipartiteProd`); `schmidtNumber_effectiveChannel_applyState_le` |
| `ExactReplacement.lean` (issue #28) | `supportedOn ρ L` (`∃ X, L = √ρ X √ρ`); `traceNorm_eq_zero_iff`; **replacement**: `effectiveChannel_map_eq_trace_smul_of_protocolError_eq_zero` (if `protocolError b P ρ = 0` then `(effectiveChannel b P).map L = L.trace • ρ.matrix` for `L` supported on `supp ρ`) and its `ρ^⊗n` form; **lower bound** `schmidtNumber_tensorPowerBipartite_le_two_pow_of_protocolError_eq_zero` (`SN(ρ^⊗n) ≤ 2^b` for a zero-error budget-`b` protocol when `HasProductVectorInSupport ρ`); **achievability** `exists_compressedTeleportationProtocol` (an exact zero-error adaptive LOCC protocol with budget `b` for every `σ` with `SN σ ≤ 2^b`, built from a pure-state decomposition, orthonormal Schmidt decompositions, an explicit Kraus decoding channel and the existing teleportation preparation tree), `exists_protocolError_eq_zero_of_schmidtNumber_le_two_pow`, `operationalError_eq_zero_of_schmidtNumber_le_two_pow`; `ceilLog2` and the exact budget `exactBellBudget` with `exactBellBudget_eq_ceilLog2_schmidtNumber` (when a product vector is in `supp ρ`), `exists_protocolError_eq_zero_ceilLog2`, `iidOperationalError_eq_zero_of_ceilLog2`; `ZeroErrorBudget`, `exists_zeroErrorBudget` |
| `ExactReplacementExamples.lean` (issue #28) | `SN = 1` for pure product states and `SN = 2` for the two-qubit maximally entangled state; `#print axioms` checks |
| `ExactReplacementBlock.lean` (issue #28, block-repetition bound) | `reindex_prod_eq_prodCongr`, `schmidtNumber_reindex_prodCongr_le`, `tensorPowerBipartite_add_reindex`, `schmidtNumber_tensorPowerBipartite_add_le`, `schmidtNumber_tensorPowerBipartite_zero`, `schmidtNumber_tensorPowerBipartite_mul_le`, `schmidtNumber_tensorPowerBipartite_le_two_pow_div_mul`; `entanglementCost_le_ceilLog2_schmidtNumber_div`, `n_mul_entanglementCost_le_ceilLog2_schmidtNumber` (unconditional); under `HasProductVectorInSupport ρ`: `entanglementCost_le_exactBellBudget_div`, `n_mul_entanglementCost_le_exactBellBudget` (`n E_C(ρ) ≤ b_n^exact`), `exists_effectiveChannel_replacer_exactBellBudget` |
| `ExactReplacementBlockExamples.lean` (issue #28) | regression checks and `#print axioms` for the block-repetition bound |

The fixed-$n$ infimum bound is proved in `ExactInfimum`, assuming a product vector in the support.

### Additional proof modules

| Module | Result and scope |
|---|---|
| `Converse/Minimax` | Sion’s theorem gives a saddle point and a least favorable separable state. The testing values agree for every nonnegative tolerance, including zero copies. |
| `Converse/BudgetUpper` | `budgetUpper_of_eqFree` derives the all-budget estimate at every positive copy number. |
| `Converse/ThresholdSmoothing` | The two formulations of the testing exponent agree for $0 \leq \epsilon < 1$. The lower bounds and the necessary budget scaling follow from smoothing. The upper estimate is also required for the equivalence, the matching range and the minimum budget. A one-copy Schmidt-number estimate supplies the linear zero-error budget for every state. |
| `LOCC/SignCorrectionTruncation` | Power-sum bound for every group cutoff and truncation at $2^{-10000M}$. The kept distribution has support at most $2^{\lceil10000M\rceil}$ and the discarded mass is at most $2^{-800M}$ for $M\ge 1/32$. |
| `LOCC/SignCorrectionStock` | The stock is a pure state on the actual weak slots. Truncation preserves the phases and gives a matrix rank bound and a full trace-norm error at most $\delta/2$ for $\delta>0$ and $\log_2(1/\delta)\le M$. |
| `LOCC/SignCorrectionPreparation` | Compressed teleportation prepares the truncated weak stock. Counting the separate teleportation reserve gives at most $\lceil11000M\rceil$ Bell pairs. The error estimate is stable under any subsequent channel. |
| `Achievability/Decoding` | From the commutant expansion, intertwining contraction and moment identities, the shuffled success branch is dominated by the target and total trace-norm error is at most $2q$. The expansion lifts to any finite reference. |
| `LOCC/ConversionSchedule`, `ConversionDistillation`, `ConversionSurplus` | At every positive rate below the fixed-block bound, distillation produces exactly the requested output registers. The rate and input constraints are eventual, with vanishing joint error. No external Bell pairs are supplied. |
| `Converse/ProjectedState`, `FilteredState`, `SpectralCut`, `SmoothingSaddle`, `SmoothingTesting` | Exact fidelity of the normalized positive filter, spectral test, and a single smoothing witness for all effects. The comparison needed from (S33) holds with zero additive loss. |
| `Converse/PositiveFilter`, `AdditiveDefect`, `Blurring` | Positive-part defect implies normalized smoothing even for singular matrices. The scale changes by at most the base-two logarithm of the reciprocal surviving mass. |
| `Converse/ProjectionGap`, `LocalizationPolynomial`, `LocalizationOperator`, `LocalizationIteration` | Commuting projections, spectral separation, degree bound and Loewner domination through the Chebyshev recurrence. |
| `Converse/LocalizationProduct`, `LocalizationSite`, `LocalizationTransport`, `LocalizationComparison`, `LocalizationAverage` | The tensor-power purification is the intersection of commuting one-site tests. Locally replacing the selected pair with the maximally mixed state dominates that test after the reference is traced out. The average channel preserves separability. |
| `Converse/LocalizationDefect`, `LocalizationCost`, `LocalizationBridge`, `LocalizationChannel`, `IIDBlurring` | One channel works for all nearby states, including nonsymmetric inputs. `iidSmoothingEstimate` supplies both fields at the fixed tolerance of the paper. |
| `Converse/ThresholdConverse` | Fixed tolerances, additional copies, the operational and one-bit lower bounds, and necessary budget growth. The converse is independent of achievability. |
| `LOCC/ResourceComposition`, `SignCorrectionLayout`, `SignCorrectionProtocol` | The reserve is untouched during weak-stock preparation. Local padding and reindexing recover the root. The input and reference remain idle until the loop. |
| `LOCC/GateSimulationComplete`, `GateSimulationComplex` | The real-coefficient simulation uses the explicit rotation bound. Absorbing phases gives complex coefficients and a real budget bound with no ceiling. |
| `Representation/CollectiveSpan`, `PermutationSpan`, `DecoderExpansion` | Both commutant equalities for all dimensions and lengths, the shuffled test expansion and a decoder bound conditional on the intertwiner and moments. |

## Physical achievability and applications

[The proof guide](DEVELOPMENT.md) describes the full upper bound,
[the representation and threshold notes](REPRESENTATION.md) give the new interfaces,
and [the integration notes](INTEGRATION.md) detail the applications.

| Modules | Verified result |
|---|---|
| `SupportReduction`, `ExactCases`, `Separable` | Positive spectral support and zero-resource protocols for pure and separable inputs. |
| `MaximalDecoder`, `DecoderLift`, `DecoderChannel`, `OccupiedDecoder`, `OccupiedChannel`, `FiniteDecoder` | A reference-independent, trace-preserving decoder and its full trace error, including cutoff. |
| `DirectionCounts`, `Direction`, `DirectionMarginals`, `DirectionFourier`, `DirectionJoint`, `DirectionControlled` | The actual joint count law, its two marginals and the directional estimate. |
| `Tail`, `TailControlled`, `TailSymmetry`, `TailSchur`, `TailDecomposition`, `TailWeights` | Haar detection, equivariant test, irreducible decomposition and reduction to a weight witness. |
| `FiniteQuadrature`, `FiniteSampling`, `FiniteControl`, `FiniteCut`, `FiniteCutError` | Exact coherent finite sampling and the reference trace error of removing large rotations. |
| `ControlLog`, `ControlSites`, `ControlExpansion`, `FiniteExponential`, `FiniteEmbedding`, `CutGenerator`, `ControlAction` | The physical controlled exponential with a label-independent linear coefficient bound. |
| `RegisterLayout`, `FiniteInputChannels`, `FiniteInputSupport`, `FiniteInput` | Local input channel and compression of arbitrary extensions to the support. |
| `BellComposition`, `BellTransfer`, `ShuffleLOCC`, `ShuffleSupport`, `ShuffleMessage`, `ShuffleTransfer`, `ShufflePacking`, `ShuffleWiring`, `ShuffleDecoder` | Resource splitting, exact message transfer, failure handling and synchronized local permutations. |
| `RegularInterpolation`, `RegularPerturbation`, `RegularDensity`, `RegularQuotient` | Polynomial extension and determinant divisibility from coordinate restrictions. |
| `CoefficientDecoder`, `CoefficientDecoderBridge`, `CoefficientHomogeneous`, `CoefficientDecoderPolynomial` | Characterization of the maximal decoder through the coefficient space of the tensor power. |
| `MomentSpan`, `MomentFourier`, `MomentLinear`, `MomentPolynomial` | Reconstruction from intertwiner slices, exact Fourier expansion, linear first moment and determinant-cleared polynomial entries. |
| `NegativeProjection`, `NegativeState`, `NegativeJoint`, `CoordinateReflection`, `AxisPolynomial`, `AxisMoment` | Covariance, joint projections, polynomial restriction and the directional mean of the weight state. |
| `Universal`, `DetectionByAveraging` | Every nonzero invariant failure block has a negative frequency. The exact operator inequality, failure exponent and universal finite-length upper bound follow. |
| `Assembly`, `FiniteRate`, `SupportedProtocol`, `PhysicalCriterion`, `UniversalReduction`, `WeightCriterion` | Protocol construction and budget choice with state-dependent constants fixed before the lengths. |
| `ThresholdExtension`, `ThresholdGeneral`, `ProductGeneral` | Two-sided threshold, moderate deviations, uniform budget inversion and product optimality. |
| `ReliabilityWinterFree`, `ReliabilityConvexBounds`, `ReliabilityFaithfulnessSaturation` | Operational reliability lower bound, positive rates and the saturation equivalence. |
| `MixedSmallNear`, `MixedSmallRates`, `MixedUniversal` | Conversion and marginal cost for full-rank and separable targets, extended to arbitrary targets in `RepairOracleGeneral`. |
| `JointCommutant`, `Decode`, `OneDirection`, `OneDirectionSpectral` | Joint commutant, trace accounting for both decoder outcomes, spectral projections and a uniform directional estimate. |
| `SignCorrectionExact`, `SignCorrectionDepth`, `SignCorrectionTranscript`, `SignCorrectionRank`, `SignCorrectionNielsen`, `SignCorrectionErrors` | Exact single rotation, branch probabilities, real rank bound, Nielsen preparation and error allowances. |
| `UniversalPower`, `UniversalBudget`, `ConversionUniform`, `ConversionLiminf` | Three-term finite error estimate, uniform Bell cap, uniform repair modulus and the four operational suprema of liminf rates. |

### Physical decoder and joint Haar law

`ShuffleTransfer` implements a finite instrument followed by classical
communication. [ShuffleDecoder](../Decoupling/Representation/ShuffleDecoder.lean)
realizes the finite decoder at $h\lceil\log_2 |B|\rceil$ Bell pairs, including
the case of a one-dimensional second laboratory.
[DetectionByAveraging](../Decoupling/Achievability/DetectionByAveraging.lean)
proves both the exact operator lower bound and the full joint distribution
of squared coordinates. See the [representation review](ACCEPTANCE-REPRESENTATION.md).

## Verification

From the repository root, use the pinned toolchain and manifest. Python 3
uses only the standard library for this check.

```bash
lake exe cache get    # optional Mathlib cache
python3 scripts/verify.py
```

The script discovers every file ending in `Examples.lean`, including files
named exactly `Examples.lean`. It builds all suites, the library and the audit
together, then runs the audit directly and checks each reported name in order.
A warning or error, a missing or repeated result, or an axiom outside
`propext`, `Classical.choice` and `Quot.sound` fails verification. The logs
are in `.lake/verification/build.log` and `.lake/verification/audit.log`.

For a library build, a single regression suite and a direct audit, run

```bash
lake build Decoupling
lake env lean -DautoImplicit=false Decoupling/Converse/ThresholdExamples.lean
lake env lean -DautoImplicit=false Decoupling/Audit.lean
```

The audit checks dependencies. The acceptance reviews separately examine
explicit premises, operational definitions, constants and quantifier order.

## Detailed certified content

For binomial weights `P`, `flaggedError n p b` is the variational expression

```text
2 * Σ j, P j * (1 - sup_q Σ k, min (P k) (gain j b k * q k))
```

over real probability vectors `q` on `{0, ..., n}`, where
`gain j b k = min 1 (2 ^ ((j : ℤ) + b - k))`.
The tail proofs use only nonemptiness and boundedness; they never assume that
a maximizer exists. Independently, `Decoupling.Flagged.Attainment` identifies
the simplex with the weights of Mathlib's compact `Convexity.StdSimplex`, proves
continuity of the score, and applies the extreme value theorem. Consequently,
`exists_conditionalScore_eq_conditionalOptimum` gives an actual maximizer and
`isGreatest_conditionalOptimum` shows that the supremum is attained.

`Decoupling.Flagged.Greedy` strengthens this abstract attainment to an explicit
optimizer. For capacities `P k / f k`, `prefixCapacity` records the capacity of
the initial coordinates, `greedyCutoff` is the first coordinate whose prefix
including that coordinate can absorb unit mass, and `greedyMass` fills every
earlier coordinate to capacity, places the residual at the cutoff, and assigns
zero later. The proof establishes nonnegativity, capacity bounds, unit mass and
global optimality through a pointwise dual certificate with price `f cutoff`.
`exists_greedy_optimum` exposes the general finite water-filling theorem.
For the flagged gains, `gain_antitone` and `one_le_flaggedPrefixCapacity` verify
its hypotheses. Consequently `greedyAllocation_mem_probabilitySimplex`,
`conditionalScore_le_greedyAllocation`, and
`conditionalOptimum_eq_greedyAllocation` prove the paper's increasing-count
greedy maximizer statement. `flaggedError_eq_two_sum_one_sub_greedyAllocation`
rewrites the total finite error with these explicit maximizers.

The module `Decoupling.Flagged.Tails` proves, for `0 ≤ p ≤ 1`:

- `flaggedError n p b ≤ 2 * independentTailGE n p (b+1)`;
- for `1 ≤ s`,
  `2 * (1 - 2^(-s)) * independentTailGE n p (b+s) ≤ flaggedError n p b`.

Here `independentTailGE n p t` is the exact finite double sum for
`Pr (K - J ≥ t)` with independent binomial counts. Thus the two thresholds
encode `K-J>b` and `K-J≥b+s`, respectively.

For `0 < p < 1`, `flaggedError_eq_zero_iff` proves

```text
flaggedError n p b = 0 ↔ n ≤ b.
```

`Decoupling.Probability.IndependentCounts` constructs two independent binomial
counts on an infinite product probability space and proves the exact identity
between their signed-count tail probability and `independentTailGE`. The joint
law, not just the two marginals, is a product of binomial measures.

`Decoupling.Probability.SignedCLT` computes mean zero and variance
`2*p*(1-p)`, applies Mathlib's one-dimensional CLT, and proves a moving-threshold
Portmanteau argument. For `0 < p < 1`, if `b n / √n → u` and `s n / √n → 0`, then
`independentTailGE n p (b n+s n)` tends to the limiting Gaussian upper tail at
`u`. Both the constant offset and `Nat.sqrt (Nat.sqrt n)` offset are proved.

Finally, `Decoupling.Flagged.Asymptotics` combines the two finite tail estimates
with these limits. For `0 < p < 1`, `u ≥ 0`, and `b n / √n → u`,
`tendsto_flaggedError_clt` gives

```text
flaggedError n p (b n)
  → 2 * (gaussianReal 0 (signedVariance p)).real (Set.Ioi u).
```

Here `signedVariance p` is the nonnegative-real parameter `2*p*(1-p)`, so the
right side is exactly twice the upper-tail mass at `u` of a centered Gaussian
with that variance.

`Decoupling.Probability.GaussianTail` defines
`standardNormalCDF x = (gaussianReal 0 1).real (Set.Iic x)` and proves Gaussian
standard-deviation scaling, the upper-tail/complement formula, and
`standardNormalCDF 0 = 1/2`. `Decoupling.Flagged.GaussianAsymptotics` consequently
rewrites the limit in the supplement's normalization as

```text
2 * (1 - standardNormalCDF (u / √(2*p*(1-p)))).
```

For `p = 1/2`, `tendsto_flaggedError_clt_cdf_of_eq_half` proves the exact limit
`2 * (1 - standardNormalCDF (√2 * u))`. No unproved `erfc` identity is used.
`gaussianReal_real_Ioi_pos` also proves that every nondegenerate Gaussian upper
tail is strictly positive.

`Decoupling.Probability.Concentration` computes the exact mean and variance of
the full signed count sum and proves the finite Chebyshev bound

```text
independentTailGE n p t ≤ n * (2*p*(1-p)) / t^2    for t > 0.
```

Together with tail antitonicity and the rounded-budget CLT, this yields the full
zero-error threshold `tendsto_flaggedError_zero_iff`: for `0 < p < 1`,
`flaggedError n p (b n) → 0` **if and only if** `b n / √n → ∞`. For the flagged
state this equivalence is now also a statement about the operational LOCC
optimum, through `iidOperationalError_eq_flaggedError` (see
`FlagAchievability` and `FlaggedOperational` below).

### Multi-round LOCC, purifications, and operational error

`Decoupling.LOCC.Core` defines a finite adaptive two-party LOCC tree. Alice and
Bob may alternate, and every classical outcome selects a continuation. The
realization sums every instrument branch and is a constructed CPTP channel, so
there is no postselection. `ofOneWay_realization_map` proves that Lean-QIT's
one-way LOCC embeds exactly; it is not used as a substitute for the general
class. Complete classical transcripts have a pathwise **cost-label** bound by
`maxBellCost`, including a checked two-round example whose labels sum to
`1 + 2 = 3`. These labels are annotations: `realization` does not inspect them,
and they are not physical resource accounting. The physical per-run Bell cap is
instead enforced by `appendBellResource` and `effectiveChannel` below.

The same module now proves exact closure under local preprocessing and
postprocessing. `prependAlice` and `prependBob` insert a deterministic local
channel before the tree. `postprocessAlice` and `postprocessBob` recursively
compose a local channel with every terminal leaf. Their `realization_map`
theorems identify the full adaptive realization with composition by the
corresponding local product channel; the four `maxBellCost` theorems show that
all these transformations preserve the pathwise cost labels. This is the
interface needed to wrap Lean-QIT's teleportation LOCC with local preparation
and register reindexing, without replacing the general protocol class.

`Decoupling.LOCC.Purification` uses the full Schatten-1 norm. Every admissible
finite-reference extension is proved to be a reference-channel image of the
canonical purification. Consequently `sSup_extensionErrorSet` identifies the
worst-case extension error with `canonicalPurificationError`.
`extensionError_eq_canonicalPurificationError_of_purifies` strengthens this to
an exact equality for every finite purification. Its proof covers both reference
dimension comparisons, hence also rank-deficient states, and includes a local
kernel-checked reproof of isometric trace-norm invariance because the analogous
Lean-QIT theorem is private.

`Decoupling.LOCC.Operational` enforces the Bell budget with actual physical
resources, not just numerical labels. `bellResource budget` is the IID tensor
power of `budget` qubit Bell pairs. `appendBellResource` adjoins it and
rearranges the two halves into the laboratories; `effectiveChannel` then applies
the adaptive tree, yielding the effective map `ω ↦ Λ(ω ⊗ Φ₂^⊗budget)`.
`protocolError` is its worst-case full-trace-norm extension error, and
`operationalError` is the infimum over all such multi-round protocols.
`iidOperationalError n budget ρ` specializes this to `A^n:B^n` and
`ρ.tensorPowerBipartite n`, matching the paper's `e_n(b;ρ)` convention.

The module proves the resource-append formula, that `identityProtocol` really
acts as the identity after discarding the resource, nonemptiness and boundedness
of the protocol-error set, the exact `sSup` extension formula, and
`0 ≤ operationalError ≤ 2`. It also proves both defining infimum properties:
`operationalError_le_protocolError` and `le_operationalError`.

`Decoupling.LOCC.ResourceMonotonicity` proves that unused physical Bell pairs can
be discarded without changing a protocol. For every matrix, not only for product
or diagonal inputs, `discardHeadBellResource_map` shows that locally tracing out
the two head resource qubits reduces the appended `(budget+1)`-pair resource to
the exact `budget`-pair resource. The resulting channel identity composes with
an arbitrary adaptive protocol: `enlargeProtocolSucc_effectiveChannel` identifies
the enlarged and original effective channels, and
`enlargeProtocolSucc_protocolError` proves exact equality of their worst-case
full-trace-norm errors, including the canonical reference system. Consequently
`operationalError_succ_le`, `operationalError_antitone`, and
`iidOperationalError_antitone` prove that supplying more Bell pairs cannot
increase either the general or IID operational optimum.

`Decoupling.LOCC.Preparation` adds an exact-preparation interface. The target
replacer has zero error on every reference extension, and any adaptive LOCC
protocol whose effective channel equals that replacer therefore has zero
protocol error. Two terminal local replacers realize this condition for every
product state `σ.prod ξ`, while discarding all supplied Bell halves. The module
proves the matrix-level product-replacer identity, exact effective-channel
equality, zero protocol error, and `operationalError 0 (σ.prod ξ) = 0`. Using
Lean-QIT's product/tensor-power identity, it also proves
`iidOperationalError n 0 (σ.prod ξ) = 0`. These are exact product-state results;
they do not assert zero error for an arbitrary entangled input.

`Decoupling.LOCC.Teleportation` connects Lean-QIT's exact teleportation
calculation to the project's physical resource. The theorem
`bellResource_eq_teleportationEntanglementResource` proves, including at budget
zero, that `budget` qubit Bell pairs arranged as `BellHalf budget × BellHalf
budget` are exactly the canonical maximally entangled state used by
`teleportationEntanglementResource (BellHalf budget)`. The module then uses
`OneWayLOCC.prodIdRight` to lift the finite one-way LOCC teleportation protocol
by an untouched right-hand spectator. Its explicit resource-augmented channel
is proved equal, on every joint input state, to
`teleportationLOCCResourceChannel ⊗ id`; consequently
`liftedTeleportationResourceChannel_applyState` preserves every state on
`q × ref`.

`Decoupling.LOCC.TeleportationPreparation` turns this into exact preservation of
every target state on `a × q` when its right-hand register is teleported.
`Decoupling.LOCC.TeleportationPreparationProtocol` then constructs the actual
physical adaptive-tree protocol: Alice locally prepares both target halves and
retains her Bell half, Bob discards his original input and retains his Bell
half, and the lifted one-way LOCC teleportation transfers the prepared Bob
register. The proof includes the full matrix identity for arbitrary, possibly
off-diagonal inputs, rather than only a product-state calculation. For every
`ρ : State (a × BellHalf budget)`,
`teleportationPreparationProtocol_effectiveChannel` proves that the physical
effective channel is exactly `Channel.replacer ρ`. Consequently the protocol's
worst-case full-trace-norm reference-extension error is zero, and
`operationalError_teleportationTarget_zero` gives `operationalError budget ρ = 0`.
This includes entangled targets, but the Bob system must be exactly the supplied
`budget`-qubit tensor power; it is not yet the paper's universal finite-`n`
achievability theorem.

`Decoupling.LOCC.FlaggedState` constructs the physical two-qutrit state
`ω_p = p |Φ⟩⟨Φ| + (1-p) |22⟩⟨22|`, with the Bell vector embedded in levels zero
and one. It proves the complete diagonal-entry formula and both endpoint
identifications. `Decoupling.LOCC.FlaggedMeasurement` defines the local binary
computational-basis flag POVM, using flag `1` for levels zero/one and flag `0`
for level two, and defines the joint POVM as the Kronecker product of the two
local effects. The Born-rule calculations prove that the joint outcomes `(1,1)`
and `(0,0)` have probabilities `p` and `1-p`, respectively, while both mismatched
outcomes have probability zero. These are physical-state and measurement-law
results; they do not by themselves prove the operational LOCC/variational
error equality.

`Decoupling.LOCC.FlaggedMeasurementTensor` adds a general finite product POVM
and a right-nested tensor-power POVM. It proves the Born-rule product formula
for arbitrary product states and, inductively, the coordinate-product formula
for every IID tensor power. Specializing to the joint qutrit flags yields the
complete law of every length-`n` pair of flag strings: each coordinate
contributes `p` for `(1,1)`, `1-p` for `(0,0)`, and zero for either mismatch.
This includes all string outcomes, not merely their marginal counts.

`Decoupling.LOCC.FlaggedCount` then proves the marginal count law operationally
from those POVMs. A general coarse-graining construction sums both effects and
Born probabilities over classical fibers. The first flagged coarse-graining
returns `some x` for an aligned string or `none` for a mismatch; every aligned
fiber is proved to be a singleton, and the mismatch class has probability zero.
Its aligned weights are `p^j(1-p)^(n-j)`. A second coarse-graining records
`j : Fin (n+1)`. An explicit equivalence between bit strings and finite subsets
shows that the weight-`j` fiber has cardinality `n.choose j`, so
`flaggedCountPOVM_prob_some` is exactly `Decoupling.Flagged.binomialWeight n p j`,
and `flaggedCountPOVM_prob_none` is zero. Thus the binomial weights in the
variational expression are now proved to be the actual local-measurement count
law of the physical qutrit source.

`Decoupling.LOCC.SchmidtRankOverlap` proves the general linear-algebraic bound
needed by a Schmidt-rank converse. For every normalized pure vector on `a × a`,
its amplitude matrix has Hilbert--Schmidt square one, and its overlap with the
canonical maximally entangled vector is exactly the normalized matrix trace.
Consequently its squared overlap is exactly `|Tr M|² / |a|`. If the rank of the
amplitude matrix is at most `r`, Lean-QIT's singular-value Cauchy--Schwarz
estimate and trace-norm variational bound imply that this squared overlap is at
most `r / |a|`. This is a general normalized-vector theorem; it is not yet the
paper's operational LOCC converse.

`Decoupling.LOCC.SchmidtClass` formalizes the Schmidt-number obstruction behind the
converse. The Schmidt rank of a bipartite amplitude is the complex rank of its
coefficient matrix, and a `SchmidtClass D` operator is a nonnegative combination
of rank-one terms whose amplitudes have Schmidt rank at most `D`.
`schmidtRank_le_bilocal` proves that a product of two local operators cannot
increase the Schmidt rank. Combined with Lean-QIT's rank-one expansion of a
Kronecker product of Kraus maps, `SchmidtClass.kron_ofKraus` shows that every
product of two completely positive maps preserves each class, whether or not the
maps are trace-nonincreasing; `SchmidtClass.kron` restates this for
trace-nonincreasing maps, and
`MultiRoundLOCC.schmidtClass_realization` proves by induction on the protocol tree
that the realization of every adaptive multi-round LOCC protocol maps each class
into itself. The regressions check that a product vector has Schmidt rank at most
one, that the two-qubit maximally entangled amplitude has rank two, and that a
concrete adaptive tree lands in the right class.

`Decoupling.LOCC.SeparablePreservation` proves the analogue for the class of
separable states: `MultiRoundLOCC.isSeparable_realization_applyState` states
that for every adaptive multi-round LOCC tree `P` and every input state `ρ`,
`QIT.IsSeparable ρ` implies `QIT.IsSeparable (P.realization.applyState ρ)`. The
proof inducts on the actual protocol tree (terminal local channels, Alice and
Bob instrument branches with outcome-dependent continuations) in a private
subnormalized cone of finite sums `∑ i, A i ⊗ B i` of positive semidefinite
factors, closed under zero, positive real scalars, finite sums and Kronecker
products of completely positive maps, and converts to native QIT separability
only at the end; a private lemma proves the cone predicate equivalent to
`QIT.IsSeparable` on normalized states. Zero-probability outcomes contribute
zero and no branch is normalized, so there is no division by a zero mass. The
hypothesis is accepted at any ensemble-index universe and the conclusion is
delivered at the `.{0, 0, 0}` instantiation used throughout the repository; no
transfer between ensemble universes is provided. This is one step of Lemma
`sm:lem:gain` (issue #21): the separating local measurement, the sequential
test, Piani conditioning, the composite effect and the final inequality remain
open. `SeparablePreservationExamples` re-proves the statement at the pinned
universe, accepts the hypothesis at another universe, and instantiates a
product input on two qubits and the Alice and Bob measurement constructors.

`Decoupling.LOCC.FlaggedPure` introduces the pure flagged strings. For a flag
string `x`, `|φ_x⟩` has a Bell pair at each position with flag `1` and `|22⟩` at
each position with flag `0`. The module proves the one-copy matrix entries of
`ω_p`, the normalization, closed form and orthonormality of these vectors, the
exact expansion `ω_p^⊗n = ∑ x, p^|x| (1-p)^(n-|x|) |φ_x⟩⟨φ_x|`, and that exactly
`2^|x|` qutrit strings carry the flags `x`. The squared amplitude on each string
of a sector is `2^(-|x|)`. The regressions evaluate, at `n = 2`, concrete
amplitudes, sector sizes and a diagonal entry of the IID state.

`Decoupling.LOCC.BlockTrace` proves the trace-norm facts needed to split a joint
error along a classical register. `blockDiagonal Z` is the operator with blocks
`Z x`, and `traceNorm_blockDiagonal` proves that its trace norm is the sum of the
trace norms of the blocks. `pinchChannel` reads the register in its own basis.
`sum_block_traceNorm_le` proves that reading the register can only hide error:
the sum of the block errors of two states is at most their joint trace-norm
error. For block-diagonal states `blockState w ν` (a classical register with
conditional state `ν x` of weight `w x`) the pinching is the identity, and
`traceNorm_blockState_sub_same_weight` gives the exact joint error as the
average `∑ x, w x * ‖ν x - ν' x‖₁`.

`Decoupling.LOCC.FlaggedPurification` uses a purification of `ω_p^⊗n` whose
reference is the flag string. The amplitude of `flaggedPurification p n` on a
pair `(x, s)` is `√(p^|x| (1-p)^(n-|x|))` times the amplitude of `|φ_x⟩` on
`s`, and it purifies the IID flagged state. The reference marginal is the
flagged weight law in the computational basis, so the ideal output is block
diagonal with the target state in every block. For a channel `R`,
`flaggedConditionalError p n R` is the average
`∑ x, w_x * ‖R(|φ_x⟩⟨φ_x|) - ω_p^⊗n‖₁`. `flaggedConditionalError_le` proves
that this average is at most the reference error of `R`, for every channel. If
the output never mixes different flag strings, `flaggedOutput_eq_blockState`
shows that the output is block diagonal and
`extensionError_eq_flaggedConditionalError` proves that the reference error
equals the average exactly. These are the two interfaces intended for the
converse and for the achievability proof; neither is itself the operational
flagged equality. The hypothesis is genuine: the replacer channel satisfies it
(`flaggedReplacer_offDiagonal`), while the identity channel does not.

`Decoupling.LOCC.SchmidtRankDiagonal` computes the Schmidt rank of a diagonal
indicator exactly. The amplitude supported on `{(z,z) | P z}` has rank
`Fintype.card {z // P z}`. The proof identifies the range of its coefficient
matrix with extension by zero from the subtype, using the restriction and
extension linear maps rather than a rectangular-matrix dimension assumption.

`Decoupling.LOCC.FlaggedInput` applies this formula to the actual physical input
of a protocol. A flagged string together with `budget` supplied Bell pairs has
Schmidt rank at most `2^(|x|+budget)`, where the sector cardinalities and the
Bell-pair normalization are proved explicitly. Consequently
`effectiveChannel_flagged_schmidtClass` shows that every adaptive multi-round
LOCC protocol with that budget maps `|φ_x⟩` into
`SchmidtClass (2^(|x|+budget))`. This is a per-flag output constraint, not yet a
bound on the operational optimum.

`Decoupling.LOCC.RayAlgebra` develops the ray-reflection test. For an
orthonormal family `u`, the sum of any finite set of projectors `|u_i⟩⟨u_i|` is
Hermitian and idempotent, so `1 - 2 ∑ i∈t, |u_i⟩⟨u_i|` is unitary. The trace-norm
variational characterization therefore yields
`|Tr X - 2 ∑ i∈t, ⟨u_i|X|u_i⟩| ≤ ‖X‖₁`.

`Decoupling.LOCC.FlaggedRays` specializes these facts to `|φ_y⟩`. Its overlap
`flaggedRayOverlap y v = ⟨φ_y|v⟩` is the sector coefficient times the trace of
the projected Schmidt-coefficient matrix. Sector projection does not increase
Schmidt rank, and the trace bound and Cauchy--Schwarz give respectively
`|⟨φ_y|v⟩|² ≤ D 2^(-|y|) ‖Π_y v‖²` and `|⟨φ_y|v⟩|² ≤ ‖Π_y v‖²`. For
`D = 2^(j+b)`, their combination is exactly the gain
`min {1, 2^(j+b-|y|)}` times the sector norm. Summing over the nonnegative
rank-one decomposition proves the same gain bound for the real ray weight of
any operator in the corresponding Schmidt class. The numeric regression checks
that the one-copy `|00⟩` amplitude has squared Bell-ray overlap `1/2`, unit
sector norm, and Schmidt rank at most one, and attains the `j = b = 0` bound.

`Decoupling.LOCC.FlaggedConverse` proves the converse half of the paper's
flagged theorem, with the full Schatten-1 norm. The target's weight on
`|φ_y⟩` is exactly `flaggedWeight p y`, and Schmidt-class operators have real
nonnegative ray weights. Selecting the rays with a positive target-minus-output
deficit in the reflection test gives

```text
2 * (1 - ∑ y, min (flaggedWeight p y) (rayWeightRe |φ_y⟩ ν)) ≤ ‖ν - ω_p^⊗n‖₁
```

for every output `ν` in a Schmidt class. Grouping the sector masses by Bell
count, completing the resulting sub-probability vector at count zero, and
applying `Σ min ≤ min Σ` bounds that sum of minima by the conditional score of
a genuine probability vector, hence by `conditionalOptimum`. This yields the
per-output-state bound `two_mul_one_sub_conditionalOptimum_le_traceNorm`, the
per-channel bound `flaggedError_le_flaggedConditionalError`, and finally

```text
flaggedError n p b ≤ iidOperationalError n b (flaggedQutritState p)
```

(`flaggedError_le_iidOperationalError`) for every adaptive multi-round LOCC
protocol with a deterministic physical Bell-pair cap. The reverse inequality
and the resulting equality are proved in `FlagAchievability` below.

`Decoupling.LOCC.SlotModel` defines `slotProd A`, the operator on `Fin n → α`
with entries `∏ i, A i (s i) (t i)`. It multiplies slot-wise, commutes with
the conjugate transpose, has trace `∏ i, (A i).trace`, is rank one when the
factors are rank one, and has its factors permuted by slot permutations.

`Decoupling.LOCC.SectorStates` defines one-register sector operators on
function labels and proves a trace-norm estimate for them. These operators
live on ONE register `Fin n → Fin 3`; each slot carries a 3 × 3 block
(`rankOneMatrix bellAmpQ`, `diagPairQ`, `pair22Q`). They are only the diagonal
restrictions of the two-register blocks of the flagged model, not the
two-register states themselves: `sectorTarget y` is not `|φ_y⟩⟨φ_y|`, and
`sectorOutput y S` is not a state of the `n` qutrit pairs. (An earlier version
of this paragraph described them as two-register states with Bell pairs; that
description was wrong. The theorem statements were and are exactly as stated.)
What is proved: `sectorOutput y S − gain j b |y| · sectorTarget y` is positive
semidefinite with trace `1 − gain j b |y|`, and
`traceNorm_sum_sectorOutput_sub_target_le` bounds the mixture with law `q` by
`2 (1 - ∑ k, gain j b k * q k)`. These are one-register statements. The
two-register lift is `Decoupling.LOCC.SectorStates2` below.

`Decoupling.LOCC.IndKraus` treats indicator Kraus maps. For maps
`F : ι → α` (output) and `D : ι → κ` (discarded register), the operators
`K_d s i = [F i = s ∧ D i = d]` describe a channel that reads `F i` and
discards `D i`. When `(F, D)` is injective the channel is trace preserving;
the entrywise action of one map and of the Kronecker product of two is proved.

`Decoupling.LOCC.FlagRouting` proves that for input flags `x`, output flags
`y` and a budget `b` there is a routing: output slots `S` with flag `1`, of
size `min (|x| + b) |y|`, in bijection with the disjoint union of input slots
`Tin` of `x` and resource qubits `Tres`.

`Decoupling.LOCC.AppendMatrix` proves the entrywise formula for the
Bell-resource append on every matrix, including the cross matrices
`|ψ⟩⟨χ|` between two amplitudes, and `Decoupling.LOCC.FlagBlocks` proves that
the `(x, y)` block of `id ⊗ R` on the flagged purification is `R` applied to
the cross matrix of the flagged strings `x` and `y`.

`Decoupling.LOCC.SectorStates2` lifts the one-register sector operators to the
pair of registers along the diagonal isometry `V|u⟩ = |u u⟩`. `sectorTarget2 y`
is `|φ_y⟩⟨φ_y|`; `sectorOutput2 y S` is the output of a flag sector: Bell
pairs on `S`, the dephased state `(|00⟩⟨00| + |11⟩⟨11|)/2` on the other slots
with flag `1`, and `|22⟩` elsewhere. `sectorOutput2_sub_gain` shows that it
exceeds `gain j b |y| · sectorTarget2 y` by a positive operator of trace
`1 - gain j b |y|`, and `traceNorm_sum_sectorOutput2_sub_target2_le` proves
that the mixture with a probability law `q` satisfying
`gain j b k * q k ≤ binomialWeight n p k` is within
`2 (1 - ∑ k, gain j b k * q k)` of the flagged target. `flaggedTarget_submatrix`
identifies the flagged target `ω_p^⊗n` on the tensor-power type with the
mixture `∑ y, flaggedWeight p y • sectorTarget2 y` in function-label
coordinates.

`Decoupling.LOCC.FlagRoute` models one laboratory's register by
`LeafLabel n b = (Fin n → Fin 3) × (Fin b → Fin 2)`. For a routing `e`, the
leaves are the indicator Kraus maps of Alice's output levels `routeFA e y z`,
Bob's output levels `routeFB e y z` and the discarded register
`routeD Tin Tres`. The routed output and the discarded register determine the
input, the number of compatible discarded registers is
`2 ^ ((|x| - |Tin|) + (b - |Tres|))`, and the two leaves send the unnormalised
flagged input `|φ_x⟩ ⊗ Φ_b` to `2 ^ (|x| + b)` times the pure output state of
the outcome `(y, z)`.

`Decoupling.LOCC.FlagInstrument` is Alice's first instrument. She reads her
flags `x`, draws the outcome flags `y` with a law `w x y` and the bit string
`z` uniformly; the branch of `(x, y, z)` is the Lüders projection onto the flag
sector `x` scaled by the weight of `(y, z)`. The branches sum to the flag
pinching channel, which is the identity on inputs that are block diagonal in
the flags.

`Decoupling.LOCC.FlagLeaves` transports the leaves to the tensor-power types
and proves `kron_leaf_flagged`: the two leaves send the normalised flagged
input to the pure output state of the outcome `(y, z)`.

`Decoupling.LOCC.FlagChoice` defines the law of the random choice: given the
input flags `x`, the outcome flags `y` are drawn from the greedy optimizer of
the input count, spread uniformly over the strings of each output count. It
is a probability law which never asks for more target weight than the target
has, and averaging over the input flags is the binomial average.

`Decoupling.LOCC.FlagAchievability` assembles the achievability protocol and
proves the flagged theorem of the paper, with the full Schatten-1 norm:

```text
iidOperationalError n b (flaggedQutritState p) = flaggedError n (p : ℝ) b
```

The protocol is one Alice instrument followed by terminal local channels: read
the flags, broadcast `(y, z)`, and route Bell pairs into
`min (|x| + b) |y|` output slots. Alice's flag measurement keeps different
flag strings from leaking into each other, so the error on the flagged
purification is the average of the errors on the flagged strings; on each
flagged string the output is a mixture of two-register sector states, bounded
in `SectorStates2`. Averaging gives the achievability inequality
`iidOperationalError_le_flaggedError`, which together with the converse of
`FlaggedConverse` gives the equality, for every `n`, every `b` and every `p`
in the unit interval.

`Decoupling.LOCC.FlaggedOperational` draws the operational consequences for
the flagged state: the exact zero-error criterion
`iidOperationalError n b (flaggedQutritState p) = 0 ↔ n ≤ b` for `0 < p < 1`,
the Gaussian limit at the square-root scale in both normalizations, and the
square-root threshold `tendsto_iidOperationalError_flagged_zero_iff`: for
`0 < p < 1`, the operational error with budgets `b n` tends to zero if and only
if `b n / √n → ∞`; and the two tail bounds of Lemma `sm:lem:tails`,
`iidOperationalError ≤ 2 · independentTailGE n p (b + 1)` and
`2 (1 − 2^(-s)) · independentTailGE n p (b + s) ≤ iidOperationalError` for
`1 ≤ s`. The regression suite evaluates the operational error at
`n = 1`, `p = 1/2`, `b = 0` to `1/4`, through the equality and the definition of
the variational expression. The unshifted probability-tail moderate- and
large-deviation limits are proved below; their operational forms with the
paper's original `b n / n` and `b n² / n` hypotheses still require the separate
shifted-budget interface for the tail threshold `b n + 1`.

`Decoupling.LOCC.FlaggedErrorExponent` specializes the lower tail sandwich to
`s = 1`, where its constant is exactly one, and proves
`tendsto_iidOperationalError_flagged_neg_log_div_of_independentTail`: any
normalized logarithmic limit already proved for
`independentTailGE n p (b n + 1)` transfers to the exact operational error
`iidOperationalError n (b n) (flaggedQutritState p)`. This theorem does not
prove shifted-budget asymptotics; that separate interface remains outside its
scope.

### Finite probability and deviation infrastructure

The following modules formalize the finite signed-increment model used by the
flagged tail bounds. Together they prove the complete unshifted tail-probability
moderate- and large-deviation limits stated at the end of this section. They do
not yet claim the corresponding theorem for the operational error at the
shifted threshold `b n + 1`.

* `Decoupling.Probability.FiniteFlagModel` defines independent supply/demand
  flags, their signed increments, product weights and event probabilities. It
  proves normalization, the exact two-binomial-coefficient count formula, the
  identification `flagProb_tail_eq_independentTailGE` with the previously used
  independent-count tail, and positivity below the maximal threshold.
* `Decoupling.Probability.ExponentialTilt` proves the one-copy and product MGF
  formulas, Markov's exponential upper-tail bound, normalized exponential
  tilting, exact change of measure and its upper-band lower bound. It computes
  the tilted mean and variance, proves positivity of the variance for
  `0 < p < 1`, and gives the centered-band Chebyshev estimate.
* `Decoupling.Probability.CumulantGeneratingFunction` identifies the natural-log
  CGF derivatives, proves strict monotonicity of the first derivative for
  `0 < v < 1/2`, obtains every slope in `(0,1)` by the intermediate value
  theorem, and proves the large-tilt limits and continuity of the second
  derivative.
* `Decoupling.Probability.RateFunction` defines the one-sided natural-log
  Legendre rate. It proves the two local expansions at zero, rate attainment at
  the matching tilt, positivity, continuity and strict increase on the paper's
  domain, the endpoint value at slope one, and the balanced formula
  `rateFunction (1/4) β = 2 * (log 2 - binaryEntropy ((1+β)/2))` with its
  explicit maximizing tilt.
* `Decoupling.Probability.RateFunctionBaseTwo` defines the paper's base-two
  rate `rateFunction2 v β = rateFunction v β / log 2`. It proves the equality
  with the base-two supremum over `t ≥ 0` through the explicit tilt rescaling
  `t ↦ t * log 2` (with genuine boundedness of the objective, not a junk
  supremum), transfers positivity, monotonicity, strict monotonicity,
  continuity and the endpoint `-log v / log 2`, and proves the balanced formula
  `rateFunction2 (1/4) β = 2 * (1 - binaryEntropy ((1+β)/2) / log 2)` together
  with its maximizing base-two tilt `logb 2 ((1+β)/(1-β))`. The name
  `binaryEntropy2` is intentionally left to the binary-entropy-inverse module.
* `Decoupling.Probability.RateFunctionInverse` proves the analytic core of the
  inverse-budget formula. For `0 < v < 1/2` it shows that `rateFunction v` maps
  `[0,1]` continuously and strictly increasingly onto `[0, -log v]`, so every
  `γ` in that range has a unique preimage. The total function `rateFunctionInv`
  implements the paper's piecewise convention (zero below the range, the
  preimage inside it, one at or above `-log v`), with both inverse identities,
  monotonicity, range and continuity on `[0, -log v]`. The base-two inverse
  `rateFunction2Inv v γ = rateFunctionInv v (γ * log 2)` satisfies
  `rateFunction2 v (rateFunction2Inv v γ) = γ` on `[0, -log v / log 2]`,
  `rateFunction2Inv v (rateFunction2 v β) = β` on `[0,1]`, and equals one at or
  above the maximal exponent; `existsUnique_rateFunction2_eq` states the unique
  base-two preimage. The operational reliability function `β_ρ(γ)` is not
  claimed here.
* `Decoupling.Probability.BinaryEntropy` proves the endpoint values, continuity,
  symmetry and strict monotonicity on `[0,1/2]` by identifying the definition
  with Mathlib's binary entropy.
* `Decoupling.Probability.FiniteFlagBounds` proves event nonnegativity,
  monotonicity and the upper bound one. Its all-`+1` atom gives the tail lower
  bound `(p*(1-p))^n`, hence the eventual constant bounds required by the
  large-deviation `liminf`/`limsup` API and the moderate-deviation lower side.
  `Decoupling.Probability.ModerateExponentBounds` supplies the remaining
  moderate-deviation constant upper side with explicit nonsharp constant `13`,
  using an explicit tilt and a variance-controlled band for both positive and
  negative integer budgets.
* `Decoupling.Probability.TiltRateBridge` identifies the finite-model mean and
  variance with the CGF derivatives and exports the centered-band bound in rate
  notation. `Decoupling.Probability.DeviationHypotheses` discharges the concrete
  Markov, change-of-measure, monotonicity, band, inverse-tilt, continuity,
  attainment and local-expansion interfaces needed by the deviation assembly.
* `Decoupling.Probability.ExponentLimits` proves that the harmless factor two in
  the operational tail sandwich disappears from normalized logarithmic limits,
  and converts matching real `liminf`/`limsup` bounds to a limit when the
  required explicit eventual boundedness is supplied.

* `Decoupling.Probability.DeviationPrinciples` proves the generic Markov and
  exponential-tilt halves of both deviation principles, with explicit real
  `liminf`/`limsup` boundedness hypotheses and exact integer-band handling.
  `Decoupling.Probability.ConcreteDeviationPrinciples` discharges every one of
  those hypotheses using the modules above. Its main theorems prove
  `tendsto_flagProb_neg_log_div_rate`, `tendsto_flagProb_neg_log_div_md`, and
  their `independentTailGE` forms. At `p = 1/2`, the large-deviation limit is
  further rewritten as
  `2 * (log 2 - binaryEntropy ((1+β)/2))`. The paper's base-two normalizations
  are proved as `tendsto_flagProb_neg_logb_div_rate` (limit `rateFunction2`),
  `tendsto_flagProb_neg_logb_div_md` (denominator `b²/(4 v n log 2)`) and
  `tendsto_flagProb_neg_logb_div_quarter`. These are complete unshifted tail
  theorems; the operational threshold `b+1` is kept separate.

* `Decoupling.LOCC.FlaggedErrorExponent` specializes the operational tail
  sandwich to `s = 1` (constant exactly one) and transfers any normalized
  logarithmic limit of `independentTailGE n p (b n + 1)` to
  `iidOperationalError n (b n) (flaggedQutritState p)`.
  `Decoupling.LOCC.FlaggedDeviationPrinciples` combines this with the
  shifted-budget asymptotics (issue #1) and proves the paper's `sm:eq:ld` and
  `sm:eq:md` for the exact operational error under the paper's original budget
  hypotheses, in natural-log and base-two normalizations.
* `Decoupling.Probability.BinaryEntropyInverse` (issue #4) constructs the total
  inverse `binaryEntropyInv` of the natural-log binary entropy on `[0,1/2]`,
  the base-two entropy `binaryEntropy2` and its inverse `binaryEntropy2Inv`.
* `Decoupling.LOCC.FlaggedInverseBudget` proves Eq. `sm:eq:inverse-budget` for
  the flagged state: the operational reliability rate equals the inverse rate
  below the maximal exponent and one at or above it. The repository's
  `errExponent` uses natural logarithms, so the paper's base-two exponent `γ`
  enters as `γ · Real.log 2`.
  `Decoupling.LOCC.FlaggedBalancedRates` proves the first balanced rate curve
  of Eq. `sm:eq:two-rates`,
  `β_{ω_{1/2}}(γ) = 1 − 2 h₂⁻¹(max{0, 1−γ/2})`. For the second curve it proves
  the exact minimizer `min {q∈[0,1] : 1−h₂(q)≤γ} = h₂⁻¹(max{0,1−γ})` and the
  analytic curve `1/2 − h₂⁻¹(max{0,1−γ})`.
  `Decoupling.LOCC.FlaggedRelativeEntropy` proves
  `D(ω_p‖ω_{1/2}) = 1−h₂(p)` for all `p`, including endpoints, in QIT's
  support-aware base-two `EReal` relative entropy. The reduction for the operational
  `L_{ω_{1/2}}(γ)` is proved in `FlaggedDephase` and `FlaggedFeasible`.
  Finite relative entropy forces support on the Bell and flag subspace.
  Alice's dephasing fixes the reference and maps every such candidate to
  a flagged state. Both relative entropy and cost are monotone under this
  channel. The converse inclusion follows from the exact entropy and cost
  of each flagged state. `Decoupling.LOCC.flagged_two_rates` gives both curves for all $γ≥0$.
  `reverseRelativeEntropy_flaggedHalf` gives the saturation threshold in bits.

### Entanglement cost, prescribed-component AEP, shifted budgets, and reliability rate

`Decoupling.LOCC.EntanglementCost` defines state preparation by the same
adaptive multi-round LOCC protocols with a deterministic physical Bell-pair
cap, but without a reference system: `preparationErrorAt` is the full
trace-norm distance between the protocol output on an input `σ` and the target
`ρ`, `preparationError` is its supremum over all input states,
`operationalPreparationError` its infimum over protocols,
`iidOperationalPreparationError` its IID specialization, and
`entanglementCost ρ = sInf {r | achievablePrepRate ρ r}` with `⊤` for the empty
set. `entanglementCost_le_of_protocols_ofReal` turns a protocol sequence with
vanishing preparation error and budget `≤ r n` eventually into
`entanglementCost ρ ≤ r`.

`Decoupling.LOCC.FlaggedPreparation` realizes shared-random-flag preparation
of `ω_p` as an adaptive LOCC tree: Alice's instrument samples a flag string
`y` with the product law `p^{|y|}(1−p)^{n−|y|}`, the branches either route
one physical Bell pair per `Φ` flag (for `|y| ≤ b`, reusing the routing and
leaf machinery of `FlagRoute`/`FlagLeaves` at the all-zero input flags) or
prepare `|22⟩^{⊗n}` locally as the fallback. Its output is the mixture of
`|φ_y⟩⟨φ_y|` over the budget-admissible strings plus the fixed fallback state
on the tail, and
`preparationError_flaggedPreparationProtocol_le_two_tail` bounds its
preparation error by `2 · flaggedTailWeight p n b`.
`Decoupling.LOCC.FlaggedEntanglementCost` computes the first two moments of
the binomial flag count, bounds the tail weight by Chebyshev
(`flaggedTailWeight_le_chebyshev`), and with the deterministic budget
`flaggedPreparationBudget p n = ⌈n p + √n · √(√n)⌉` proves that the tail
weight tends to zero (`tendsto_flaggedTailWeight`). Consequently
`entanglementCost_flaggedQutritState_le` gives `E_C(ω_p) ≤ p`,
`entanglementCost_flaggedQutritState_zero` gives the exact endpoint
`E_C(ω_0) = 0`, and `entanglementCost_flaggedQutritState_one_le` gives
`E_C(ω_1) ≤ 1`. The matching converse `E_C(ω_p) = p` is not claimed.

`Decoupling.Information.PrescribedComponent` proves the prescribed-component
AEP lemma (Lemma `sm:lem:component`), in base-two units matching QIT's
`State.relativeEntropy`. The main theorem `exists_prescribedComponent_sequence`
says: for states `ξ, ρ : State a` with `ξ.relativeEntropy ρ = (D : EReal)` and
any `rate > D`, there exists a sequence of operators `T n` on
`TensorPower a n` with `0 ≤ T n` (positive semidefinite),
`T n ≤ 2^(n·rate) ρ^⊗n` in the Loewner order, `Tr (T n) ≤ 1`, and
`‖T n − ξ^⊗n‖₁ → 0` in the full Schatten-1 norm. The explicit construction
`prescribedComponent ξ ρ δ n = P_n Q_n ξ^⊗n Q_n P_n` uses the spectral
threshold projectors of `ξ` and `ρ` (`componentQProjector`,
`componentPProjector`); the acceptance probabilities are controlled by a
finite-product Chebyshev bound for the log-likelihood score
(`tendsto_seqWeight_dev_lower_zero`, `tendsto_seqWeight_dev_upper_zero`), the
Loewner domination by `prescribedComponent_le_scaled`, and the trace-norm
convergence by an explicit purification and partial-trace contractivity
(`traceNorm_prescribedComponentFin_sub_le`,
`tendsto_traceNorm_prescribedComponentFin_sub`). The support condition is
explicit (`Matrix.Supports ξ.matrix ρ.matrix`, equivalently finite relative
entropy); auxiliary results include `relativeEntropy_self` and
`relativeEntropyPSDReferenceTraceLogFinite_eq_spectral`.

`Decoupling.Probability.ShiftedBudgets` (issue #1) isolates the elementary
real-analysis bookkeeping for shifted integer budgets `b + 1`: for
`b : ℕ → ℕ`, `b n / n → β` implies `(b n + 1) / n → β` (`tendsto_succ_div_nat`);
`b n² / n → 0` implies `(b n + 1)² / n → 0`
(`tendsto_succ_sq_div_nat_of_sq_div_nat`); `b n² / n → ∞` implies both
`b n → ∞` and `(b n + 1)² / n → ∞` (`tendsto_atTop_of_sq_div_nat_atTop`,
`tendsto_succ_sq_div_nat_atTop`) and `(b n + 1)² / b n² → 1`
(`tendsto_succ_sq_div_sq`); and for `0 < v` the denominator `4 v n` preserves
zero/infinite limits, rescales finite limits by `4 v`, and keeps the shifted
ratios tending to `1` (`tendsto_sq_div_four_mul_n*`,
`tendsto_succ_sq_div_four_mul_n*`). The module depends on Mathlib only.

`Decoupling.LOCC.Reliability` (issue #2) defines the operational reliability
rate `β_ρ(γ)` (Eq. `beta`, Eq. `sm:eq:reliability`). `errTerm e n` is `⊤` for
`e = 0` and `ENNReal.ofReal (-log e / n)` otherwise with the **natural**
logarithm (the explicit `-log 0 = +∞` convention, `errTerm_zero`); the
manuscript uses base-two logarithms, so the paper's exponent `γ` (in bits)
corresponds to the Lean exponent `γ * Real.log 2` (i.e.
`reliabilityRate ρ (ENNReal.ofReal (γ * Real.log 2))` is the paper's
`β_ρ(γ)`).
`errExponent e = liminf (errTerm (e n) n)`; `ReliabilityAdmissible ρ γ b` says
`iidOperationalError n (b n) ρ → 0` and `γ ≤ errExponent`;
`reliabilityRate ρ γ = sInf { limsup (b n / n) | b admissible }` in `ℝ≥0∞`
(`⊤` for the empty set). `reliabilityRate_mono` proves monotonicity in `γ`;
`reliabilityAdmissible_congr_eventuallyEq`,
`limsup_budgetRate_congr_eventuallyEq` and
`reliabilityRate_mem_congr_eventuallyEq` prove invariance under eventually
equal schedules. Using the near-optimizer lemma
`exists_iid_protocolError_lt_add` and the tolerance
`errorTolerance n = 2^{-n²}`, `le_errExponent_add_errorTolerance` shows that
padding an error sequence by `2^{-n²}` does not lower its exponent, and
`protocolReliabilityRate_eq_reliabilityRate` identifies `reliabilityRate` with
the infimum over protocol sequences.

### General reliability converse (issue #25)

`reliabilityRate_ge_operational` (in the
`Decoupling.LOCC` namespace) proves the operational rate bound for every
nonnegative exponent by constructing preparation sequences and using
convexity, including the boundary case. The one-bit version controls the
limsup for positive exponents. `ReliabilityWinterJoint` proves the stronger
liminf bound for each admissible sequence at positive exponents via low-rank
approximation and grouping. The proof does not assume a Winter modulus.
The earlier conditional assembly is described below.

`Decoupling.LOCC.ReliabilityConverse` gives the full conditional operational
assembly, rather than replacing adaptive LOCC by one-way protocols or replacing
the full Schatten-1 norm by a normalized distance. It constructs a one-bit
flagged extension and proves its marginal and error formulas; lifts the
prescribed-component AEP to bipartite states; derives the component scaling and
Winter-bound limits; and performs the `E_C` cost accounting along admissible
protocol sequences. The exported `reliabilityConverse`,
`reliabilityRate_ge_reliabilityCost` and strengthened
`reliabilityConverse_oneBit` retain explicit hypotheses for finite costs,
identical-copy additivity, monotonicity under the actual adaptive effective
channel, Bell-resource subadditivity, Winter continuity, relative-entropy
nonnegativity, convergence and mixture continuity of `E_C`;
`reliabilityRate_ge_reliabilityCost` additionally takes relative-entropy
faithfulness. The admissibility hypothesis is an error exponent of at least
`γ · log 2` nats, which is the paper's exponent `γ` in bits.

The real-valued `reliabilityCost ρ γ` is
`E_C(ρ) − sInf {E_C(ξ) | D(ξ‖ρ) ≤ γ}`, using `sInf` rather than a truncated
extended-nonnegative-real subtraction. The original minimum-based statements require a minimizer.
`ReliabilityAttainment` proves existence from the cost properties.
`ReliabilityAdditivity` supplies those properties under `ReliabilityWinter`,
the remaining assumption for the general converse.

### Positive rate for exponential accuracy (issue #26)

`ReliabilityConvexBounds` gives the root bound for a lower-cost state
supported on the original support and the reverse-entropy bound for
entangled inputs with a product vector in their support.
`reliabilityCost_saturated_iff_reverse` proves the saturation equivalence
for any state and nonnegative exponent. The older conditional interfaces
below are also available.

`Decoupling.LOCC.ReliabilityPositiveRate` formalizes Proposition
`sm:prop:positive` (lines 1378–1419), conditional on explicit named hypotheses.
The unconditional analytic core is `binaryDivergence_le_sq`
(`d₂(q‖w) ≤ (q−w)²/(w(1−w) ln 2)` for `0<w<1`, `0 ≤ q ≤ 1`) and the
data-processing bound `relativeEntropy_convexMix_le_binary` /
`relativeEntropy_convexMix_le` / `relativeEntropy_convexMix_le_paper`:
for states `ω, χ`, `ρ = (1−w)ω + wχ` and `ξ_t = (1−t)ρ + tχ`,
`D(ξ_t‖ρ) ≤ d₂(w + (1−w)t‖w) ≤ (1−w)t²/(w ln 2)` (Eq. `sm:eq:small`), via
`Channel.prepare` through the binary label and
`State.relativeEntropy_dataProcessing_channel_ge`. It defines
`reverseRelativeEntropy ρ = ⨅ χ separable, D(χ‖ρ)` (using QIT's `IsSeparable`
and `State.relativeEntropy` in bits), `converseCostMin ρ γ = sInf { E_C(ξ) :
D(ξ‖ρ) ≤ γ }` and `converseCost ρ γ = E_C(ρ) − converseCostMin ρ γ` (the
paper's `L_ρ(γ)`, identified with `ReliabilityConverse.reliabilityCost` by
`converseCost_eq_reliabilityCost`). The additional inputs are explicit `Prop`
hypotheses: `ConverseCostHypothesis` (Theorem `sm:thm:converse` as
`β_ρ(γ) ≥ L_ρ(γ)`, with the repository's nats exponent `γ * Real.log 2`;
derivable from #25's `reliabilityRate_ge_reliabilityCost` via
`converseCostHypothesis_of_reliabilityConverse`),
`ECConvexityHypothesis` (convexity of the operational `E_C` along
`(1−t)ρ + tχ`), `RelativeEntropyConvexityHypothesis` (convexity of `D(·‖ρ)`),
`ECFaithfulness` (operational `E_C` vanishes iff separable), `ECFiniteHypothesis`,
`ReverseEntropyAttainmentHypothesis` and `FeasibleCostAttainmentHypothesis`.
From them the module proves `reliabilityRate_ge_root` (Eq. `sm:eq:root`:
`β_ρ(γ) ≥ [E_C(ρ)−E_C(χ)] min{1, √(γ w ln 2/(1−w))}` for
`ρ = (1−w)ω + wχ`), `reliabilityRate_ge_reverseEntropy` (Eq. `sm:eq:rev`:
`β_ρ(γ) ≥ E_C(ρ) min{1, γ/E_rev(ρ)}`), and
`converseCostMin_eq_zero_iff_reverseRelativeEntropy` /
`converseCost_eq_entanglementCost_iff_reverseRelativeEntropy`
(`L_ρ(γ) = E_C(ρ) ↔ γ ≥ E_rev(ρ)`). `ReliabilityPositiveRateExamples` checks
all exported results, including concrete instances of the binary-divergence
bound.

`Decoupling.LOCC.PureStateMajorization` (issue #6) formalizes Nielsen's
deterministic pure-state majorization order for finite bipartite pure states.
It defines the sorted Schmidt probabilities `schmidtProb` (the sorted
eigenvalues of Bob's reduced state, padded by zeros), their prefixes
`schmidtPrefix`, and `SchmidtMajorizedBy ψ φ := ∀ k, schmidtPrefix ψ k ≤
schmidtPrefix φ k`, and proves agreement with `QIT.Majorizes` on padded
finite vectors (`schmidtMajorizedBy_iff_majorizes_padded`) and invariance under
exchanging the two parties (`schmidtPrefix_reindex_prodComm`, via
`Equiv.prodComm`). The necessity direction is
proved for every finite adaptive multi-round LOCC tree: `MultiRoundLOCC.averagePrefix_ge`
and `averagePrefix_eq_of_pure` yield
`MultiRoundLOCC.schmidtMajorizedBy_of_realization_map` and its state form
`MultiRoundLOCC.schmidtMajorizedBy_of_applyState` (no postselection, no
catalysts, arbitrary finite local dimensions). For sufficiency, any majorized
pair of probability vectors is written as a convex combination of permutations
(`exists_perm_weights_of_majorizes`), and an explicit one-way canonical
protocol is built (`canonicalProtocol`, `canonicalProtocol_realization_action`)
proving `exists_canonicalProtocol_of_majorizes`: every canonical diagonal state
`rankOneMatrix (diagAmp lam)` is converted to `rankOneMatrix (diagAmp mu)` when
`QIT.Majorizes mu lam`. The general state sufficiency transports arbitrary
finite-dimensional states: local `ReferenceIsometry` diagonalization and Gram
factorization (`exists_diag_transport`, `ofInjective_diag_conj`,
`isometryChannel_map_eq_conj`, `transport_channels_forward`) reduce `ψ` and `φ`
to canonical diagonal states, the canonical protocol converts between them, and
the inverse local channels map back. This yields
`exists_multiRoundLOCC_of_schmidtMajorizedBy` and its matrix form, and the full
Nielsen theorem `nielsen_pureStateMajorization_iff`: for arbitrary finite types
`a b c d` and pure states `ψ : PureVector (Prod a b)`,
`φ : PureVector (Prod c d)`,
`(∃ P : MultiRoundLOCC a b c d, P.maxBellCost = 0 ∧ P.realization.applyState ψ.state = φ.state) ↔ SchmidtMajorizedBy ψ φ`
(deterministic, zero Bell cost, no postselection or catalysis). The helper
lemmas `prod_apply_eq_sequential`, `kron_idChannel_idChannel_apply`,
`coisometry_comp_isometryChannel_map`, `prod_coisometry_inverse_apply` are
exported as well. `PureStateMajorizationExamples` checks the maximally
entangled and product canonical protocols, a non-diagonal two-qubit state and an
unequal-dimension (`Fin 2 ⊗ Fin 3 → Fin 3 ⊗ Fin 2`) full iff instance, prefix
boundary values, a failing-majorization counterexample, and the necessity
theorem across unequal local dimensions.

`Decoupling.Representation` (issue #7, partial milestones) starts the
finite-dimensional Schur–Weyl infrastructure used by the general-state
achievability proof. `TensorPowerAction` defines the permutation action of
`Equiv.Perm (Fin n)` on words, function space and matrices, the collective
unitary action `V ↦ V^{⊗ n}` on `(Fin n → Fin r) → ℂ`, their representation,
functoriality, unitarity and compatibility with QIT's `TensorPower` /
`unitaryTensorPowerMatrix`, and proves that the two actions commute.
`DoubleCentralizer` defines the permutation commutant/subalgebra, the
collective-unitary span/subalgebra and their commutants; proves the inclusions
`collectiveUnitarySpan ≤ permutationCommutant` and
`permutationSpan ≤ unitaryCommutant`; the exact equality at one copy
(`collectiveUnitarySubalgebra_one_eq_permutationCommutant`) and the exact
two-copy unitary commutant equality `unitaryCommutant_two_eq_permutationSubalgebra`
(via QIT's two-copy Haar twirl); the two-copy decomposition
`H^{⊗2} = Sym² ⊕ ∧²` with explicit orthogonal projectors, `IsCompl`, sector
invariance, block-diagonal commutant elements and traces `r(r±1)/2`.
`SymmetricSector` defines the permutation-averaging projector
`wordSymmetricProjector`, characterizes the symmetric subspace as
permutation-invariant vectors, proves its trace is the number of profiles
`Nat.choose (n + r - 1) n` (bounded by `(n+1)^r`), and proves the Schur-lemma
scalarization `wordSymmetricProjector_schur`. The second milestone adds:
`SmallCases` (exact degenerate equalities for `n = 0` and `r = 1`);
`GeneralStructure` (conjugation invariance of the unitary commutant,
profile-block structure `unitaryCommutant_entry_eq_zero_of_wordProfile_ne`,
preservation of the symmetric subspace, and the stars-and-bars bound
`#profiles ≤ (n+1)^(r−1)`); and `AlternatingSector` (the sign isotypic sector
for all `n`: `wordAlternatingProjector` is an idempotent Hermitian projector in
the permutation span, transforms by the sign character, is invariant under
collective unitaries, spans a finite-dimensional subspace orthogonal to the
symmetric sector for `n ≥ 2`). `Examples` has 97 checks including explicit
`n = 0, 1, 2`, qubits, the two-copy swap sector, permutation invariance, and the
third-milestone word-weight/profile/star-closure checks.
The third milestone adds `HighestWeight`: word weights (`wordProfile_sum`),
dominant weights `DominantWeight r n` with the diagram-count bound
`dominantWeight_card_le_pow` (`#dominant weights ≤ (n+1)^(r−1)` for `r > 0`);
the diagonal-torus profile character `wordProfileCharacter` and its
eigenvalue action on basis deltas
(`diagUnitaryMatrix_diagonalPhase_mulVec_wordBasisDelta`); the finite-dimensional
weight subspaces `wordProfileSubmodule p`, pairwise disjoint
(`wordProfileSubmodule_disjoint`) and spanning (`iSup_wordProfileSubmodule_eq_top`),
on each of which the diagonal torus acts by scalars
(`diagUnitaryMatrix_diagonalPhase_eq_scalar_on_wordProfileSubmodule`) and which
the unitary commutant preserves (`unitaryCommutant_mulVec_mem_wordProfileSubmodule`);
and star-closure of the four spans/commutants in `GeneralStructure`.
`Isotypic` and `IsotypicCount` give the joint blocks before `youngDiagramBlockEquiv` assigns labels.
`CollectiveSpan` identifies the permutation commutant by extracting polynomial
coefficients on joint word profiles and extending the unitary span.
`PermutationSpan` proves the other inclusion by a finite-group argument.

`Decoupling.Converse.FixedTolerances` (issue #20) proves the fixed-tolerance
assembly for Lemma `sm:lem:centre` with two intermediate estimates.
The separable set uses native `QIT.IsSeparable`, specialized to `Type 0` by a
reducible abbreviation that pins QIT's ensemble universe. The module proves its
convex-hull characterization, compactness and closedness, closure under
tensoring, common pair permutations and discarding a pair, and membership of the
maximally mixed state. It defines joint effects on `A^jB^j`, the primal testing
value `inf_T sup_(τ∈SEP) Tr(τT)`, the dual `sup_τ inf_T`, and the smoothing
exponent with normalized states and purified distance. Compactness gives
`exists_separableMax_eq`, `exists_testingValue_eq` and
`exists_smoothingExponent_eq`; separate lemmas establish feasibility,
nonnegativity, monotonicity, the finite-`j` testing bound and the smoothing
comparison.

The exported `fixedTolerances` has the paper's quantifiers
`∃ C, ∀ j ≥ 1, H_j(1/2) − H_j(1/4) ≤ C√j`. Its hypothesis
`GLSmoothingEstimate` records the two inequalities needed at the fixed
tolerance of the manuscript. `Minimax` proves the testing equality.
`SmoothingTesting` proves the consequence of (S33) obtained by dropping the
nonnegative correction on its left. `IIDBlurring` proves the required (S34)
estimate with a dimension-dependent constant. The resulting
`fixedTolerances_unconditional` has no smoothing or minimax premise.

`Decoupling.Converse.BellDiagonal` proves an unconditional component of issue
#21. For every nonempty finite register, `diagonalState` is the uniform average
of the product basis states `|i⟩⟨i| ⊗ |i⟩⟨i|`; hence
`diagonalState_isSeparable` uses native QIT separability with the unchanged
bipartition. The theorem `maximallyEntangled_le_card_smul_diagonalState` proves
`Φ_D ≤ Dδ_D` in the matrix Loewner order: a covariance identity expresses the
difference as a finite nonnegative sum of PSD rank-one matrices, not as an
entrywise comparison. `bellDiagonalState_isSeparable` and
`bellResource_le_two_pow_smul_bellDiagonalState` specialize these results to
the physical `bellResource b`, with `D = 2^b`; the nonempty `b = 0` unit
register is covered. The remaining arguments are assembled by `additionalCopies_unconditional`.

`Decoupling.Converse.SequentialTest` proves the analytic core of the sequential
local test of Lemma `sm:lem:gain`. Leaves are functions `Fin k → Fin m` with
nonnegative real weights that are not assumed normalized; a prefix of length
`i ≤ k` has mass equal to the total weight of its extensions, and its
conditional mean is the weighted mean of the next score, defined only at
positive mass (the value at zero-mass prefixes is an arbitrary parameter `z` in
every exported statement). For `[0,1]`-valued scores, `weighted_hoeffding`
proves the one-step inequality with constant `1/8` (from Mathlib's Hoeffding
lemma applied to the finite probability measure built in the module, with the
zero-total-mass case handled separately) and its division-free variant
`weighted_hoeffding_of_mean`; `expMoment_le` proves the exponential-moment bound
for the centred score without any hypothesis on the conditional means. Under
`μ v = a` at every prefix of positive mass, `typeI_error` bounds the weight of
the reject event `score < k (a − Δ/2)` by `(∑ w) · exp(−kΔ²/2)`; under
`μ v ≤ a − Δ`, `typeII_error` bounds the accept event by the same quantity;
`exp_neg_half_eq_two_rpow` and the `…_baseTwo` variants rewrite the bound as
`2^(−k Δ²/(2 ln 2))`. `SequentialTestExamples` checks the interface, a concrete
two-point instance of the one-step inequality, the statements with their
hypotheses, the empty horizon `k = 0`, and the base-two conversion at concrete
numbers. The local test and `AdditionalCopies` use this concentration estimate.

`Decoupling.Converse.InstrumentOps` provides the instrument and POVM
combinators used by the concrete local test of Lemma `sm:lem:gain`:
`instrumentReindex` (transport of input and output registers along equivalences,
with its branch and trace lemmas), `instrumentReindexOutcome` (outcome
relabelling), `instrumentSeq` (sequential composition, whose total is the
repository's `instrumentChannel`) and `povmReindexOutcome`. Completeness is
preserved by every combinator. `InstrumentOpsExamples` restates the public
interface and checks the definitional identities and a concrete outcome swap of
the controlled-involution instrument.

`Decoupling.Converse.Heisenberg` defines the Heisenberg image of an effect
under a trace-nonincreasing completely positive map as
`heisenberg hΦ E = MatrixMap.krausAdjoint hΦ.kraus E` and proves its basic
properties: trace duality `trace_mul_heisenberg`, positivity, the effect bound
`heisenberg_le_one`, monotonicity, additivity, real linearity, unitality for
channels (`heisenberg_one`), determination by trace duality
(`heisenberg_eq_of_trace_dual`), and `sum_heisenberg_branch_one`: the Heisenberg
images of the unit over the branches of a finite instrument sum to the unit.
`HeisenbergExamples` restates the main statements and checks the identity channel
and the controlled-involution instrument on qubits.

`Decoupling.Converse.SubSeparable` defines `SubSeparable X` (a nonnegative real
multiple of the matrix of a separable state) and proves its closure properties
through a private finite-cone predicate whose normalization to a separable state
is proved from the public QIT API: `subSeparable_of_isSeparable`,
`subSeparable_zero`, `subSeparable_smul`, `subSeparable_add`,
`subSeparable_sum`, `subSeparable_kron_sandwich`, `subSeparable_reindex`,
`subSeparable_kron`, `subSeparable_kron_pair` (the interleaved cut),
`subSeparable_discardFirstPair` and `subSeparable_discardSecondPair`
(discarding one register from each side of the cut, the form Piani's
conditioning step uses), with `subSeparable_posSemidef` and
`subSeparable_trace_nonneg`, and the invariance of `IsSeparable` under
relabelling (`isSeparable_reindex_iff_prodCongr`). Two interface statements of
the design are false as printed and the module proves it:
`not_forall_subSeparable_partialTraceB` / `not_forall_subSeparable_partialTraceA`
(closure under a plain partial trace over one whole side) and
`not_forall_subSeparable_sum` / `not_forall_subSeparable_kron_sandwich` (the sum
and sandwich closures for empty registers). It also exports the normalization
bridge (`exists_state_of_posSemidef_trace_pos`,
`matrix_eq_zero_of_posSemidef_trace_re_eq_zero`) and the state-level product across
the interleaved cut (`isSeparable_prod_pairs'`, stated with
`Equiv.prodProdProdComm`). `SubSeparableExamples` restates the interface and checks
a concrete product-state instance.

`Decoupling.Converse.LocalTest` declares the interface of the sequential local
test of Lemma `sm:lem:gain`: `Pair`, `LocalScore` (outcomes, a score in `[0,1]`,
its mean on `ρ` and the gap), `scoreRate = gap²/(2 ln 2)`, `acceptIndicator`
(the test `k(mean − gap/2) ≤ Σ X_i`), and the structure `LocalTest`, an
instrument on `Pair a b (m+k)` with the two error bounds of Eq.
`sm:eq:local-test`, the product factorization on the i.i.d. state and Piani's
conditional separability as fields. It defines `resourceEffect` and
`compositeEffect` (the sum over accepted records of the Heisenberg pullback
through the branch and through the channel on the remaining pairs and the Bell
resource) and proves `compositeEffect_mem_effectSet`: the composite effect `T'`
is a genuine effect, from complete positivity, trace nonincrease and
`0 ≤ T ≤ 1` alone. It also proves the `α_n`-side estimate of lines 1029–1036: `payoff_compositeEffect_product`
(the payoff of `T'` on `α_{m+k}` is at least `(1 − 2^{−k u_ρ})` times the payoff of `T`
on `α_{m+k}` penalized by half the trace-norm distance between `Λ(α_m)` and `α_{m+k}`) and
`payoff_compositeEffect_product_gt_half` (strictly more than `1/2` when `T` is feasible at
error `1/4`, `Λ` moves `α_m` by at most `1/4` in trace norm and `2^{−k u_ρ} ≤ 1/8`). The
separable-side estimate of lines 1038–1049 is proved as
`resource_payoff_le_of_subSeparable` (for a subnormalized separable matrix `Y` of the
remaining pairs, the payoff of `Λ(Y ⊗ Φ_b)` is at most `2^b · Tr Y · testingValue`) and
`separableMax_compositeEffect_le` (on every separable input the payoff of `T'` is at most
`2^{−k u_ρ} · 2^budget · testingValue`). Lemma `sm:lem:gain` is proved in the form that carries
the local test as a hypothesis, `gain_of_localTest`: for a fixed score `S` on `ρ` and
`hL : ∀ k m, LocalTest a b ρ S k m`, the constants `u = scoreRate S` and `C₀ = max C_ρ 3`
satisfy `budget ≥ k·u − C₀·√n` for every protocol that turns `m` pairs and `budget` Bell
pairs into `n = m + k` pairs within trace-norm distance `1/4` of `ρ^{⊗n}`, with no cast. The concrete test and the discharge of the `hpiani` field are
not proved here. `LocalTestExamples` restates the effect theorem, the two payoff theorems, the
two separable-side theorems and the gain inequality, and checks a concrete
two-outcome score.

`Decoupling.Converse.SeparatingScore` constructs an explicit informationally
complete local POVM on a finite system: index `a ⊕ (a × a × Fin 4)`, effects
`(8|a|+1)⁻¹ |e_i + ω e_j⟩⟨e_i + ω e_j|` for `ω ∈ {1, −1, i, −i}`, with
completeness and the separating property proved; `exists_infoCompletePOVM`
transports it to a `Fin card`-indexed POVM. It defines the single-pair reading
`pairOneEquiv` and the outcome law `localLaw` of a product of two local
measurements, and proves `product_law_injective`: two states with the same
product law are equal. The separation step that turns this measurement into the
score of the local test is `exists_separatingMeasurement`: for a state `ρ` that is
not separable, the laws of the separable states of one pair, reindexed to `Prod a b`
by `pairOneEquiv`, form a compact convex set in the space of outcome laws; the law
of `ρ` is outside it (otherwise `product_law_injective` would make `ρ` separable),
a Hahn–Banach functional separates the two, and it is normalized to a score in
`[0,1]` with a positive gap. `SeparatingScoreExamples` restates the injectivity
theorem, the separating property, the completeness of the explicit POVM and the
separating measurement, and counts the effects of the explicit POVM on a qubit.

`Decoupling.Converse.LocalTestConstruction` (issue #21, task T10) builds the local
test as a genuine adaptive LOCC tree in the function model `FunPair a b n` of `n`
pairs: the wire calculus (`wireProd`, `embedFirst`, `testedWires`, `recordOp`,
`prefixOp`, `wireKraus` with the structural and completeness lemmas), the instrument
`wireInstrument` that measures the `k` tested wires and discards them, the instrument
`testFun` of the sequential local test and the two-node tree `localTestProtocolFun`.
`testFun_total_eq_localTestProtocolFun` identifies the total of the instrument with
the realization of the tree, `localTestProtocolFun_maxBellCost` proves that the tree
consumes no Bell pair, and `testFun_branch_eq_localTestBranchFun` with
`localTestProtocolFun_realization_eq_sum_branchFun` tie the tree to the instrument
branch by branch, as the composite effect postselects on the record. The bridge to
`SequentialTest`, Piani's conditional separability and `localTestOfScore` (task T11)
are not proved here. `LocalTestConstructionExamples` restates the structural lemmas
and the four tree lemmas verbatim and checks a concrete wire instance.

`Decoupling.Converse.Reweighting` (issue #22) formalizes Lemma
`sm:lem:reweight` ("changing the preparation probabilities"). For a finite
ensemble `α = ∑ p_z ρ_z`, nonnegative weights `W` with `∑ p_z W_z = 1`, the
reweighted state `β = ∑ p_z W_z ρ_z` and `V = ∑ p_z W_z²`, the theorem
`reweighting_inequality` proves
`‖R(β) − α‖₁² ≤ 2 V · sSup (extensionErrorSet R α)` for an arbitrary channel
`R`, where the right-hand side is the operational worst-case extension error
of Eq. `sm:eq:task`; `reweighting_inequality_tensorPower` and
`reweighting_inequality_protocolError` give the `n`-copy and `protocolError`
forms. The classical-record extension `ensembleRecordState` and
`extensionError_ensembleRecordState` prove
`∑ p_z ‖R(ρ_z) − α‖₁ ≤ ε_n(R; α)`, and Cauchy–Schwarz with `‖Δ_z‖₁ ≤ 2`
yields the bound. The one-bit refinement is proved as a per-channel existence
statement: `exists_oneBitExtension_error_ge` produces for every `R` a
block-diagonal `Bool`-extension `τ` (`IsBlockDiagonalBit`) with marginal `α`
whose error is at least `‖R(β) − α‖₁² / (2V)`; the bit is built from a
Hermitian contraction attaining the trace norm and the sign of
`z ↦ Tr(G(R(ρ_z) − α))`. `reweighting_inequality_oneBit` and
`oneBitExtension_sSup_le` show that the supremum may be restricted to one-bit
extensions (without claiming equality of the two suprema). `ReweightingExamples`
re-proves every exported theorem.

`Decoupling.LOCC.DistillableEntanglement` and `Decoupling.LOCC.FlaggedDistillation`
(issue #27) close the flagged entanglement-cost story. `distillChannel` and
`distillError` define the distillation error (full trace norm, deterministic
external Bell cap `0`, adaptive multi-round LOCC, no postselection, no
catalyst); `achievableDistillRate` and `distillableEntanglement` define `E_D`
as the supremum of achievable rates. `ReliabilityDistill` proves the general
inequality `distillableEntanglement_le_entanglementCost` via a finite
preparation and distillation error bound. The protocol
`flaggedDistillProtocol` is a genuine adaptive `MultiRoundLOCC` tree: the two
parties measure the local flags on every copy, compare outcomes classically,
and keep the first `q` Bell-support positions when the input Bell count
`J ≥ q`, discarding everything else. On a successful string the post-measurement
output is exactly the `q`-pair Bell resource
(`distillLeaf_kron_flagged_eq_bellResource`,
`distillBranchState_eq_target_of_le`); the tail event contributes error at most
`2 Pr(|Z| < q)` (`distillError_flaggedDistillProtocol_le`), and Chebyshev makes
it vanish, giving `achievableDistillRate_ofReal_flagged` and the unconditional
lower bound `distillableEntanglement_flaggedQutritState_ge :
ENNReal.ofReal p ≤ E_D(ω_p)`. Combining this with the preparation bound and
the general inequality gives `distillation_flaggedQutritState_eq`, namely
`E_D(ω_p) = E_C(ω_p) = p` for every `p ∈ [0,1]`, including endpoints.

`Decoupling.Converse.ForcedInsertion` (issue #23) formalizes the "shortage
hidden by a random permutation" computation of Eq. `sm:eq:forced`.
`exists_state_decomposition_of_support` writes a state `ρ` whose support
contains a product pure vector `ψ = ψA.prod ψB` as `ρ = w • χ + (1−w) • ω`
with `0 < w < 1` below the smallest positive eigenvalue (`BelowPositiveSpectrum`,
`InSupport`). `bernoulliEnsemble_averageState_eq_tensorPower` proves that the
Bernoulli product ensemble `ρ_z = ⊗_i ρ_{z_i}` averages to `ρ^{⊗n}`;
`subsetAverageState_eq_permutationAverageState` identifies the uniform average
over `k`-subsets with `χ` inserted and the uniform average over all
permutations of `α_{n−k} ⊗ χ^{⊗k}`; and `subsetAverageState_eq_forcedMixtureState`
proves `β_k = E[W ρ_z]` with `W(z) = E_S w^{−k} 1_{z_i = 1 ∀ i∈S}`.
`chiOnState_eq_conditionalMixture` and `condWeight_eq_indicator_mul` supply the
conditional-law step. The second-moment identities and bounds are
`forcedSecondMoment_eq_union`, `forcedSecondMoment_eq_inter` (`V = E_{S,T}
w^{−|S∩T|}`), `forcedSecondMoment_le_pow` (`≤ (1 + (w^{−1}−1) k/n)^k`),
`forced_pow_le_exp` and `forcedSecondMoment_le_exp` (`≤ exp((w^{−1}−1) k²/n)`).
`insertionShuffleProtocol` is an explicit adaptive `MultiRoundLOCC` tree (Alice
samples a uniform permutation via classical communication, both parties append
local halves of `χ` and permute) with `insertionShuffleProtocol_maxBellCost = 0`
and `insertionShuffleProtocol_realization_applyState_beta` showing its
realization maps `α_m` to `β_k` (up to the register equivalence
`tensorPowerProdEquiv`). `Decoupling.LOCC.MultiRoundLOCC.seq` provides
sequential composition of two adaptive trees with `seq_realization_map`,
`seq_realization_applyState`, `seq_maxBellCost_le` and `seq_withinBellBudget`.
`ForcedInsertionExamples` re-proves all 58 non-`@[simp]` exported theorems (the
four `@[simp]` equation lemmas `bitProb_true`, `bitProb_false`, `bitState_true`,
`bitState_false` are not restated).

### Weak-gate simulation (#17, #39–41)

`Decoupling.LOCC.GateSimulation` proves the elementary rotation-gate algebra for
Hermitian involutions, unitarity of finite gate products, the conversion of an
operator-norm approximation into a full Schatten-1 estimate on every finite
reference extension, zero-additional-Bell pure-state majorization followed by a
local phase, and exact preparation of a stock state from the supplied Bell
pairs. `Decoupling.LOCC.RotationGateExponential` additionally proves
`exp_involution` and `rotationGate_eq_exp`: for every `K²=1`, the matrix
exponential of `I x K` is exactly `cos x • 1 + I sin x • K`. The proof reindexes
the exponential series by parity, collapses the involution powers and identifies
the two scalar series with complex cosine and sine. This discharges the
closed-form/exponential connection, but not the Lie product formula or the
involution expansion. `GateSimulation`'s exported `simulation_by_LOCC` combines
these facts into the desired
budget/error form **only after being given two explicit hypotheses**: `hLie`
(the quantitative Lie product formula and involution expansion) and `hSim` (the
paper's adaptive sign-correction, overflow-control and Rényi-truncation
protocol). Both inputs are supplied in `GateSimulationComplete`.
`GateSimulationComplex` absorbs the phase of each nonzero coefficient
into Alice's unitary. The constant absorbs the integer rounding because
the stipulated error is less than one half.

The first #39 component is now proved unconditionally in
`Decoupling.LOCC.SignCorrectionStage`. `weakPairPreparation` constructs
`cos x |00⟩ + i sin x |11⟩` from a canonical Bell pair by adaptive LOCC with zero
Bell cost whenever `|x| ≤ 1/2`. The explicit two-round `oneSignStageProtocol`
has four Alice/Bob transcripts. `oneSignStageTranscriptMap_eq_stageInstrument_branch`,
`oneSignStageTranscriptMap_apply_stageKraus` and the two realization-map
theorems identify those actual protocol branches and their sum with the joint
instrument, rather than merely postulating a separate Kraus model. For every
finite reference, `stageBranch_action_with_reference` gives the exact signed
rotation `rotationGate (outcomeSign m n * x)` with coefficient `1/2`, each
outcome has probability `1/4`, and outcome parity has probability `1/2`.
`rotationGate_signCorrection_success` and `rotationGate_signCorrection_failure`
prove the exact angle-doubling update. The adaptive tree uses this update in the wrong-sign branch.

`Decoupling.LOCC.HighAngleBranch` proves the second #39 component: the exact
high-angle route. `highAngleProtocol` is the paper's two-Bell route as a finite
adaptive `MultiRoundLOCC` tree: Bob records the `B = ±1` eigenspace label
coherently in a qubit, teleports it to Alice, Alice applies `exp(± i x A)`
controlled on the label, teleports the label back, and Bob uncomputes it.
`highAngleProtocol_effectiveChannel` proves that
`effectiveChannel 2 (highAngleProtocol …)` — the tree's realization after
appending the two physical Bell pairs — is exactly the unitary channel
`X ↦ rotationGate x A B * X * (rotationGate x A B)ᴴ`, for every real `x` (in
particular for `1/2 < |x|`) and without any nonzeroness assumption on either
eigenspace of `B`; `highAngleProtocol_maxBellCost_le` bounds the tree's cost by
the two supplied pairs. The adaptive tree reserves these pairs separately.

`Decoupling.LOCC.GateSimulationLie` proves the quantitative Lie product formula
that `hLie` asks for once the Hamiltonian is in involution form. For
`K = ∑ᵢ cᵢ Aᵢ ⊗ Bᵢ` with Hermitian involution factors, `s = ∑ᵢ |cᵢ|` and
`0 < δ`, `exists_gateProduct_approx_exp` produces the gate list
`(List.replicate N round).flatten` with `N = max 1 ⌈s² eˢ / δ⌉₊` and `round`
the `m` gates of angle `cᵢ / N` in reversed index order, whose total absolute
angle is exactly `s` and whose product `P` satisfies
`(P − e^{iK})ᴴ (P − e^{iK}) ≤ δ² • 1`. The module proves every estimate it
uses: exponential-series remainder bounds in a unital C⋆-ring, the product
estimate `‖∏ exp xᵢ − exp(∑ xᵢ)‖ ≤ T² eᵀ` with `T = ∑ ‖xᵢ‖` and no smallness or
commutativity assumption, the telescoping estimate `‖S^N − E^N‖ ≤ N K^{N−1} ‖S − E‖`
for `‖S‖, ‖E‖ ≤ K`, and the bridge `‖M‖ ≤ r → MᴴM ≤ r² • 1` through the
C⋆-algebra structure of matrices. All norms are the L2 operator norm and the
order is the matrix Loewner order of `hLie`. `GateSimulationLieExamples` checks
the generic estimates, the main theorem verbatim, the empty instance `m = 0`,
and the concrete qubit instance `K = ½ (Z ⊗ Z)` at error `1/10`. With this
module the only remaining obligations of `hLie` are the involution expansion;
`hSim` is untouched.

`Decoupling.LOCC.GateSimulationInvolution` proves that remaining obligation.
For `H = ∑ⱼ aⱼ Uⱼ ⊗ Vⱼ` Hermitian with unitary factors,
`exists_involutionExpansion` produces `m`, `c`, `A`, `B` with Hermitian
involution factors, `H = ∑ᵢ cᵢ Aᵢ ⊗ Bᵢ` and `∑ᵢ |cᵢ| ≤ 2 ∑ⱼ |aⱼ|`. The proof
rewrites `H` with the Hermitian-part identity
`H = ∑ⱼ aⱼ (hermPart Uⱼ ⊗ hermPart Vⱼ − antiHermPart Uⱼ ⊗ antiHermPart Vⱼ)`,
observes that each local factor is a Hermitian contraction
(`unitary_hermPart_antiHermPart_contraction`), expands each contraction by the
spectral theorem as a product-weight convex combination of sign matrices with
total absolute coefficient at most `1`
(`exists_involutionExpansion_of_contraction`), and expands the Kronecker
products (`kronecker_involutionExpansion`). The local expansion has
`2 ^ Fintype.card s` terms; only its existence is claimed. The Kronecker factors
are never swapped. `GateSimulationInvolutionExamples` checks the building
blocks, the main theorem verbatim, the concrete contraction `K = ½·𝕀` on two
qubits and the one-term instance `H = ½ (𝕀 ⊗ 𝕀)`. Together with
`GateSimulationLie` this provides everything the `hLie` hypothesis of
`simulation_by_LOCC` asks for.

`Decoupling.LOCC.GateSimulationAssembly` combines the two. `exists_hLie_gates`
produces the `hLie` witness by instantiating the involution expansion and then
the product formula with `δ = ε / 6`, and `simulation_by_LOCC_of_hSim` is
`simulation_by_LOCC` with that witness supplied: its hypothesis `hSim` is
character-for-character the one of `simulation_by_LOCC`, and its conclusion is
the same, with `C = 3·C₁`, the full trace norm on every joint input with a
finite reference and a deterministic physical Bell cap. The proof of
`signCorrection_hSim` uses the identity protocol for the two small-budget
cases and the actual loop for the complementary range.
`WeakStock.exists_nielsen_stock` applies the sufficiency direction of
`nielsen_pureStateMajorization_iff` to the truncated resource. The physical
protocol in `SignCorrectionProtocol` uses this preparation.
`simulation_by_LOCC_unconditional` supplies both ingredients of the earlier
conditional result.
`GateSimulationAssemblyExamples` restates both theorems verbatim and checks the
`hLie` witness on the concrete instance `H = ½ (𝕀 ⊗ 𝕀)`, `ε = 1/4`.

`Decoupling.LOCC.SignCorrectionIdentity` proves the two small-angle cases of
`hSim`, in which the adaptive protocol is replaced by `Operational.identityProtocol`.
`gateProduct_re_ge_cos` is the arc bound: for a gate list with involution factors
and total angle `T ≤ π`, `2·cos T · 𝕀 ≤ G + Gᴴ`, proved by induction with the new
gate multiplying on the right. `traceNorm_conj_sub_le_four_sin_half` integrates it to
`‖τ − (𝕀 ⊗ G)τ(𝕀 ⊗ G)ᴴ‖₁ ≤ 4·sin(T/2)` on every joint state with a reference.
`identity_corner` is the numerical inequality `4·sin(T/2) ≤ δ` for `0 < δ < 2`,
`0 ≤ T` and `T + log₂(1/δ) < 1/32`. `exists_hSim_of_two_le` and
`exists_hSim_of_small_M` are the literal `hSim` body in the cases `δ ≥ 2` and
`0 < δ < 2`, `M < 1/32`, with the budget `⌈2500·M⌉₊`. The constants `C3` and `m0`
are declared in the module. `SignCorrectionIdentityExamples` restates the five
theorems verbatim and instantiates the arc bound on the empty gate list.

`Decoupling.LOCC.GateSimulationTree` (issues #39–#41, `hSim` task T0) collects the
tree combinators that the remaining tasks of the design build on. `MultiRoundLOCC.seq'`
is a public verbatim copy of the private sequential composition used by the high-angle
branch (same terminal leaf, so that the two are definitionally equal), with the
realization and Bell-cost lemmas; the unprimed `MultiRoundLOCC.seq` of
`Converse/ForcedInsertion` builds its terminal leaf with the two local channels in the
opposite order and is not definitionally equal to it. `withIdle` tensors a tree with idle
spectators and `reindex` transports it along equivalences; both keep the Bell cost, and
their realizations are computed through the layout equivalence `idleEquiv` and the
reindexed channels. `realization_map_kronecker` states that a tree commutes with an
untouched reference register, `traceNorm_channel_map_le'` that a channel between two
different systems is contractive for the full trace norm, and `appendBellResource_map`
is the Bell-resource append on arbitrary matrices. `inOf` inserts the two slot registers
used by the node lemmas, with two naturality lemmas under a relabelling of the slots.
The module proves four regression facts about `oneSignStageProtocol` internally.
`GateSimulationTreeExamples` restates the lemmas verbatim and evaluates the two layout
equivalences on concrete tuples.

`Decoupling.LOCC.SignCorrectionSlot` (issues #39–#41, `hSim` task T1) defines the
finite slot model and its normalized pure stock. A `SlotCfg` records a two-Bell
teleportation reserve, embedded weak-pair positions and their angles; `loc` and
`amp` give the corresponding local and product amplitudes. The module proves
normalization, consumption and angle-replacement recursions, and the exact split
of a product amplitude at a consumed slot. `withAngle_alive_sub` is the general
alive-count identity; the unchanged-count corollary `withAngle_alive` also
requires the old angle not to lie in the group being counted. Teleportation
removes exactly the two leading Bell factors and preserves all remaining slots.

`bellResource_two_eq` identifies the physical two-Bell resource after reindexing,
with amplitudes pairing Alice's and Bob's corresponding wires. The group
arithmetic includes `groupOf_spec` for `0 < |θ| ≤ 1`, positivity, doubling,
request-probability bounds and the zero case. The constants, deterministic
reservations, `hmax`, `stockList` and `findGroup` provide the resource accounting
used by later stages. `request_prob_le` exposes the brief-compatible named
hypothesis `hh`; `SignCorrectionSlotExamples` checks all 57 public names,
restates the load-bearing identities and includes a named-argument regression
call. The adaptive loop, overflow bookkeeping and Rényi truncation are not
claimed here.

### Local register and exact collective expectations (issue #11)

`Decoupling.Achievability.SphereMeasure` constructs the uniform probability
measure on the complex unit sphere of `End(H)` for the Hilbert–Schmidt norm and
proves its invariance under left and right multiplication by unitaries, under
conjugation, under the adjoint and under the entrywise action of every unitary
of `ℂ^{r²}`. `Decoupling.Achievability.SymmetricMoment` proves Eq. `sm:eq:sym`,
the `j`th moment of that sphere, by Schur's lemma on the symmetric sector.
`Decoupling.Achievability.TargetExpectations` then defines the register directly
on this sphere, avoiding the paper's compactness ambiguity in polar coordinates:
`Register r = L²(MatSphere r, sphereMeasure r)`, with representative
`regVec r n D(A) = √(symDim r n) Tr(AᴴD)ⁿ` and collective shift
`regShift r V u(A) = u(VᴴA)`. It proves the unit and multiplication laws and,
for Hermitian `D` and `0 < r`, the exact identity
`⟪regVec r n D, regShift r V (regVec r n D)⟫ = Tr(D²V)ⁿ`. The proof expands
trace powers into finite word sums, integrates them with
`integral_tensorPowerProjector_apply`, eliminates the symmetric projector using
permutation invariance of word products, and finishes with trace cyclicity.
`regVec_norm` gives unit norm whenever `Tr(D²)=1`, including the derivation of
positive dimension from that hypothesis. The representative function `regFun`,
its membership lemma `memLp_regFun` and the shift identity `coeFn_regShift_regVec`
are public, so that the polynomial model of the register can be stated against
the integrated register. The explicit `0 < r` premise of
`inner_regVec_regShift` excludes the genuine `r=n=0` counterexample caused by
the empty sphere and Lean's `0^0=1` convention.

### Concentration of the polar control modulo a scalar phase (issue #12)

`Decoupling.Achievability.ConcentrationModuloPhase` formalizes Lemma
`sm:lem:packet` (Eq. `sm:eq:packet`) on the integrated sphere register.
`phaseDistance X` is the operator-norm distance of a matrix to the scalar
unitaries, with the minimum attained on the compact unit circle
(`phaseDistance_attained`), and `opNorm_le_frobenius` compares it with the
Hilbert–Schmidt norm. `sphereControl` is an everywhere-defined polar maximizer
of `Re Tr(UᴴA)`: the limit of measurable finite-net approximants, so that
`measurable_sphereControl` gives Borel measurability and
`sphereControl_maximizes` gives exact maximization at every point, singular
matrices included. `packetMeasure n D` is the law `dπ = |f|² dγ` as a
`withDensity` measure with density `symDim r n • ‖Tr(AᴴD)‖^(2n)`, normalized by
`isProbabilityMeasure_packetMeasure` through the moment identity
`integral_overlap_moment`, and `packetPairMeasure n D control` is the
pushforward of that law under `A ↦ (x, xᴴA)`, whose first coordinate is the
control. Positive semidefiniteness of the second coordinate and the
normalization of the pushforward law are proved in `ConcentrationPolarPair` (see
below). The proof chain is the paper's:
`polar_phase_bound` (`p Δ(x)² ≤ 8 (1 − y)`), `pow_mul_exp_le_floor_pow`
(`y^n e^{n(1−y)/2} ≤ y^⌊n/2⌋`) and `symDim_div_floor_two_le`
(`D_n / D_⌊n/2⌋ ≤ 2^(r²−1)`). The exported
`concentration_modulo_phase_sphereControl` and
`concentration_modulo_phase_pair_sphereControl` state
`E_π exp(n p Δ(x)²/16) ≤ 2^(r²−1)` for every `r ≥ 1`, `n ≥ 1`, every `0 < p`
and every positive semidefinite `D` with `Tr(D²) = 1` and `√p • 1 ≤ D`, with no
hypothesis on the control. The premise makes `p` any positive lower bound on
the least eigenvalue of `D²`; `ConcentrationPolarPair` proves the admissibility of
the paper's `p_*`. The forms for an arbitrary supplied polar-maximizing control keep
their explicit `AEMeasurable` hypothesis. `ConcentrationModuloPhaseExamples`
checks the public interface, the ratios `D₁/D₀ = 4` and `D₂/D₁ = 5/2` against
`2³ = 8`, and the canonical theorems on the concrete instances
`r = D = p = n = 1` and `r = 2`, `D = diag(3/5, 4/5)`, `p = (3/5)²`, `n = 1`.

`Decoupling.Achievability.ConcentrationPolarPair` closes the interface points
left open by the review of the concentration module (issue #42).
`polar_phase_intermediate` exports the intermediate estimate
`p Δ(x)² ≤ 4 ‖A − zD‖₂²` under the hypotheses of `polar_phase_bound`, and
`polar_phase_bound_of_intermediate` re-derives `polar_phase_bound` from it.
`sphereControl_polarPair_posSemidef`, `sphereControl_polarPair_mul` and
`sphereControl_polarPair_eq_psdSqrt` prove that the second coordinate `Q = xᴴA`
of the canonical pair is positive semidefinite, that `A = xQ`, and that
`Q = psdSqrt (AᴴA)`; `isProbabilityMeasure_packetPairMeasure_sphereControl`
proves that the pushforward law is a probability measure. For the spectral
admissibility, `leastEigenvalue` is the infimum of the eigenvalues of a Hermitian
matrix, `leastEigenvalue_eq_sInf_rayleighQuotient` identifies it with the
infimum of the Rayleigh quotient, `smul_one_le_state_matrix` and
`sqrt_smul_one_le_psdSqrt_state_matrix` give `p_* • 1 ≤ ρ` and
`√p_* • 1 ≤ psdSqrt ρ` for a state with positive least eigenvalue, and
`concentration_modulo_phase_leastEigenvalue` is the concentration bound with
the exponent `p_*` for `D = psdSqrt ρ`. `ConcentrationPolarPairExamples`
restates the main theorems and checks the pushforward normalization and the
spectral step on concrete two-by-two instances.

`Decoupling.Achievability.HaarCap` constructs the normalized Haar measure on
the unit vectors of `ℂ^r`: `UnitVec r` is the unit sphere of
`EuclideanSpace ℂ (Fin r)`, `haarVec r` is the normalized `toSphere` measure,
`isProbabilityMeasure_haarVec` proves that it is a probability measure for
`0 < r`, and `measurePreserving_haarVec_unitary` proves its invariance under
every unitary. `haarVec_cap` proves the cap formula used in step A5: for `r ≥ 2`
and `0 ≤ b ≤ 1`, the set `1 − |v_r|² ≤ b` has measure `b^{r−1}`. The proof turns
the sphere measure of the cap into the Lebesgue measure of the cone over it
(`Measure.toSphere_apply'`), splits off the last coordinate, and uses the Haar
scaling of disks and of the remaining real dimensions; no Gaussian or Dirichlet
law is used. The module has Mathlib-only imports. `HaarCapExamples` restates the
three theorems and checks the concrete values at `b = 1/4` on `ℂ³` and at
`b = 0`.

`Decoupling.Achievability.PolarControl` (issues #13–#16, step A3) declares the
abstract polar control used by the remaining achievability steps: `PolarControl r`
carries a control `MatSphere r → unitaryGroup`, its Borel measurability, the
maximization of `polarObjective` at every point, and the almost-everywhere
equivariance `control (V⁻¹A) = V⁻¹ * control A` for every unitary `V`.
`sphereControl_polarControl` is the inhabitant for the canonical control of #12.
The two facts it rests on are proved here: `sphereMeasure_det_eq_zero` (the singular
matrices form a `sphereMeasure`-null set, from the nullity of the zero set of a
nonzero polynomial in the real and imaginary parts of the entries) and
`sphereControl_equiv_of_isUnit` (uniqueness of the polar factor on the invertible
locus, from `sphereControl_polarPair_eq_psdSqrt`). `PolarControlExamples` restates
the four theorems, the trivial-unitary instance and the fields of the inhabitant.

`Decoupling.Achievability.PolynomialModel` (issues #13–#16, step A3, task T2) models
the register functions of #11 by polynomials in the entries of the matrix: a
coefficient vector `c : PolyWord r n → ℂ` (a word of length `n` in the `r²` entries)
is sent by `polyToLp` to the `L²` function `A ↦ Σ_w c_w ∏_i A_{w_i}`, and `polySym`
is the symmetric subspace. `inner_polyToLp` is the Gram form with no integral in its
statement, `polyToLp_fPoly` identifies the polynomial of `D` with `regVec r n D`, and
`polyToLp_shiftMat` intertwines `shiftMat` with `regShift`. `cyclicPoly` is the span
of the shifts of the polynomial of `D`; it lies in `polySym` and is invariant under
`shiftMat`. The count calculus defines `letterOp` (with the column constraint),
`wordProj`, `bidegProj` and `countMat` and proves their identities. The module imports
neither `OccupiedRegister.lean` nor `Generator.lean` nor `WeightVectors.lean`.
`PolynomialModelExamples` restates the load-bearing theorems verbatim and checks two
concrete instances.

`Decoupling.Achievability.OccupiedRegister` (issues #13–#16, step A3, task T3) defines the
occupied register used by the cancellation step. `regMul` is multiplication by a bounded
measurable function on the `L²` register, with its norm bound and algebraic laws; `mulEntry`
is an entry of the `s`-fold tensor power of the polar control, measurable and bounded by
one. `regF r n D` is the occupied subspace `F`: it contains `regVec r n D`, lies in the
image of the symmetric polynomials, is finite-dimensional of dimension at most `symDim r n`,
and is invariant under the register shift; `polyToLp_symm` maps the cyclic polynomial span
onto `F` (a surjection, with no injectivity claim). `regE r n s D C` is the occupied
subspace `E`, with the index types `FIndex` and `EIndex` of bases; it is finite-dimensional
and invariant under the shift, which uses the almost-everywhere equivariance of the polar
control. `p_le_one_div_r` proves `p ≤ 1/r` from `D² − p𝕀 ⪰ 0` and `Tr(D²) = 1`. The bases,
`Wmat`, `shiftMatF/E` and `omegaMat` of task T4 are not in this module.
`OccupiedRegisterExamples` restates the load-bearing theorems verbatim and checks the index
type and the finite dimensionality.

The same module continues with the bases and the transport matrix. `bF` and `bE` are the
standard orthonormal bases of `F` and `E`, `fCoeff` the coordinates of `f`, and `shiftMatF`,
`shiftMatE` the matrices of the shift on `F` and on `E`: unitary, with their composition laws.
`Wmat` is the matrix of `W : F ⊗ H^{⊗s} → E ⊗ H^{⊗s}`, `W(u ⊗ e_β) = Σ_α ((x^{⊗s})_{αβ}·u) ⊗ e_α`.
It is an isometry (`Wmat_conjTranspose_mul_self`), so `dim F ≤ dim E`, and the definition of
`E` gives `dim E ≤ r^{2s} · dim F`; no equality of the two dimensions is asserted. `Wmat Wmatᴴ`
is the orthogonal projection onto the image of `Wmat`, and it is `1` exactly when
`dim E = dim F`. An operator on `E ⊗ H^{⊗s}` that intertwines with one on `F ⊗ H^{⊗s}`
agrees with `Wmat Y Wmatᴴ` on the image of `Wmat` (`Wmat_conjTranspose_compression`).
`PiE_mul_Wmat` is Eq. `sm:eq:intertwine`, `Π(V) W = W (L(V) ⊗ 𝕀)`, and `omegaMat` is
Ω = (W ⊗ 𝕀_R)(|f⟩⟨f| ⊗ ω)(Wᴴ ⊗ 𝕀_R) in the index order `((E × X^s) × R)`, with `omegaMat'`
its reindex to the order `E × (X^s × R)`. `OccupiedRegisterExamples` restates these theorems
verbatim and checks that the two bases are orthonormal.

`Decoupling.Achievability.Cancellation` proves Lemma `sm:lem:cancel`. The tested
identity `cancellation_test` compresses the reference test operator through the
rectangular isometry `Wmat`, uses `PiE_mul_Wmat`, `Wmatᴴ Wmat = 1`, rectangular
trace cyclicity and the exact collective expectation, and yields the factor
`Tr(D²V)^(s+h)`. `cancellation` recovers the matrix identity by extensionality
against every reference test operator; it does not use `Wmat Wmatᴴ = 1`,
surjectivity, or `dim E = dim F`. Its `V = 1` specialization is
`traceEXs_eq_omegaR`, with the normalization hypotheses retained.
`cancellation_sphereControl` specializes the same theorem to the canonical
`sphereControl_polarControl`.

The module also proves `traceB_eq_partialTraceA`, replacing the diagonal `L²`
kernel trace by the finite partial trace over `E`. The proof uses entrywise
scalar Bochner integrals, `L²` inner-product integrability, finite-sum/integral
interchange and the almost-everywhere representatives of the register
operations. For a non-product input it does not identify the rotated average
with the original state. `omegaMat_marginal_sites` then identifies the retained
marginal with the packet-measure average of `(U D² Uᴴ)^{⊗s}` for every input with
the stated tensor-power marginal, using the pointwise rotated-state marginal and
the packet `withDensity` identity. The phase actions `z^n` on `F` and `z^h` on
`E`, the general-amplitude support statement `rotVec_mem_regE`, and the
measurability/norm and unitary-partial-trace helpers are proved as well.
`CancellationExamples` restates all twelve public theorems verbatim.

`ThresholdGeneral` proves the threshold corollary under entanglement and
product-vector support, combining the proved lower and upper bounds.
`Decoupling.Converse.Threshold` (issue #24) assembles the converse chain of
Theorem `th:threshold` and Corollary `cor:threshold` **conditional on four
explicit named hypotheses** (no `axiom` is introduced): `CentreHypothesis ρ`
(the centre-of-mass bound of Lemma `sm:lem:centre`: `thresholdTestingExponent ρ
j (1/2) − thresholdTestingExponent ρ j (1/4) ≤ C √j`, where
`thresholdTestingExponent ρ j ε` is the supremum over feasible effects of
`−log₂ thresholdSeparableMax j T`, i.e. the paper's `−log₂ min_T max_τ Tr(τT)`),
`GainHypothesis ρ` (`ThresholdIsEntangled ρ ∧ ∃ u C₀ > 0, GainHypothesisCore ρ u
C₀`, the core inequality being Lemma `sm:lem:gain` over adaptive multi-round
LOCC protocols), `BudgetUpperHypothesis ρ` (Eq. `eq:budget-upper`:
`e_n(b;ρ) ≤ C' 2^{−c' b²/n}`) and `LinearZeroErrorBudgetHypothesis ρ`
(`e_n(K n; ρ) = 0` for all `n ≥ 1`); the main lower-bound theorems also take
the separate premise `hprod : ThresholdSupportContainsProductVector ρ` (a
product vector in `supp ρ`). Writing `thresholdTestingExponent`,
`thresholdSeparableMax`, `thresholdFeasibleEffects`, `thresholdSeparableSet`,
`thresholdEffectSet` for the variational ingredients and
`thresholdEffectiveChannel`, `thresholdOneBitProtocolError` for the reweighted
effective channel and the one-bit tested protocol error, the module proves:
`threshold_lower_bound` (Eq. `eq:lower`: for entangled `ρ` whose support
contains a product vector, `∃ C δ > 0, ∃ n₀, ∀ n ≥ n₀, ∀ b ≤ δ n,
2^{−(C(1+b²/n))} ≤ e_n(b;ρ)`);
`threshold_bounded_subsequence_lower_bound` (the bounded-subsequence argument of
lines 1130–1132: any sequence with `b n ≤ M √n` keeps the error at least `ε(M) >
0`); `threshold_budget_div_sqrt_atTop_of_tendsto_zero` (if `e_n(b_n;ρ) → 0`
then `b_n/√n → ∞`); `threshold_match` (Eq. `eq:match`: two-sided
`2^{−A b²/n} ≤ e_n(b;ρ) ≤ 2^{−a b²/n}` for `B √n ≤ b ≤ δ n`);
`threshold_tendsto_zero_of_budget_div_sqrt_atTop` (sufficiency, from
`BudgetUpperHypothesis`); `threshold_tendsto_error_zero_iff` (Eq. `eq:threshold`:
`e_n(b_n;ρ) → 0 ⟺ b_n/√n → ∞` for arbitrary integer budgets `b_n`);
the least-budget characterization `thresholdMinBudget_le_of_error_le` and
`le_thresholdMinBudget_of_forall`; `threshold_minBudget_theta` (Eq. `eq:moderate`:
for `0 < ε_n → 0`, `c₁ min{n, √(n log₂(1/ε_n))} ≤ thresholdMinBudget ρ n (ε n) ≤
c₂ min{n, √(n log₂(1/ε_n))}`); and `threshold_oneBit_protocol_lower_bound`,
the per-protocol one-bit remark of line 179 using `Reweighting`'s one-bit
refinement. `threshold_k_bounds` records the integer choice `thresholdK u C₀ n b
= ⌈(b + (C₀+1)√n)/u⌉`. `ThresholdExamples` re-proves all 12 exported theorems
by `exact` (with the named hypotheses as arguments), adds small concrete
arithmetic instances of `thresholdK`, and prints axiom dependencies. `ThresholdSmoothing` instantiates B1 via `additionalCopies` and B2 via
`fixedTolerances_of_gl`. `ThresholdConverse` supplies the smoothing estimate to both.

`Decoupling.LOCC.ConversionRates`, `ConversionColumns` and `ConversionRepair`
(issue #30, operational interfaces) formalize the operational layer of Supplement S10.
`ConversionRates` defines the joint and marginal output errors (`jointError`,
`marginalError`), the four conversion rates `conversionRate` ($R$),
`conversionRateMarginal` ($R_m$), `conversionRateCatalytic` ($R_c$),
`conversionRateCatalyticMarginal` ($R_{mc}$) as suprema of achievable
`liminf q/m` over adaptive multi-round LOCC protocols (catalysts returned
exactly in their marginal, Eq. `sm:eq:return`), and the marginal preparation
cost `marginalPreparationCost` ($C_m$); it proves `marginalError_le_jointError`
($R\le R_m$), `conversionRate_le_conversionRateMarginal`,
`conversionRateCatalytic_le_conversionRateCatalyticMarginal` ($R_c\le R_{mc}$)
and `marginalPreparationCost_le_entanglementCost` ($C_m\le E_{\mathrm C}$).
`ConversionColumns` constructs `MultiRoundLOCC.liftSpectator` and proves
`liftSpectator_realization_map`, yielding `conversionRate_le_conversionRateCatalytic`
and `conversionRates_eq_of_main_inequalities`. `ConversionRepair` records
Schmitt–Sutter Lemma 2.1 as the explicit hypothesis `SchmittSutterLemma21`,
proves `repairBlockSize_ratio_tendsto_zero` for $a_M=\lceil M^{2/3}\rceil$,
the cost remainders `repair_cost_remainder`, `repair_cost_rem_ceiling`, and the
error propagation `repair_error_bound_of_channels`,
`repair_error_eventually_le`. The conditional reductions
`conversionRates_eq_of_main_inequalities` (given $R_m\le R$ and
$R_{mc}\le R_m$) and
`marginalPreparationCost_eq_entanglementCost_of_reciprocal` (given the
reciprocal identifications) separate rate arithmetic from the protocols. `ConversionRatesExamples` proves
`convertRateArithmetic` and small-`q` regressions (14 examples).

The follow-up work adds: `distillableEntanglement_phi2_ge_one` /
`distillableEntanglement_phi2_pos` ($E_D(\Phi_2) \ge 1$);
`extensionError_protocolEffectiveChannel_le` and `eqFree_extensionError_le`
(Eq. `eq:free` from `ProductOptimality.eqFree` applied to any reference
extension); the channel telescope `conversionTelescope_error` and the column/rest
decomposition (`rowColumnBipartiteEquiv`, `replaceColumnState`,
`columnState_replaceColumnState`); and, in `ConversionRepair`,
`smLemRepairStatement_of_schmittSutter`, which derives `SmLemRepairStatement`
from `SchmittSutterLemma21` at the channel level with the `a_M = ⌈M^{2/3}⌉`
copies appended and the cost `repairTeleportationCost`. The physical
realizations in `MixedRepair` also account for the exact Bell resources
used by the appended copies. `MixedUniversal` proves the four-way equality
for distillable sources and positive definite targets. The marginal cost
equality for these targets does not require a source. For separable targets,
`MixedSmallRates` gives infinite conversion rates from any source. For general
targets, the small-distance condition `SchmittSutterNear` remains sufficient.
`MixedEnvelope` proves that marginal cost equals the neighborhood liminf
of joint cost for every state. [CostGeneral](COST.md) proves continuity
and equality of costs for all targets. `CostReciprocalReversible` proves
four-way equality for reversible distillable sources and arbitrary targets.
The [direct repair proof](ORACLE.md) yields `schmittSutterNear_general`
and `mixedConversion_general`. [Collective measurement](COST.md#the-iid-readout-theorem)
yields `groverIIDReadout` and `mixedConversion_via_readout`. Both conversion
theorems require positive distillable entanglement of the source. Neither
takes a repair or readout premise. The worst-case sparse readout interface
is separate from these results.

`Decoupling.LOCC.ProductGeneral` (issue #29) proves Corollary `cor:po`.
`entanglementCost_productOptimality_general` proves
`E_C(ω_XY) ≥ E_C(ω_X ⊗ ω_Y)` across the cut `A₁A₂ : B₁B₂`. The proof
applies `eqFree_general` to the first marginal and uses the cut
rearrangement equivalences, preparation above the infimum rate and
`h = ⌈n^{2/3}⌉`. The product itself realizes the minimum at fixed marginals.

`Decoupling.Entanglement.Icosahedral` (issue #31) formalizes Proposition
`sm:prop:ico` unconditionally. The six axes `a_i` and their Galois conjugates
`b_i` over `ℚ(√5)` satisfy `⟨a_i\|a_j⟩⟨b_i\|b_j⟩ = −1/5` and
`\|⟨a_i\|a_j⟩\|² = \|⟨b_i\|b_j⟩\|² = 1/5` for `i ≠ j` (`innerA_mul_innerB`,
`innerA_sq`, `innerB_sq`); the product Gram matrix is `(6I − J)/5`
(`prodGram_eq_formula`, `prodGram_rank`). `icoQ = (5/6) Σ_i A_i ⊗ B_i` and
`icoP = I − icoQ` are orthogonal projections of ranks 5 and 4
(`icoQ_isProj`, `icoP_isProj`, `rank_icoQ`, `rank_icoP`), fixed by partial
transposition (`partialTransposeB_icoQ`, `partialTransposeB_icoP`), so every
`σ_p` (`p ∈ [0,1]`) is PPT (`ico_isPPT_sigma`). The 60 icosahedral rotations
are given by explicit 3×3 matrices `2 U_g` over `ℤ[φ]` verified by kernel
computation (the rotations `U_g` themselves have entries in `½ℤ[φ] ⊂ ℚ(√5)`):
closed
under multiplication and inverses, acting on the six axes up to signs, with
order counts 1, 15, 20, 24 and traces of `W_g = U_g ⊗ V_g` equal to 9, 1, 0, −1
(`icoOrder_counts`, `trace_icoW_eq_int`, `icoTraceW_counts`); the Galois
automorphism `φ ↦ 1 − φ` produces `V_g` (`icoVc_eq_automorphism`). The average
over `W_g` equals the twirl `Tr(PX) P/4 + Tr(QX) Q/5` (`icoTwirlLin_eq_twirl`,
rank 2) and is implemented by an adaptive multi-round LOCC tree with shared
randomness and deterministic Bell cap 0 (`icoTwirl_implemented_by_LOCC`).
Every separable state has `P`-weight ≤ 8/9 (`separable_P_weight_le`), both
`σ_0` and `σ_{8/9}` are separable (`sigmaZero_separable`,
`sigma89_separable`, using the `1/45` overlap `squared_overlap_1_45`), and
consequently `isSeparable_sigma_iff : QIT.IsSeparable (σ_p) ↔ p ≤ 8/9` for all
`p ∈ [0,1]`. The optional remark on `ρ_t` and bound entanglement is not
formalized.

`Decoupling.LOCC.SchmidtNumber`, `Decoupling.LOCC.ExactReplacement` and
`Decoupling.LOCC.ExactReplacementBlock` prove Proposition `sm:prop:exact` (#28). `SchmidtNumber` defines `schmidtNumber σ` as the
least `D` with `σ.matrix ∈ SchmidtClass D` (`schmidtNumber_spec`,
`schmidtNumber_le_iff`), positive for states (`schmidtNumber_pos`,
`one_le_schmidtNumber`), and identifies it with the paper's pure-state
decomposition definition (`schmidtClass_iff_pureDecomposition`). It proves
general rank/factorization facts (`schmidtRank_le_card_left/right`,
`schmidtRank_eq_rank`, `exists_schmidt_factorization`,
`schmidtRank_tensorAmplitude_le`), submultiplicativity
`schmidtNumber_bipartiteProd_le`, LOCC monotonicity
`schmidtNumber_realization_applyState_le`, and the Bell-pair bound
`schmidtNumber_bipartiteProd_bellResource_le`. `ExactReplacement` proves:
`effectiveChannel_map_eq_trace_smul_of_protocolError_eq_zero` (zero error forces
`L ↦ Tr(L) • ρ` for every `L` supported on `supp ρ`, with `supportedOn ρ L`
meaning `∃ X, L = √ρ X √ρ`); the lower bound
`schmidtNumber_tensorPowerBipartite_le_two_pow_of_protocolError_eq_zero`
(`SN(ρ^⊗n) ≤ 2^b` when `supp ρ` contains a nonzero product vector); and the
compressed-teleportation achievability
`exists_compressedTeleportationProtocol` (for every `σ` with `SN σ ≤ 2^b`, an
exact zero-error adaptive LOCC protocol with budget `b`, giving
`operationalError_eq_zero_of_schmidtNumber_le_two_pow`), built from a pure-state
decomposition, orthonormal Schmidt decompositions, an explicit Kraus decoding
channel with orthogonal-complement disposal and the existing teleportation
preparation tree. Finally `ceilLog2` and the least zero-error budget
`exactBellBudget` satisfy
`exactBellBudget_eq_ceilLog2_schmidtNumber` when a product vector lies in
`supp ρ`. Block repetition gives `b_n^exact ≥ n E_C(ρ)`. The fixed-`n` gap follows from `exists_weighted_iidOperationalError_lower` under the same support assumption. `ExactReplacementExamples` checks `SN = 1` for product pure states
and `SN = 2` for the two-qubit maximally entangled state.

## Scope boundary

This certifies the **finite variational expression and its explicit greedy
maximizer, tail bounds, exact square-root zero-error threshold, Gaussian limit
in standard-normal-CDF form, and the general operational multi-round
LOCC/purification semantics with basic error bounds, exact physical Bell-budget
monotonicity, exact local pre/postprocessing
closure, exact-replacer criteria, zero-resource preparation of product states,
the physical-resource identification and spectator lift for exact teleportation,
and same-budget exact preparation of states whose Bob register is the supplied
qubit tensor power, together with the physical flagged qutrit state and its exact
local-measurement outcome law, its complete IID string-outcome law, and its exact
binomial Bell-count law, together with the exact Schmidt-rank/maximally-entangled
overlap formula and its rank/dimension upper bound, the preservation of Schmidt
classes under every adaptive multi-round LOCC realization, the pure
flagged-string decomposition of the flagged source, the block-diagonal
trace-norm calculus with its classical-register lower bound and exact block
formula, and the flag-string purification of the flagged source with its
unconditional flag-conditional lower bound and the exact error formula under the
off-diagonal-vanishing hypothesis, together with the exact diagonal-indicator
Schmidt-rank formula, the Schmidt-class bound for every flagged input with its
physical Bell resource, the orthonormal-ray reflection test, the flagged-ray
overlap bounds with the operator-level gain `min {1, 2^(j+b-k)}`, and the
operational converse `flaggedError n p b ≤ iidOperationalError n b
(flaggedQutritState p)` for arbitrary adaptive multi-round LOCC, and the
achievability protocol with the resulting exact equality
`iidOperationalError n b (flaggedQutritState p) = flaggedError n p b` and its
operational asymptotic consequences**. It also certifies the **shifted-budget
asymptotic lemmas** (`Decoupling.Probability.ShiftedBudgets`) and the
**operational reliability-rate semantics** (`Decoupling.LOCC.Reliability`:
`errTerm`, `errExponent`, `ReliabilityAdmissible`, `reliabilityRate`,
monotonicity in `γ`, invariance under eventually equal schedules, and the
proved equivalence `protocolReliabilityRate_eq_reliabilityRate` with the
protocol-sequence formulation). It also certifies the **operational
entanglement-cost semantics** (`Decoupling.LOCC.EntanglementCost`: the
reference-free worst-case preparation error `preparationError`, its protocol
infimum `operationalPreparationError`, and the asymptotic `entanglementCost`
with `⊤` as the empty infimum) and the **flagged-state upper bound**
`entanglementCost_flaggedQutritState_le : E_C(ω_p) ≤ p`, with exact endpoint
`entanglementCost_flaggedQutritState_zero : E_C(ω_0) = 0` and
`entanglementCost_flaggedQutritState_one_le : E_C(ω_1) ≤ 1`
(`FlaggedPreparation`, `FlaggedEntanglementCost`). It also certifies the
**prescribed-component AEP lemma**
(`Decoupling.Information.exists_prescribedComponent_sequence`: subnormalized
`0 ≤ T_n ≤ 2^(n·a) ρ^⊗n` with `‖T_n − ξ^⊗n‖₁ → 0` for every `a > D(ξ‖ρ)`,
in base-two units). For the flagged
state, the operational LOCC optimum equals the variational expression, and its
finite and asymptotic statements are statements about the operational error.
For entangled states with a product vector in the support,
`threshold_operational_converse` and `threshold_oneBit_converse` prove the
lower bound and `threshold_necessary` proves necessary budget growth.
`eqFree_general` proves finite-length achievability. `ThresholdGeneral`
gives the two-sided exponents, budget threshold and minimum-budget result.
The operational reliability lower bound and saturation criterion are proved.
The positive-exponent liminf bound applies to each admissible sequence.
`reliabilityMinimum_general` proves attainment for every nonnegative radius.
Collective IID readout and conversion to arbitrary targets are proved.
For the flagged state, the moderate- and large-deviation limits under the paper's
original budget hypotheses, the operational inverse-budget formula and both
balanced curves are proved, as described above.

No delivered proof module contains `sorry`, `admit`, `native_decide`, or a new
axiom declaration. `Decoupling/Audit.lean` prints the kernel axiom dependencies
of every main result.
