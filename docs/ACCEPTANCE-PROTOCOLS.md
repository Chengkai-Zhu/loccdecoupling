# Protocol acceptance evidence

[Verification record](VERIFICATION.md) · [Proof roadmap](../README.md#proof-roadmap)

The four results below use the manuscript labels in `decoupling.tex`. All
systems are finite-dimensional. [Operational](../Decoupling/LOCC/Operational.lean)
defines the Bell supply by the input registers of a
[`MultiRoundLOCC` tree](../Decoupling/LOCC/Core.lean).
`protocolError_eq_sSup_extensionErrorSet` identifies the full trace-norm
error on a canonical purification with the supremum over extensions.
`iidOperationalError` takes the infimum over those trees. A zero branch
label does not remove any Bell registers.

## #18 · Finite control

* **Items 1–4, `sm:lem:finite`.** [FiniteSampling](../Decoupling/Achievability/FiniteSampling.lean)
  uses the combined list of bases of the input and occupied spaces. It
  matches the full Gram matrix, including cross terms, so a separate
  orthonormal basis for their sum is unnecessary.
  [`exists_finite_quadrature`](../Decoupling/Achievability/FiniteQuadrature.lean)
  gives positive weights summing to one on a compact set. In
  [`exists_finiteControl`](../Decoupling/Achievability/FiniteControl.lean)
  both isometries use those same samples. The normalized packet satisfies
  $\sum_l |g_l|^2\exp(np_*\Delta(x_l)^2/16)\le 2^{r^2-1}$, where
  $r$ is the support dimension and $d=r^2$ in the lemma.
* **Items 5–7, `sm:eq:finite`.** `FiniteControl.intertwine` is a matrix
  equality for the coherent block-diagonal gate.
  [`finiteDecoder_agreement`](../Decoupling/Representation/FiniteDecoder.lean)
  gives exact decoded and shuffled outputs for every input with reference.
  The decoder is a channel on the entire sampled space. Its contraction
  uses a fallback on the full complement, including leakage after simulation.
  [`exists_finiteDecoder_post`](../Decoupling/Representation/ShuffleDecoder.lean)
  realizes it with a physical Bell supply.
* **Regression.** [FiniteControlExamples](../Decoupling/Achievability/FiniteControlExamples.lean)
  checks $r=n=2$, $s=1$, $D=I/\sqrt2$, $p_*=1/2$, both isometries,
  gate evaluation, moment bound $8$ and reference agreement.
  [FiniteDecoderExamples](../Decoupling/Representation/FiniteDecoderExamples.lean)
  also checks the all-failure channel.

## #19 · Universal decoupling

* **Items 1–4, `th:universal`.** [`eqFree_general`](../Decoupling/Achievability/Universal.lean)
  proves [`eqFree`](../Decoupling/LOCC/ProductOptimality.lean) for every
  state. The integer $K$ and positive $C,c$ precede $n,h$. For
  $1\le h\le n$ one tree with $Kh$ physical Bell pairs works for every
  extension. [`eqFree_general_budget`](../Decoupling/Achievability/UniversalBudget.lean)
  gives the physical input, `P.maxBellCost ≤ K*h`, the operational bound and
  all reference errors for that same tree. It preserves the effective channel
  when resetting cost annotations. Support reduction permits singular states and repeated
  eigenvalues. [`identity_error_pure`](../Decoupling/Achievability/ExactCases.lean)
  and [`exact_protocol_at_endpoint`](../Decoupling/Achievability/UniversalExtension.lean)
  cover the pure and $h=n$ cases. The latter uses compressed teleportation
  at the smaller local dimension. `eqFree_swap` verifies laboratory symmetry.
* **Items 5–7, `sm:eq:cut` and `sm:eq:hctl`.**
  [`cutMass_le`](../Decoupling/Achievability/FiniteCut.lean) gives the
  exponent $-p_*h^2/(16n)$ and [`decoded_cut_error`](../Decoupling/Achievability/FiniteCutError.lean)
  bounds the trace error by $4\sqrt{p_{\rm cut}}$.
  [`cut_action`](../Decoupling/Achievability/ControlAction.lean) implements
  Alice's local phases and extends principal generators by zero. The
  [unitary expansion](../Decoupling/Achievability/ControlExpansion.lean)
  bounds the coefficient sum by $8|A|^2|B|^2s\pi h/(2n)$, independent of
  the number of labels. [`finiteControl_protocol`](../Decoupling/Achievability/Assembly.lean)
  composes the physical preprocessor, simulator and decoder.
* **Resource accounting.** [`decoderWiring_exists`](../Decoupling/Achievability/UniversalReduction.lean)
  reserves $h\lceil\log_2 |B|\rceil$ pairs separately from simulation,
  matching manuscript line 914.
  [ShuffleTransfer](../Decoupling/Representation/ShuffleTransfer.lean)
  uses a classical Boolean outcome. On success Alice teleports only
  the missing sites. On failure both laboratories discard their inputs
  and prepare their parts of the fallback. The final shuffle is free.
* **Items 8–9, `sm:eq:power` and `eq:budget-upper`.**
  [`finiteControl_power` and `finite_power_rate`](../Decoupling/Achievability/UniversalPower.lean)
  retain $2q+4\sqrt{p_{\rm cut}}+2^{-h-1}$, using $e^{-2h}\le 2^{-h-1}$.
  The main proof uses the tighter simulation tolerance directly and can
  use the identity tree when $h^2\le n$.
  [`budgetUpper_of_eqFree`](../Decoupling/Converse/BudgetUpper.lean)
  handles floor rounding, the small-budget bound $2$ and exact linear
  preparation. [UniversalExamples](../Decoupling/Achievability/UniversalExamples.lean)
  checks a single tree for arbitrary references and the operational
  infimum, zero-cost pure inputs, $h=n=2$ and the $1/8$ allowance at
  $(n,h)=(3,2)$.

## #24 · Converse and threshold

* **Items 1–4, `th:threshold`.** The hypotheses are entanglement and a product
  vector in the support. [ThresholdConverse](../Decoupling/Converse/ThresholdConverse.lean)
  discharges the testing and gain estimates using
  [`iidSmoothingEstimate`](../Decoupling/Converse/IIDBlurring.lean) and
  [`minimaxIdentification`](../Decoupling/Converse/Minimax.lean).
  In [Threshold](../Decoupling/Converse/Threshold.lean), `threshold_k_bounds`
  controls the rounded insertion size uniformly. Composing the
  [insertion and shuffle](../Decoupling/Converse/ForcedInsertion.lean)
  with the tested tree contradicts gain at error $1/4$.
  [Reweighting](../Decoupling/Converse/Reweighting.lean) and
  `forcedSecondMoment_le_exp` give the factor
  $\exp[-(w^{-1}-1)k^2/n]/32$. The infimum step uses
  `le_operationalError`. In `threshold_operational_converse`,
  $C,\delta,n_0$ precede **all** $n\ge n_0$ and $b\le\delta n$.
* **Items 5–9, `cor:threshold`.** `threshold_bounded_subsequence_lower_bound`
  gives necessity. [ThresholdGeneral](../Decoupling/Converse/ThresholdGeneral.lean)
  supplies `budgetUpper_general` from #19, `threshold_match_general`,
  `threshold_iff_general` for arbitrary integer schedules and
  `threshold_minBudget_isTheta_general` in the joint limit
  $n\to\infty$, $\varepsilon\downarrow0$. The infimum
  `thresholdMinBudget` ranges over feasible integer budgets. Its bounds
  include exact linear preparation and budgets above $\delta n$.
  `threshold_oneBit_converse` places the one-bit test inside the
  quantifier over protocols.
* **Regression.** [ThresholdExamples](../Decoupling/Converse/ThresholdExamples.lean)
  checks the component statements and rounding.
  [ThresholdGeneralExamples](../Decoupling/Converse/ThresholdGeneralExamples.lean)
  checks the assembled statements.

## #30 · Mixed targets and marginal cost

* **Items 1–2.** [ConversionRates](../Decoupling/LOCC/ConversionRates.lean)
  defines both errors, the four rates and marginal preparation cost.
  [`conversionRates_eq_liminf`](../Decoupling/LOCC/ConversionLiminf.lean)
  proves equality with the four suprema of $\liminf q/m$ for $m\to\infty$,
  including infinite suprema. Partial trace and the
  [trivial catalyst](../Decoupling/LOCC/ConversionColumns.lean)
  give $R\le R_m$ and $R\le R_c\le R_{mc}$.
* **Items 3–4, `sm:lem:columns` and `sm:lem:repair`.**
  [`conversionColumns_of_eqFree`](../Decoupling/LOCC/ConversionColumnProtocol.lean)
  recursively separates one column and leaves the separated marginal
  idle. The telescope charges $(q-1)Kh$ pairs and $(q-1)$ errors.
  [`exists_mixedRepair_finite`](../Decoupling/LOCC/MixedRepair.lean)
  charges $k_M+(2\lceil M^{2/3}\rceil+1)\lceil\log_2 d\rceil$.
  [`schmittSutterNear_general`](../Decoupling/LOCC/RepairOracleGeneral.lean)
  proves the needed fixed-length conversion for all targets.
  [`mixedRepair_modulus`](../Decoupling/LOCC/ConversionUniform.lean)
  chooses one slope function with $\kappa(0)=0$ and $\kappa(\delta)\to0$.
  For fixed nominal input and target, the remainder in `MixedRepair`
  is independent of the actual input.
* **Items 5–6, `sm:thm:convert`.** `conversionSymmetrize_mean` gives
  $\mu=q^{-1}\sum_i\tau_{X_i}$ and $\delta\le\varepsilon_m/2$.
  [`conversionColumnFamily`](../Decoupling/LOCC/ConversionColumnFamily.lean)
  fixes the marginal block before sending $N\to\infty$.
  [`distillLength`](../Decoupling/LOCC/ConversionSchedule.lean)
  includes $\lceil\sqrt N\rceil$. [`MixedRepair.achievable`](../Decoupling/LOCC/MixedRepairSchedule.lean)
  gives every positive rate below $q/(m+q\kappa/d_0)$ for $0<d_0<E_D$.
  [Catalyst reuse](../Decoupling/LOCC/ConversionCatalystReuse.lean)
  allows growing dimensions and correlated outputs, requires independent
  input and exact return of the catalyst marginal at every length, and
  charges the initial approximation once. `mixedConversion_general`
  assumes only $E_D(\rho)>0$.
* **Items 7–8, `sm:cor:cm`.** `distillableEntanglement_phi2_pos`,
  [`reciprocalRateIdentifications`](../Decoupling/LOCC/CostReciprocal.lean),
  [`marginalPreparationCost_eq_entanglementCost`](../Decoupling/LOCC/CostGeneral.lean)
  and `catalyticPreparation_reciprocals` give the same cost with either
  error criterion and exact marginal catalyst return. The extended
  nonnegative reals implement $1/\infty=0$.
  [ConversionRatesExamples](../Decoupling/LOCC/ConversionRatesExamples.lean)
  checks the two-pair hybrid and rate arithmetic.
  [ConversionUniformExamples](../Decoupling/LOCC/ConversionUniformExamples.lean)
  checks correlated inputs, both repair formulations, the two extreme
  liminf rates and the zero-cost endpoint.

The linked regression files and [central audit](../Decoupling/Audit.lean) check kernel dependencies.
