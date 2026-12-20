# Decoupling proof guide

[Results](../README.md#main-results) · [Verification record](VERIFICATION.md) · [Module reference](CERTIFIED.md)

## Four proof routes

| Route | Lean conclusion | Main ingredients |
|---|---|---|
| Achievability | [`eqFree_general_budget`](../Decoupling/Achievability/UniversalBudget.lean) | Spectral support, coherent control, [decoding and detection](ACCEPTANCE-REPRESENTATION.md) |
| Gate simulation | [`simulation_by_LOCC_complex`](../Decoupling/LOCC/GateSimulationComplex.lean) | [Adaptive correction and stock preparation](ACCEPTANCE-SIMULATION.md) |
| Converse | [`threshold_iff_general`](../Decoupling/Converse/ThresholdGeneral.lean) | Testing, [one-bit lower bound and budget inversion](ACCEPTANCE-PROTOCOLS.md) |
| Applications | [`mixedConversion_general`](../Decoupling/LOCC/RepairOracleGeneral.lean) and [`reliabilityMinimum_general`](../Decoupling/LOCC/CostGeneral.lean) | [Columns and repair](ORACLE.md), [cost continuity](COST.md), [reliability](RELIABILITY.md) |

## General achievability

[Universal](../Decoupling/Achievability/Universal.lean) proves
`eqFree_general ρ` without a representation, continuity or protocol hypothesis.
The constants may depend on the fixed state. They are chosen before both
lengths. For each pair of lengths, the protocol is independent of the reference
and the extension.

1. `support_reduction` selects the positive spectral support of a single copy.
   The rank-one case uses `eqFree_pure`. For rank $r\ge 2$ let $E$ embed the
   support, $\sigma$ be the compressed state, $D=\sqrt\sigma$ and
   $p=\lambda_{\min}(\sigma)>0$. Choose a polar control for this state before
   choosing the lengths.
2. For $n=s+h$, only $s,h\ge1$ and $s+h<h^2$ need a failure estimate.
   `exists_finiteInput` traces out the last $h$ sites and attaches the
   finite packet locally. `exists_finiteControl` matches both Gram matrices
   and the exponential moment. `cut_action` applies the retained rotations
   on the embedded subspace together with their local phases. The sum of
   absolute simulation coefficients is at most
   $4\pi |A|^2 |B|^2 h$, independently of the number of labels.
3. `maximalDecoder` uses a finite basis of intertwiners. Its initial
   projection captures all decodable components. `finiteDecoder_cut_error_le`
   bounds full trace error by $2q+4\sqrt{p_{\rm cut}}$. The fixed decoder is
   trace preserving on the entire finite space, even after a gate error.
   `exists_finiteDecoder_post` announces success or failure by classical
   communication. The quantum message fits in $h\lceil\log_2 |B|\rceil$
   Bell pairs. On failure the parties discard their local inputs and
   prepare a product state. Both outcomes undergo the shared permutation.
4. `direction_controlled` proves the low-count probability bound using
   the total binomial law and retained binomial mixture on an arbitrary
   extension of the prescribed marginal.
5. `occupied_failure_decomposition` splits $I-P_+$ into nonzero invariant
   irreducible projections. For each such $P$, `failure_negative_frequency`
   finds a direction $v$ and a negative $k$ in $[-s,s+h]$ with
   $P E_v(k)\ne0$. The argument also works without irreducibility.
   * A row coefficient of $P L(U)$ lies outside the span of coefficients
     of $U^{\otimes h}$ by `occupied_exists_coefficient_notMem_of_failure`.
   * The rectangular intertwiner and its slices express
     $\det(U)^s P L(U)$ entrywise by polynomials. If all negative frequencies
     vanished, the Fourier expansion along every translated coordinate
     phase would make these polynomials divisible there by $z^s$.
   * `exists_regular_quotient` extends the restrictions from unitaries,
     treats rank-one perturbations and uses polynomial interpolation to
     remove the determinant denominator. The identity includes singular
     matrices. Scalar phase covariance extracts degree $h$ by
     `coefficient_mem_of_scaling`, contradicting the first step.
6. `exists_joint_negative_state` takes the minimum frequency over the
   finite window, transports it to the last axis and successively refines
   the nonzero projection along the other commuting coordinate actions.
   Its normalized state has integral weights with negative last coordinate
   $m$ and zero probability below $m$ in every direction.
   `exists_momentMap` identifies the first moment as a linear function of
   $vv^*$, sending $I$ to $hI$. Summing the $r$ individual coordinate
   reflections counts each diagonal entry $r$ times and each off-diagonal
   entry with coefficient $r-4$. Invariance gives the exact shifted mean
   $\sum_j(\nu_j-m)|v_j|^2$ and $\sum_j\nu_j=h$.
7. Markov's inequality on the cap, its Haar measure and Schur averaging
   give [detectionByAveraging](../Decoupling/Achievability/DetectionByAveraging.lean)
   for $0\le a$ and $ra\le1$. The constant is $\tfrac12(a/2)^{r-1}$.
   The same module proves `haarVec_sqNorm_dirichlet`. In the first $r-1$
   squared coordinates the density is $(r-1)!$ on the coordinate simplex.
   The last squared coordinate is one minus their sum.
   At $a=p/2$ the failure bound for $s,h\ge1$ has exponent $p^3/4096$ multiplying
   $h^2/n$. The cutoff contributes exponent $p/32$ after taking its square
   root. The simulation uses tolerance $e^{-2h}$. `BellRealizable.thenChannel`
   splits the actual Bell supply, keeping the decoder supply idle during
   simulation. The small-budget case uses the identity and $h=n$ uses
   exact preparation. `eqFree_of_finiteControl` chooses common constants
   before $n,h$, with one tree for all reference extensions.

## Simulation and physical stock

`SignTranscript.trace_wrong_prefix` gives the exact weight of an ideal
wrong-sign prefix. The adaptive loop uses a potential to bound the probability
of exhausting a finite stock. `WeakStock.truncated_rank_real_le` bounds
the rank before rounding the Bell budget. `WeakStock.exists_nielsen_stock`
prepares the truncated state by Nielsen majorization. The compressed
teleportation construction remains available separately.
`signCorrection_error_components` tracks the two full trace-norm errors
from overflow and stock preparation. See the [simulation review](ACCEPTANCE-SIMULATION.md).

## Proof guide for the converse

The estimates correspond to the two inequalities used in
`sm:eq:smoothing-gap`. All logarithms below are base two.

1. `Minimax` supplies the least favorable separable alternative. A spectral
   cut and normalized projection produce a nearby state against each test.
   `SmoothingSaddle` finds one witness for all tests. `SmoothingTesting`
   proves the consequence of (S33) used in the manuscript with zero
   additive loss. The stronger left-hand logarithmic correction in (S33)
   is omitted.
2. At fixed dimension $d$, set $\eta=2^{-(d^2+2)^2}$. On an explicit
   purification of $j$ copies, the average $A$ of the one-site projections
   has eigenvalue one on their intersection and is bounded by $1-1/j$
   on the complement. `ProjectionGap` and `LocalizationProduct` prove these
   facts for the actual registers.
3. `LocalizationOperator` and `LocalizationIteration` approximate the
   intersection projector with $T_k(A+I/j)/T_k(1+1/j)$, where
   $k=\lceil\sqrt{j/\eta}\rceil$. The operator norm error is at most
   $\eta$. This choice uses fixed accuracy and allows a large constant
   depending only on $d$.
4. After tracing out the reference, resetting one pair dominates the
   corresponding local test at cost $d^2$. `LocalizationTransport` and
   `LocalizationComparison` reindex that inequality into the original
   laboratories. `LocalizationAverage` mixes the reset channels and the
   identity. The recurrence costs at most $40\max(1,d^2)$ per degree.
5. Uhlmann's theorem supplies overlap squared at least $\eta$.
   `LocalizationDefect` bounds the positive-part trace by $2\eta$ after
   scaling by $2/\eta$. `LocalizationCost` absorbs the total cost into
   the exponent with a constant uniform in the state and block length.
   `exists_iid_blurring` chooses the channel before the nearby state.
6. `PositiveFilter` and `AdditiveDefect` normalize the witness, including
   the term $\log(1/(1-2\eta))$. This proves the fixed-tolerance version
   of (S34) needed here. The proof makes no claim about the sharper
   dimension dependence or variable tolerances of the cited theorem.

## Proof guide for gate simulation

For total absolute rotation angle $T$ and target error $\delta>0$, put
$M=T+\log(1/\delta)$. The adaptive branch uses $M\ge 1/32$ and
$\delta<2$. `SignCorrectionProtocol` splits the initial supply, prepares
the weak registers, leaves the high-angle reserve untouched, and applies
the local padding and layout maps. The preparation contributes at most
$\delta/2$ in full trace norm. Overflow has probability at most
$\delta/4$, hence contributes at most $\delta/2$. The protocol bound
is $\lceil11000 M\rceil_+$ Bell pairs. `GateSimulationComplete` also
handles the two identity branches, including negative $M$.
`simulation_by_LOCC_complex` supplies the Lie approximation, absorbs
coefficient phases, and incorporates integer rounding into the final constant.

## Operational applications

* `ProductGeneral` instantiates the first-marginal decoupling protocol and
  shows that the product attains the minimum cost at fixed marginals.
* `ReliabilityWinterJoint` obtains the positive-exponent liminf for each
  admissible sequence, even with a one-bit reference. It uses a bound on
  preparation cost from a nearby low Schmidt number state. The operational
  rate bound includes exponent zero. `ReliabilityFaithfulnessSaturation`
  proves the reverse-entropy saturation criterion for every state.
* `MixedUniversal` gives the conversion and marginal-cost conclusions for
  positive definite targets. `MixedSmallRates` covers separable targets.
  `MixedEnvelope` identifies the marginal cost with the neighborhood liminf
  of joint cost. `CostGeneral` proves continuity, equality of the two costs
  and attainment of the reliability minimum for arbitrary states.
* `mixedConversion_general` and `mixedConversion_via_readout` both give
  equality of all four rates for any distillable source and any target.
  The first uses [direct repair](ORACLE.md), the second uses
  [collective IID measurement](COST.md#the-iid-readout-theorem).
  For a reversible distillable source the common rate is the cost ratio.
* `flagged_two_rates` gives the pair of balanced curves. For the second
  curve, `flaggedFeasible` maps any feasible state to a flagged one by
  a local dephasing channel, with no increase in cost or relative entropy.
  The inverse binary entropy on $[0,1/2]$ gives the minimizing parameter.

## Dependency and limit order

The converse and the gate simulation can proceed independently. The converse
lower bound does not use the general upper bound. The equivalence for vanishing
error needs both. The protocol for mixed targets uses `eqFree_general` on each fixed marginal. Its
integer scheduling and distillation steps can be checked independently.

For mixed targets, fix the block, its common marginal and a positive distillation
rate below the operational supremum. Let the repetition count tend to infinity
before improving the block. For catalyst reuse, first fix the approximation
accuracy and the catalytic block, then increase the number of uses.

## Integration checks

The integrated build covers 370 regression suites and the library. The audit
reports 3,889 distinct declarations. To repeat the checks locally, run

```bash
python3 scripts/verify.py
python3 scripts/compare.py
```

Use the pinned toolchain and manifest. Build each new module and its examples,
import the library modules in `Decoupling.lean`, and list their public theorems
in `Decoupling/Audit.lean`. Check that each reported axiom belongs to
`propext`, `Classical.choice`, and `Quot.sound`. Inspect theorem signatures
separately for explicit mathematical inputs. Axiom checks alone cannot detect
those inputs.
