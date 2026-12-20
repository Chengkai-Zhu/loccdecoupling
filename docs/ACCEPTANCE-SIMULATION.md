# Acceptance review of fixed-budget LOCC simulation

[Verification record](VERIFICATION.md) · [Proof roadmap](../README.md#proof-roadmap)

The manuscript states Lemma `sm:lem:simulation`
in Supplement S5.1. All four mathematical targets are proved. The entry point
is [`simulation_by_LOCC_complex`](../Decoupling/LOCC/GateSimulationComplex.lean)
in `Decoupling.LOCC`. The earlier `simulation_by_LOCC` remains a reusable
conditional reduction.

## #17 · Uniform simulation

The theorem chooses a positive constant **before** the local dimensions,
term count and complex expansion of the Hermitian Hamiltonian. For
$0<ε<1/2$ it selects a budget and one finite adaptive `MultiRoundLOCC` tree
**before** the finite reference and joint state. The physical input to
`effectiveChannel` includes exactly $k$ Bell pairs. The theorem bounds both
$k≤C(∑_j |a_j|+\log_2(1/ε))$ and `P.maxBellCost ≤ k`. Its error is the full
`traceNorm` of the difference of the two joint output matrices. All outcomes
are retained, including overflow. The protocol uses no catalyst.

Coefficient phases enter Alice's unitaries. [`exists_involutionExpansion`](../Decoupling/LOCC/GateSimulationInvolution.lean)
and [`exists_gateProduct_approx_exp`](../Decoupling/LOCC/GateSimulationLie.lean)
give [`exists_hLie_gates`](../Decoupling/LOCC/GateSimulationAssembly.lean),
with total absolute angle $T≤2S$ and squared operator error at most
$(ε/6)^2 I$. [`traceNorm_kronecker_conj_sub_le`](../Decoupling/LOCC/GateSimulation.lean)
bounds the reference-extended conjugation error by $ε/3$.
[`signCorrection_hSim` and `simulation_by_LOCC_unconditional`](../Decoupling/LOCC/GateSimulationComplete.lean)
discharge the adaptive protocol obligation. The complex theorem absorbs
integer rounding. [Achievability assembly](../Decoupling/Achievability/Assembly.lean)
uses this unconditional result.

## #39 · One exact rotation

[`SignCorrectionStage`](../Decoupling/LOCC/SignCorrectionStage.lean) proves
the weak-pair preparation, the controlled $X$-basis measurement and its
Kraus action. Each outcome has probability $1/4$ and either parity has
probability $1/2$ for arbitrary reference inputs.
[`highAngleProtocol_effectiveChannel_reference`](../Decoupling/LOCC/HighAngleBranch.lean)
proves the exact two-Bell route with coherent recording, forward and return
teleportation and uncomputation.

[`exists_exact_sign_correction`](../Decoupling/LOCC/SignCorrectionExact.lean)
runs the adaptive loop with one pair per possible group and two Bell pairs
for the fallback. `SingleRotation.om_eq_zero` proves zero overflow by strict
descent of the group after a wrong sign. The input cap is `groupOf x + 2`,
with zero additional cost. The output is exact conjugation on every
extension, with [`rotationGate_eq_exp`](../Decoupling/LOCC/RotationGateExponential.lean)
identifying the exponential.

**Depth convention.** For $0<|x|≤1/2$, let
$n=⌈\log_2(1/(2|x|))⌉$. The mathematical statement of #39 allows $n+1$
weak attempts followed by teleportation. This bound holds. Work item 3
would be false if its $n+1$ included the final teleportation.
[`rotation_stage_count_eq`](../Decoupling/LOCC/SignCorrectionDepth.lean)
counts the all-wrong path including that final stage. It takes $n+1$ stages
unless $2^n|x|=1/2$, when it takes $n+2$. At
[$x=1/2$](../Decoupling/LOCC/SignCorrectionDepthExamples.lean) the first
sign is wrong with probability $1/2$, so the exact branch at angle $1$
is a second stage. This follows the manuscript's inclusive weak cutoff.
A rotation stage can contain several local instrument nodes.

## #40 · Overflow

[`SignTranscript.trace_run`](../Decoupling/LOCC/SignCorrectionTranscript.lean)
iterates the ideal Kraus branches. Each prescribed parity path of length
$j$ has weight $2^{-j}$, including the all-wrong prefix.
[`groupOf_doubling`, `request_prob_le` and `tele_request_prob_le`](../Decoupling/LOCC/SignCorrectionSlot.lean)
give one visit per group at most and the bounds $2^{h+1}|x|$ and $2|x|$.
The [addressed node](../Decoupling/LOCC/SignCorrectionNode.lean) uses
Nielsen conversion and consumes precisely the requested slot.

Lean uses $δ=ε/3$ and $M=T+\log_2(1/δ)≤3(S+\log_2(1/ε))$.
The reserves are $⌈400M2^h⌉$ weak pairs per group through the largest
initial group and $⌈400M⌉$ teleportation requests. The
[exponential-moment proof](../Decoupling/LOCC/SignCorrectionOverflow.lean)
bounds the capped recursion directly via `om_le_potential`, `mgf_root_le`
and `mgfTel_root_le`. The [tree identity](../Decoupling/LOCC/SignCorrectionLoop.lean)
`loopTree_closedForm` gives the exact output mixture. The overflow term
retains the reference marginal and replaces the systems by a fixed product
of maximally mixed states. [`signCorrection_error_components`](../Decoupling/LOCC/SignCorrectionErrors.lean)
bounds overflow probability by $ε/12$ and its full trace-norm cost by $ε/6$.

## #41 · Stock and assembly

[`WeakStock.power_sum_le`](../Decoupling/LOCC/SignCorrectionTruncation.lean)
bounds the order-$3/4$ power sum by $2^{1700M}$.
[The entropy and unrounded rank bounds](../Decoupling/LOCC/SignCorrectionRank.lean)
are $H_{3/4}≤6800M$ and rank at most $2^{10000M}$.
The cutoff $2^{-10000M}$ discards mass at most $2^{-800M}$.
[`overlapSq_truncated` and `exists_truncated_stock`](../Decoupling/LOCC/SignCorrectionStock.lean)
retain the coefficient phases and convert normalized distance to full trace
norm, at most twice the square root of the discarded mass.

[`bell_schmidtMajorizedBy_of_rank` and `WeakStock.exists_nielsen_stock`](../Decoupling/LOCC/SignCorrectionNielsen.lean)
apply [Nielsen's theorem from #6](../Decoupling/LOCC/PureStateMajorization.lean)
to prepare the truncation using $⌈10000M⌉$ Bell pairs.
[`exists_root_protocol` and `exists_loop_protocol`](../Decoupling/LOCC/SignCorrectionProtocol.lean)
include the untouched teleportation reserve in the $⌈11000M⌉$ cap and
charge preparation error once by contractivity. The three full trace-norm
contributions sum to at most $ε/3+ε/6+ε/6≤ε$.

## Regression checks

From the Lean project directory, run `lake build Decoupling` and
`lake env lean Decoupling/LOCC/GateSimulationExamples.lean`. The latter
instantiates the unconditional theorem with $H=3Z⊗Z/4$ and checks the same
rotation on two Bell pairs. Additional examples cover the
[negative cutoff](../Decoupling/LOCC/SignCorrectionExactExamples.lean),
[two consecutive wrong signs and request probabilities](../Decoupling/LOCC/SignCorrectionTranscriptExamples.lean),
[actual stock rank and entropy](../Decoupling/LOCC/SignCorrectionRankExamples.lean)
and [Nielsen preparation](../Decoupling/LOCC/SignCorrectionNielsenExamples.lean).
The [axiom audit](../Decoupling/Audit.lean)
and focused examples use `#print axioms`. The simulation results depend only
on `propext`, `Classical.choice` and `Quot.sound`.
