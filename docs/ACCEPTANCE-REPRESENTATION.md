# Schur–Weyl and decoding acceptance evidence

[Verification record](VERIFICATION.md) · [Proof roadmap](../README.md#proof-roadmap)

The four mathematical acceptance targets are proved for the manuscript's parameter ranges. The implementation uses two alternative arguments described below. The [representation](../Decoupling/Representation/) and [achievability](../Decoupling/Achievability/) directories contain the proofs and their matching `*Examples.lean` tests.

For #14–16, the support has dimension `r ≥ 2`, the retained length is `s ≥ 1`, and `n = s + h` with `h ≥ 1` (manuscript lines 570 and 648). The input extension has the prescribed marginal on the retained sites. The reference may be any finite register. The tail estimates use the positive least eigenvalue `p` on this support.

## #7 — Tensor actions and both commutants

- [TensorPowerAction](../Decoupling/Representation/TensorPowerAction.lean) defines the permutation and collective actions. `matReindex_tensorPowerEquiv_permutationMatrix` and `matReindex_unitaryTensorPowerMatrix_eq_diagUnitaryMatrix` connect words to the QIT registers.
- [CollectiveSpan](../Decoupling/Representation/CollectiveSpan.lean) proves `collectiveUnitarySpan_eq_permutationCommutant` by counting simultaneous word orbits, comparing polynomial coefficients, and interpolating from unitary matrices. [PermutationSpan](../Decoupling/Representation/PermutationSpan.lean) proves `permutationSpan_eq_unitaryCommutant` by finite-group averaging. Both hold for arbitrary natural numbers `r,n`.
- [SpechtResolution](../Decoupling/Representation/SpechtResolution.lean) proves orthogonality and resolution of the identity. [SchurWeyl](../Decoupling/Representation/SchurWeyl.lean) gives `schurWeylEquiv`, `schurWeylEquiv_joint` and `sum_specht_weyl_finrank`. [JointCommutant](../Decoupling/Representation/JointCommutant.lean) proves `jointCommutant_iff`. Every simultaneous intertwiner is a unique complex linear combination of these projections.
- [Examples](../Decoupling/Representation/Examples.lean) covers degrees 0, 1 and 2, qubits, permutation invariance and both swap sectors. `SchurWeylExamples` checks both irreducible factors. `JointCommutantExamples` includes a non-Hermitian operator.

The external ingredients are the pinned Mathlib libraries for finite-dimensional duality, polynomial identities, spectral theory, group representations and tensor products, plus QIT tensor-power coordinates. The two span equalities and the labelled resolution are proved in this repository.

## #14 — Subnormalized success, lines 672–728

[Decode](../Decoupling/Achievability/Decode.lean), `decode`, proves in one statement that the successful output with reference satisfies `0 ≤ σ ≤ Θ`, has trace `1 − q`, and that the actual channel output is the embedded success plus a positive failure matrix of trace `q`. Its full trace-norm error is at most `2q`. The fallback can lie outside the support.

[MaximalDecoder](../Decoupling/Representation/MaximalDecoder.lean) stacks intertwiners and takes a polar factor. Its Gram matrix is the success projection, and `maximalDecoder_intertwines` gives the required isometry relation there. [DecoderExpansion](../Decoupling/Representation/DecoderExpansion.lean) and [Decoding](../Decoupling/Achievability/Decoding.lean) handle shuffled positive tests, finite expansions and square moments. `occupiedDecoder_error_le` applies cancellation. [ShuffleDecoder](../Decoupling/Representation/ShuffleDecoder.lean) implements local compression, Bell-assisted transfer, a product fallback and shared permutation in `exists_vacancy_post` and `exists_finiteDecoder_post`. The channel keeps every outcome. [DecodeExamples](../Decoupling/Achievability/DecodeExamples.lean) checks one retained qubit, one vacancy and a qubit reference.

[ShuffleTransfer](../Decoupling/Representation/ShuffleTransfer.lean) proves
`BellRealizable.aliceInstrument` for a finite instrument whose continuations
share a physical Bell cap. In `exists_classicalTransfer` the two outcomes
select teleportation or local replacement. The identity holds on every
input matrix in the embedded space. Lifting it to reference blocks keeps
the correlations with the failure event. The payload in
`exists_finiteDecoder_post` costs $h\lceil\log_2|B|\rceil$ Bell pairs.
[ShuffleExamples](../Decoupling/Representation/ShuffleExamples.lean)
checks the all-failure channel. [ShuffleDecoderExamples](../Decoupling/Representation/ShuffleDecoderExamples.lean)
checks the one-qubit and one-dimensional budgets.

## #15 — One direction, lines 733–781

[OneDirection](../Decoupling/Achievability/OneDirection.lean), `oneDirection`, chooses `A = 1 + 2^(r²−1)` and `c = p³/4096` before all lengths, controls, references, extensions and directions. It bounds the occupied-register trace by `A exp(−c h²/n)`.

[OneDirectionSpectral](../Decoupling/Achievability/OneDirectionSpectral.lean) proves orthogonality, Hermiticity, `shiftMatE_eq_exp_JvMat`, commutation and the integer total on joint outcomes. [DirectionFourier](../Decoupling/Achievability/DirectionFourier.lean) provides finite Fourier inversion. [DirectionControlled](../Decoupling/Achievability/DirectionControlled.lean), `directionLaw_spec`, derives both binomial marginals and the threshold trace on one joint law. This requires no independence assumption. The proof uses the upper deviation from `pvX_sub_pv_le` and integrates a common exponential tilt against the packet. It bypasses the separate two-sided perturbation and packet-tail steps suggested in the issue. `directionTotalHoeffding` and `directionRetainedHoeffding` also give the manuscript's separate exponents. [OneDirectionExamples](../Decoupling/Achievability/OneDirectionExamples.lean) evaluates both and the final envelope at `p = 1/2, n = 8, h = 4`.

## #16 — Detection by averaging, lines 783–812

[DetectionByAveraging](../Decoupling/Achievability/DetectionByAveraging.lean), `detectionByAveraging`, proves the operator lower bound `½(a/2)^(r−1) • (1 − occupiedProjection) ≤ tailAverage` for `0 ≤ a` and `r a ≤ 1`. `detect_leastEigenvalue` sets `a = p/2`. `occupiedFailure_uniform` gives the same exponent as #15 with prefactor `A / (½(p/4)^(r−1))`, independent of the number or sizes of the summands.

[Universal](../Decoupling/Achievability/Universal.lean), `failure_negative_frequency` and `badBlockWeights`, uses polynomial regularity and joint frequencies on the occupied space. [TailSchur](../Decoupling/Achievability/TailSchur.lean) and [Tail](../Decoupling/Achievability/Tail.lean) prove scalar action, the weight cap and Markov's inequality. [HaarCap](../Decoupling/Achievability/HaarCap.lean) computes the exact cap measure by volume scaling. [DetectionByAveragingExamples](../Decoupling/Achievability/DetectionByAveragingExamples.lean) verifies the cap `1/144` and coefficient `1/288` at `r = 3, p = 1/3`.

### Joint distribution in line 811

For $r=n+1$, `haarVec_sqNorm_dirichlet` in
[DetectionByAveraging](../Decoupling/Achievability/DetectionByAveraging.lean)
identifies the full pushforward of the complex Haar probability measure
with $\mathrm{Dirichlet}(1,\ldots,1)$. Its definition uses Lebesgue measure
on the first $n$ barycentric coordinates and appends $1-\sum_i x_i$.

1. `volume_map_sqNorm` gives the factor $\pi^r$ on the nonnegative orthant.
   `haarVec_map_cone` passes from the sphere to the unit ball, excluding
   only the null origin.
2. `volume_map_normalizedSimplex` changes the last coordinate to the sum
   $t$ and integrates the slice factor $t^n$. The same formula gives
   `volume_coordinateSimplex`, the volume $1/n!$.
3. `haarVec_sqNorm_chart` proves the density $n!$. The theorem
   `haarVec_sqNorm_event` covers arbitrary Borel events in all $r$
   coordinates. The regression suite checks that for $r=3$ the first
   two squared coordinates are simultaneously at most $1/4$ with
   probability $1/8$.

The operator estimate retains the direct cap proof. Its representation
argument uses polynomial regularity in place of a general highest-weight
classification and determinant-twist theorem for arbitrary unitary
representations. The regression files include kernel dependency checks.
