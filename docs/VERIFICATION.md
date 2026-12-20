# Verification and scope

[Results](../README.md#main-results) · [Proof guide](DEVELOPMENT.md) · [Comparator](../comparator/README.md)

## Checked release snapshot

[GitHub Actions run 50574766638](https://github.com/Chengkai-Zhu/loccdecoupling/actions/runs/50574766638)
passed on 20 December 2026 at commit
[`7d73956`](https://github.com/Chengkai-Zhu/loccdecoupling/commit/7d7395676cbc2f044448c41523680d1c04cf03d0).
The Ubuntu runner and the local checkout agreed on all five checks
below with the [pinned Lean toolchain](../lean-toolchain) and
[library dependencies](../lake-manifest.json). The [Comparator driver](../comparator/Check.lean)
runs both negative controls before kernel replay on every invocation.

| Check | Observed result |
|---|---|
| Library and examples | 462 library modules and 370 regression suites. The aggregate Lake build completed 4,821 jobs with no warnings or errors. |
| [Central audit](../Decoupling/Audit.lean) | 3,889 distinct declarations. Every axiom report used a subset of `propext`, `Classical.choice` and `Quot.sound`. |
| [Statement comparison](../comparator/targets.txt) | All 31 target types matched the reviewed statements. All 369 project definition fingerprints matched. |
| Proof replay | The checker loaded 84,829 declarations and replayed the original proof dependencies in an empty Lean kernel environment. All 31 targets passed. |
| Negative controls | The checker rejected the substituted statement and rejected the original proof dependencies with an empty axiom allowlist. |

```bash
python3 scripts/verify.py
python3 scripts/compare.py
```

The [first script](../scripts/verify.py) checks the import list, builds the
library and every `*Examples.lean` suite, runs the audit directly, and checks
the order, names, uniqueness and dependencies of the reports. Build and audit
logs are local to `.lake/verification/`. The [second script](../scripts/compare.py)
builds a separate checker. It never updates the committed baseline.
See [the trust boundary](../comparator/README.md#checks-and-trust-boundary)
before interpreting the comparison.

## Review by mathematical question

| Question | Evidence and tests |
|---|---|
| Does the decoder retain the failure branch and all reference correlations? | [Representation and decoding](ACCEPTANCE-REPRESENTATION.md) covers the intertwiner, subnormalized successful output, exact cap constant and directional laws. |
| Is the nonlocal rotation simulated by a finite physical protocol? | [Simulation](ACCEPTANCE-SIMULATION.md) checks parity, the inclusive angle cutoff, overflow and Nielsen preparation. It distinguishes weak rotations from the final two-Bell step. |
| Are the constants chosen before the lengths and the reference? | [Protocols](ACCEPTANCE-PROTOCOLS.md) checks finite control, universal assembly, the one-bit converse and the quantifiers in the four conversion rates. |
| What changes when a state is singular? | [Cost and repair](COST.md) and [direct repair](ORACLE.md) give continuity, attainment and conversion to arbitrary targets from a distillable source. |
| Where do exact formulas hold? | [Flagged states](FLAGGED.md) and [reliability](RELIABILITY.md) separate finite operational equalities from general lower bounds. |

## Decoder and Haar distribution

The audit includes all 22 declarations added for these two results. The two
newly reviewed statements are included in the 31 targets above. Their
dependency closure added 12 fingerprints while preserving the previous 357.

* [`exists_finiteDecoder_post`](../Decoupling/Representation/ShuffleDecoder.lean)
  uses $h\lceil\log_2\dim B\rceil$ Bell pairs. Alice reports failure classically,
  so the quantum register carries only the payload. On failure both parties
  prepare a product state. The channel identity holds with any finite reference.
  [Regression tests](../Decoupling/Representation/ShuffleDecoderExamples.lean)
  cover a qubit and a one-dimensional output. [The all-failure example](../Decoupling/Representation/ShuffleExamples.lean)
  checks that no probability mass is lost.
* [`haarVec_sqNorm_dirichlet`](../Decoupling/Achievability/DetectionByAveraging.lean)
  proves equality of Borel measures in every positive complex dimension.
  The squared coordinates of a Haar unit vector have the joint
  $\mathrm{Dirichlet}(1,\ldots,1)$ law. The [three-dimensional example](../Decoupling/Achievability/DetectionByAveragingExamples.lean)
  gives probability $1/8$ that the first two squared coordinates are both
  at most $1/4$. The detection estimate itself uses a direct volume argument.

## Interpretation

The proofs concern finite-dimensional systems. The threshold converse requires
entanglement and a product vector in the support. The four-rate conversion
theorem assumes positive distillable entanglement of the source. Catalytic
conversion returns the catalyst marginal exactly. Decoupling uses no catalyst.
The IID readout proof permits coherent inputs with a fixed IID promise. It
makes no worst-case claim over arbitrary non-IID inputs.

An axiom audit cannot check a manuscript translation or eliminate premises
from a theorem type. The statement files and reviews above make these choices
inspectable. The comparator uses Lean's own kernel on trusted local artifacts.
