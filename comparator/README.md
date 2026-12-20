# Comparing the core results

From the library root run

```bash
python3 scripts/compare.py
```

The checker has its own [Lake manifest](lake-manifest.json). It uses the
[Lean Comparator library for v4.34.0](https://github.com/leanprover/comparator/tree/d03acab154d269c06e60e4de7e4cc85deebff94b)
and the same toolchain as the main project. The first run fetches and
compiles the checker dependencies. It leaves the library manifest unchanged.

## Reviewed statements

[targets.txt](targets.txt) enumerates 31 original theorems. Each has a
second, explicit Lean statement in this directory, with the suffix
`_contract`. The statements are checked in as source. The verification
command never generates them from the current solution.

| File | Results |
|---|---|
| [Representation](Statements/Representation.lean) | Joint commutant, the two physical shuffle information bounds, decoder and one-direction estimate |
| [Decoder](Statements/Decoder.lean) | Physical finite decoder with the exact teleportation budget and a reference-uniform channel identity |
| [Simulation](Statements/Simulation.lean) | Uniform simulation, single rotation, stage count, overflow, stock rank and error accounting |
| [Conversion](Statements/Conversion.lean) | The four operational rates as suprema of liminf rates |
| [Protocols](Statements/Protocols.lean) | Detection by averaging, joint Haar law, finite control and power bound, general protocol with physical budget, converse including a single reference bit, threshold, IID readout, rates and cost |
| [Applications](Statements/Applications.lean) | Flagged operational identity and balanced curves, reliability converse and saturation, product optimality |

## Checks and trust boundary

1. Each statement file imports its required library modules. The corresponding theorem must
   inhabit the stated type. [Check.lean](Check.lean) then passes the elaborated
   statements with the original names to `Comparator.compareAt`. The original
   declarations and their proofs form the solution.
2. `Comparator.checkAxioms` traverses the original proofs. Only `propext`,
   `Classical.choice` and `Quot.sound` are permitted. As negative controls
   the driver also requires rejection of a changed statement and an empty
   axiom allowlist.
3. The two sides share imported definitions. To detect changes behind
   predicates such as `eqFree`, the driver separately compares Lean expression
   fingerprints for project declarations reached from statement types. It
   follows definition bodies and inductive constructors and skips theorem
   proofs. Changes require inspection of the diff between
   [definitions.txt](definitions.txt) and `.lake/comparator/definitions.txt`
   before any baseline update. These version-specific hashes are regression
   checks, with no collision-resistance guarantee.
4. The driver replays the original proof dependencies in an empty Lean kernel
   environment and checks the regenerated quotient constants.

Use a trusted local checkout, toolchain, dependencies and build cache.
This driver directly consumes Lean environments and runs without a sandbox.
It is intended for regression review of this project. It does not isolate
untrusted submissions, certify that the contracts faithfully translate the
paper, or use an independent kernel. The [acceptance reviews](../docs/VERIFICATION.md)
document the mathematical scope of the statements. The
[full audit](../scripts/verify.py) covers the rest of the library and examples.
