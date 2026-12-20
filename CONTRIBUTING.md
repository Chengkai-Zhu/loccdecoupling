# Contributing

Start with the [proof roadmap](README.md#proof-roadmap) and the [setup commands](README.md#verify-locally).
The library uses Lean with `autoImplicit=false`. Keep both Lake manifests
and toolchains pinned unless the change specifically concerns dependencies.

## Working on a proof

1. Identify the manuscript label, hypotheses and quantifier order. For
   protocols, specify the physical Bell input, reference system and all
   outcomes. Use the full trace norm.
2. Add or edit a module under `Decoupling/`. Include a small regression in a
   matching `*Examples.lean` file. Import library modules in [Decoupling.lean](Decoupling.lean)
   and list public results in [Audit.lean](Decoupling/Audit.lean).
3. Run the targeted build and both repository checks. For example,

```bash
lake build Decoupling.Representation.ShuffleDecoderExamples
python3 scripts/verify.py
python3 scripts/compare.py
```

## Reviewing changes

Explain the mathematical change and any difference from the manuscript.
Link each new result from the relevant proof guide. Identify any changed
assumptions explicitly. Do not add proof placeholders, axioms, native
decision procedures or linter suppressions.

For a [comparator](comparator/README.md) mismatch, inspect the statement and
definition changes first. A baseline change needs its own explanation and
review. Include the verification results and any limits on what you tested.
