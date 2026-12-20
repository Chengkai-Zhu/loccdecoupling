# Working in this repository

* Use the pinned Lean toolchain and Lake manifests. Run commands at the repository root.
* Read [CONTRIBUTING.md](CONTRIBUTING.md) for proof conventions, imports and regression placement.
* Preserve the manuscript hypotheses, reference quantifiers, full trace norm and physical Bell budget.
* Run `python3 scripts/verify.py` and `python3 scripts/compare.py` before reporting a verified change.
* Investigate comparator mismatches. Never overwrite a baseline just to pass a check.
* Keep temporary files under `.lake/`. Keep manuscript sources and private development notes out of a publication unless explicitly authorized.
