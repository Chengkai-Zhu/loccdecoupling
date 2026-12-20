<div align="center">

# Decoupling shared quantum states with sublinear entanglement

**A Lean 4 formalization of the paper and its supplement**

[![Verify Lean proofs](https://github.com/Chengkai-Zhu/loccdecoupling/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Chengkai-Zhu/loccdecoupling/actions/workflows/verify.yml)
[![Lean 4.34.0](https://img.shields.io/badge/Lean-4.34.0-315b82)](lean-toolchain)
[![Mathlib 4.34.0](https://img.shields.io/badge/Mathlib-4.34.0-315b82)](lake-manifest.json)
[![Lean-QIT](https://img.shields.io/badge/Lean--QIT-86d2468-007c75)](https://github.com/QuAIR/Lean-QIT/tree/86d2468edb9bb4560be3f2868fac3d18cb438e4a)
[![Standard axioms only](https://img.shields.io/badge/axioms-standard_only-007c75)](Decoupling/Audit.lean)
[![Apache License 2.0](https://img.shields.io/badge/license-Apache--2.0-52677b)](LICENSE)

[Setting](#operational-setting) · [Main results](#main-results) · [Proof roadmap](#proof-roadmap) · [Applications](#applications) · [Verify locally](#verify-locally) · [Acceptance record](docs/VERIFICATION.md)

</div>

**How many extra Bell pairs do Alice and Bob need to remove all correlations with a source’s memory while preserving their shared state?** They can always discard the batch and prepare it again at linear cost. The main theorem shows that the cost per copy can tend to zero. For full-rank entangled states, the error can vanish exactly when the number of extra Bell pairs grows faster than the square root of the batch size.

## Operational setting

<img src="docs/figures/setting.svg" width="100%" alt="Alice and Bob share n copies and use b extra Bell pairs and classical messages. The source keeps R. The ideal output preserves all n shared copies and factors from R.">

*Each column pairs Alice’s and Bob’s shares of one copy. The dashed line allows the source to be correlated with the entire batch. On the right, the tensor product separates the batch from the source. The approximation is measured on all three systems together.* [Figure source](docs/figures/setting.tex)

### Input and reference

Fix finite-dimensional Hilbert spaces $A,B$, write $X=A\otimes B$, and fix a known state $\rho_X\in\mathcal D(X)$, where $\mathcal D(H)$ denotes the positive semidefinite operators of trace one on $H$. For $n\ge 1$, identify $X^n=X^{\otimes n}$ with $A^{\otimes n}\otimes B^{\otimes n}$ by grouping the registers by laboratory.

The source keeps an arbitrary finite-dimensional reference $R$. The allowed inputs and the source's marginal are

```math
\begin{aligned}
\mathsf{Ext}_n(\rho;R)
&=\left\{\tau\in\mathcal D(X^n\otimes R):
     \operatorname{Tr}_R\tau=\rho_X^{\otimes n}\right\},\\[3pt]
\tau_R&=\operatorname{Tr}_{X^n}\tau .
\end{aligned}
```

Only the marginal on $X^n$ must be independent and identically distributed (IID). The source may hold a purification of the entire batch.

### Bell budget and admissible protocols

A budget $b\in\mathbb N_0$ supplies an independent state $\Phi_2^{\otimes b}$ on registers $E_A$ and $E_B$, one half of each Bell pair per laboratory, with

```math
|\Phi_2\rangle=\frac{|00\rangle+|11\rangle}{\sqrt 2},
\qquad \Phi_2=|\Phi_2\rangle\langle\Phi_2|,
\qquad E_A\simeq E_B\simeq(\mathbb C^2)^{\otimes b}.
```

Let $\mathsf P_{n,b}$ be the set of finite-round, adaptive, trace-preserving protocols using local operations and classical communication (LOCC) across the indicated laboratory cut. For $P\in\mathsf P_{n,b}$, write $P$ also for its channel and group the Bell halves locally to obtain

```math
P:A^n E_A:B^n E_B\longrightarrow A^n:B^n,
\qquad
\mathcal L_{P,b}(\omega)=P\!\left(\omega\otimes\Phi_2^{\otimes b}\right).
```

The cap of $b$ Bell pairs holds **on every branch**. Local randomness is free, and work registers and transcripts may be discarded. All outcomes count toward the output state. No postselection or entangled catalyst is allowed.

### Global error and order of optimization

Alice and Bob choose one protocol for $(\rho,n,b)$ before the reference and extension are specified. For an allowed input $\tau$, the actual and ideal joint outputs are

```math
\sigma_{X^nR}^{P,\tau}=(\mathcal L_{P,b}\otimes\mathrm{id}_R)(\tau),
\qquad
\sigma_{X^nR}^{\mathrm{ideal},\tau}=\rho_X^{\otimes n}\otimes\tau_R .
```

The paper uses the **full trace norm** $\lVert M\rVert_1=\operatorname{Tr}\sqrt{M^\dagger M}$. The worst-case error of $P$ and the optimal error at budget $b$ are

```math
\begin{aligned}
\varepsilon_{n,b}(P;\rho)
&=\sup_{\dim R<\infty}\ \sup_{\tau\in\mathsf{Ext}_n(\rho;R)}
\left\|\sigma_{X^nR}^{P,\tau}-\rho_X^{\otimes n}\otimes\tau_R\right\|_1,\\[3pt]
e_n(b;\rho)&=\inf_{P\in\mathsf P_{n,b}}\varepsilon_{n,b}(P;\rho),
\qquad 0\le e_n(b;\rho)\le 2 .
\end{aligned}
```

A purification attains the supremum because every extension is obtained by a channel on the purifying system, and the trace norm of the difference contracts under that channel. Lean uses this fact to define the protocol error and proves its [equivalence to the supremum](Decoupling/LOCC/Operational.lean#L81).

**Lean definitions** · [Bell resource](Decoupling/LOCC/Operational.lean#L35) → [effective channel](Decoupling/LOCC/Operational.lean#L67) → [infimum over protocols](Decoupling/LOCC/Operational.lean#L203) → [IID error](Decoupling/LOCC/Operational.lean#L242)

## Main results

### Achievability for every fixed state

For each $\rho_X$ there are constants $K_\rho\in\mathbb N$ and positive constants $C_\rho,c_\rho$ such that for all integers $n\ge 1$ and $1\le h\le n$ there is a single protocol satisfying

```math
P\in\mathsf P_{n,K_\rho h},
\qquad
\varepsilon_{n,K_\rho h}(P;\rho)\le C_\rho\exp\!\left(-c_\rho\frac{h^2}{n}\right).
```

Here $h$ counts the copies discarded and replaced in the construction. The [budget form](Decoupling/Converse/ThresholdGeneral.lean#L19) gives positive constants $C_\rho',c_\rho'$ such that for every integer $n\ge1$ and $b\in\mathbb N_0$,

```math
e_n(b;\rho)\le C_\rho'\,2^{-c_\rho' b^2/n}.
```

For example, take $b_n=\lceil n^{2/3}\rceil$. Then $b_n/n\to0$ while $b_n^2/n\ge n^{1/3}$, so the error vanishes with a sublinear budget.

### When is the square-root threshold necessary?

Write $\mathrm{Sep}(A:B)$ for the convex hull of product states and $\mathrm{supp}(\rho)=(\ker\rho)^\perp$. The [converse](Decoupling/Converse/Threshold.lean#L75) assumes both

```math
\begin{aligned}
&\rho_X\notin\mathrm{Sep}(A:B),\\[3pt]
&\exists\,u\in A,\ v\in B:\quad
\|u\|=\|v\|=1,\quad u\otimes v\in\mathrm{supp}(\rho_X).
\end{aligned}
```

Every full-rank entangled state qualifies since its support is all of $X$. Under these assumptions there are positive constants $C,\delta$ and an integer $n_0$ depending only on $\rho$ such that

```math
e_n(b;\rho)\ge 2^{-C(1+b^2/n)}
\qquad(n\ge n_0,\ 0\le b\le\delta n).
```

Thus, for every sequence of nonnegative integer budgets $(b_n)_{n\ge1}$,

```math
\boxed{\displaystyle
\lim_{n\to\infty}e_n(b_n;\rho)=0
\quad\Longleftrightarrow\quad
\lim_{n\to\infty}\frac{b_n}{\sqrt n}=+\infty .}
```

Indeed, if $b_n\le M\sqrt n$ along an infinite subsequence for some fixed $M\ge0$, the error there is eventually at least $2^{-C(1+M^2)}$. The upper bound proves the other direction.

The assumptions matter. A pure state already factors from every reference, and a separable state can be prepared afresh by LOCC. In either case $e_n(0;\rho)=0$ for every $n$.

### Paper to Lean

| Paper result | Guarantee | Lean entry point |
|---|---|---|
| Distributed decoupling · `th:universal` | For every state and $1\le h\le n$, one protocol uses at most $K_\rho h$ Bell pairs on every branch and has error at most $C_\rho\exp(-c_\rho h^2/n)$. | [`eqFree_general_budget`](Decoupling/Achievability/UniversalBudget.lean#L13) |
| Budget form · `eq:budget-upper` | For every integer $b\ge0$, the optimum is at most $C_\rho' 2^{-c_\rho' b^2/n}$. | [`budgetUpper_general`](Decoupling/Converse/ThresholdGeneral.lean#L19) |
| Converse · `th:threshold` | Under the two state assumptions above, $e_n\ge 2^{-C(1+b^2/n)}$ uniformly for large $n$ and $0\le b\le\delta n$. One classical reference bit suffices. | [`threshold_operational_converse`](Decoupling/Converse/ThresholdConverse.lean#L38) · [`threshold_oneBit_converse`](Decoupling/Converse/ThresholdConverse.lean#L46) |
| Square-root threshold · `cor:threshold` | The equivalence above holds for every integer budget schedule. For $b_n/\sqrt n\to\infty$ and $b_n/n\to0$, the error exponent has order $b_n^2/n$. | [`threshold_iff_general`](Decoupling/Converse/ThresholdGeneral.lean#L32) · [`threshold_moderate_isTheta_general`](Decoupling/Converse/ThresholdGeneral.lean#L84) |
| Minimum budget · `eq:moderate` | Under the same converse assumptions, the order is $\min\{n,\sqrt{n\log_2(1/\epsilon)}\}$ in the joint limit $n\to\infty$, $\epsilon\downarrow0$. | [`threshold_minBudget_isTheta_general`](Decoupling/Converse/ThresholdGeneral.lean#L93) |

## Proof roadmap

A shared shuffle leaves collective information about the source. The upper bound replaces that information by a coherent rotation, then decodes the retained systems. The converse uses a separate testing argument.

```mermaid
flowchart TB
    A["Coherent register<br/>and cancellation"] --> B["Decoder and<br/>failure estimate"]
    B --> C["Finite control and<br/>LOCC simulation"]
    C --> U["Universal upper bound"]
    D["Fixed tolerances<br/>and additional copies"] --> E["Reweighting and<br/>forced insertion"]
    E --> L["One-bit lower bound"]
    U --> T["Square-root threshold"]
    L --> T
    U --> M["Mixed-state conversion<br/>and marginal cost"]
    classDef upper fill:#e0f4ee,stroke:#007c75,color:#103d39
    classDef lower fill:#e9effc,stroke:#365fb2,color:#17346d
    classDef result fill:#152f4b,stroke:#152f4b,color:#ffffff
    class A,B,C,U upper
    class D,E,L lower
    class T,M result
```

| Proof step | Manuscript labels | What Lean checks |
|---|---|---|
| 1 · Collective information | `sm:eq:shuffleinfo` | Schur–Weyl decomposition and the physical [shuffle information bound](Decoupling/Representation/ShuffleInformationPhysical.lean) of $(r^2-1)\log_2(n+1)$ bits for support rank $r$. |
| 2 · Coherent control | `sm:lem:char`, `packet`, `cancel` | [Target expectations](Decoupling/Achievability/TargetExpectations.lean), [concentration modulo phase](Decoupling/Achievability/ConcentrationPolarPair.lean) and [`cancellation`](Decoupling/Achievability/Cancellation.lean#L418). |
| 3 · Decoding and tails | `sm:lem:decode`, `direction`, `tail` | [`decode`](Decoupling/Achievability/Decode.lean#L20) gives error at most $2q$. [`oneDirection`](Decoupling/Achievability/OneDirection.lean#L18) and [`detectionByAveraging`](Decoupling/Achievability/DetectionByAveraging.lean#L25) bound the failure probability $q$. |
| 4 · Physical implementation | `sm:lem:simulation`, `finite` | [`simulation_by_LOCC_complex`](Decoupling/LOCC/GateSimulationComplex.lean#L38) and [`exists_finiteControl`](Decoupling/Achievability/FiniteControl.lean#L121) implement the coherent operation with a deterministic budget. |
| 5 · Assembly | `sm:eq:power`, `eq:free` | [`finiteControl_power`](Decoupling/Achievability/UniversalPower.lean#L25) keeps all three error terms $2q+4\sqrt{p_{\rm cut}}+2^{-h-1}$. [`eqFree_general`](Decoupling/Achievability/Universal.lean#L62) chooses the state-dependent constants. |
| 6 · Testing converse | `sm:lem:centre`, `gain` | [`fixedTolerances_unconditional`](Decoupling/Converse/ThresholdConverse.lean#L20) and [`additionalCopies_unconditional`](Decoupling/Converse/ThresholdConverse.lean#L27) control the cost of producing extra copies. |
| 7 · Lower bound | `sm:lem:reweight`, `sm:eq:forced` | [Reweighting](Decoupling/Converse/Reweighting.lean) and [forced insertion](Decoupling/Converse/ForcedInsertion.lean) give the [operational converse](Decoupling/Converse/ThresholdConverse.lean). |

[Proof guide](docs/DEVELOPMENT.md) · [Representation theory](docs/REPRESENTATION.md) · [Protocol resource accounting](docs/ACCEPTANCE-PROTOCOLS.md) · [Gate simulation](docs/ACCEPTANCE-SIMULATION.md)

## Applications

| Result | Mathematical scope | Lean entry point |
|---|---|---|
| Locally flagged qutrits · `sm:thm:flag` | Exact finite-block optimum for $\omega_p=p\Phi_2+(1-p)\lvert22\rangle\langle22\rvert$, with a greedy optimizer. | [`iidOperationalError_eq_flaggedError`](Decoupling/LOCC/FlagAchievability.lean#L400) · [derivation](docs/FLAGGED.md) |
| Error at a given budget · `sm:cor:rates` | Gaussian limit, moderate and large deviations, and both balanced reliability curves. | [Gaussian limit](Decoupling/LOCC/FlaggedOperational.lean) · [deviations](Decoupling/LOCC/FlaggedDeviationPrinciples.lean) · [`flagged_two_rates`](Decoupling/LOCC/FlaggedTwoRates.lean#L50) |
| Rare preparation · `prop:rare` | For $\gamma\ge0$, the required rate is at least $E_{\rm C}(\rho)-\min_{D(\xi\Vert\rho)\le\gamma}E_{\rm C}(\xi)$. The minimum is attained. | [`reliabilityRate_ge_operational`](Decoupling/LOCC/ReliabilityWinterFree.lean#L23) · [`reliabilityMinimum_general`](Decoupling/LOCC/CostGeneral.lean#L49) |
| Exact replacement · `sm:prop:exact` | If the support contains a product vector, the exact cost is the ceiling of the base-two logarithm of the Schmidt number of $\rho^{\otimes n}$. | [`exactBellBudget_eq_ceilLog2_schmidtNumber`](Decoupling/LOCC/ExactReplacement.lean#L1388) |
| Product optimality · `cor:po` | The independent product minimizes entanglement cost at fixed marginals across the joint laboratory cut. | [`entanglementCost_productOptimality_general`](Decoupling/LOCC/ProductGeneral.lean#L21) |
| Conversion · `sm:thm:convert` | For a source with positive distillable entanglement $E_{\rm D}(\rho)$ and any target, the joint, marginal and two catalytic rates agree. | [`mixedConversion_general`](Decoupling/LOCC/RepairOracleGeneral.lean#L50) · [`conversionRates_eq_liminf`](Decoupling/LOCC/ConversionLiminf.lean#L70) |
| Marginal cost · `sm:cor:cm` | $E_{\rm C}$ is continuous and equals marginal preparation cost for every finite-dimensional target. | [`entanglementCost_continuous`](Decoupling/LOCC/CostGeneral.lean#L25) · [`marginalPreparationCost_eq_entanglementCost`](Decoupling/LOCC/CostGeneral.lean#L44) |
| Icosahedral sectors · `sm:prop:ico` | The states are PPT for $0\le p\le1$ and separable exactly when $p\le8/9$. | [`ico_isPPT_sigma`](Decoupling/Entanglement/Icosahedral.lean#L761) · [`isSeparable_sigma_iff`](Decoupling/Entanglement/Icosahedral.lean#L3379) |

The [reliability guide](docs/RELIABILITY.md) explains the conversion from base-two exponents to natural logarithms.
The [conversion proofs](docs/COST.md) include singular entangled targets. The collective measurement theorem concerns **fixed IID inputs**. The separate [direct repair proof](docs/ORACLE.md) also establishes conversion. The further bound-entanglement remark about the icosahedral example is outside the formalization.

## Verify locally

Install [Elan](https://github.com/leanprover/elan), Git and Python 3. The repository pins Lean, Mathlib and [QuAIR Lean-QIT](https://github.com/QuAIR/Lean-QIT). The verification scripts use the Python standard library.

```bash
git clone https://github.com/Chengkai-Zhu/loccdecoupling.git
cd loccdecoupling
lake exe cache get          # optional Mathlib cache
python3 scripts/verify.py   # library, examples and axiom audit
python3 scripts/compare.py  # reviewed statements and kernel replay
```

| Library modules | Regression suites | Audited declarations | Comparator targets |
|:---:|:---:|:---:|:---:|
| [462](Decoupling.lean) | [370](scripts/verify.py) | [3,889](Decoupling/Audit.lean) | [31](comparator/targets.txt) |

To inspect a result in Lean, build with `lake build Decoupling` and open a file containing

```lean
import Decoupling

#check Decoupling.Achievability.eqFree_general_budget
#check Decoupling.Converse.threshold_iff_general
#print axioms Decoupling.LOCC.mixedConversion_general
```

[Verification and scope](docs/VERIFICATION.md) · [Comparator design](comparator/README.md) · [Module reference](docs/CERTIFIED.md) · [Contributing](CONTRIBUTING.md)

## License

The source code and documentation in this repository are licensed under the
[Apache License, Version 2.0](LICENSE). Dependencies retain their own licenses.
