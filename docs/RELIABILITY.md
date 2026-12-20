# Reliability, shifted budgets and entanglement cost

[Main results](../README.md) · [Rate converse](../Decoupling/LOCC/ReliabilityWinterFree.lean) · [Cost and attainment](COST.md)

## The operational lower bound

(Formalized with the natural logarithm: the paper's base-two exponent $\gamma$
enters Lean as $\gamma\ln2$.) For a prescribed exponent $\gamma\ge0$, with
$\Gamma=\liminf_{n\to\infty}-n^{-1}\log\varepsilon_n$ and $-\log0=+\infty$,

$$
\beta_\rho(\gamma)=\inf\left\lbrace \limsup_{n\to\infty} b_n/n:\ \varepsilon_n\to0,\ \Gamma\ge\gamma\right\rbrace.
$$

Proposition `prop:rare` gives
$\beta_\rho(\gamma)\ge L_\rho(\gamma):=E_{\mathrm C}(\rho)-\min_{\xi:\,D(\xi\Vert\rho)\le\gamma}E_{\mathrm C}(\xi)$.
Its proof uses the prescribed-component AEP lemma. For $a>D(\xi\Vert\rho)$
there are subnormalized states $T_n$ with

$$
0\le T_n\le 2^{na}\rho^{\otimes n},
\qquad
\lVert T_n-\xi^{\otimes n}\rVert_1\longrightarrow0 .
$$

Lean defines the feasible value by an infimum. For every $\gamma\ge 0$,
`reliabilityMinimum_general` proves that a feasible state attains it.
The general operational lower bound is proved by `reliabilityRate_ge_operational`
for every nonnegative exponent. The factor $\ln 2$ converts bits to nats.
For positive exponents `reliabilityConverse_liminf` also controls the liminf
of the budget rate of each admissible protocol sequence, including the
variant `reliabilityConverse_oneBit_liminf` with a binary reference.

For Proposition `sm:prop:positive`, `reliabilityRate_ge_root_of_support`
requires a lower-cost state supported on the given state's support.
`reliabilityRate_ge_reverse_of_product_support` gives the reverse-entropy
bound for entangled states whose support contains a product vector.
`reliabilityCost_saturated_iff_reverse` proves the saturation equivalence
for every state and nonnegative exponent.

For the flagged states the large-deviation rate gives
$\beta_{\omega_p}(\gamma)=I_p^{-1}(\gamma)$ for $0\le\gamma<-\log v$ and $1$
otherwise, and at $p=\tfrac12$ the closed form
$\beta_{\omega_{1/2}}(\gamma)=1-2h_2^{-1}\!\left(\max\lbrace 0,1-\gamma/2\rbrace\right)$,
with $h_2^{-1}$ taken on $[0,1/2]$. In Lean the flagged inverse budget and this
closed form are kernel-checked in `LOCC/{FlaggedInverseBudget,FlaggedBalancedRates}`.

## Proof components

- **Reliability semantics (#2)** — `LOCC/Reliability`: `errTerm`
  ($-\log0=\top$), `errExponent`, `ReliabilityAdmissible`, `reliabilityRate`,
  and the proof that the `iidOperationalError`-based infimum equals the
  protocol-sequence infimum.
- **Shifted budgets (#1)** — `Probability/ShiftedBudgets`: adding $1$ to the
  budget preserves $b_n/n$, the $b_n^2/n$ scaling ($0$ / $\infty$ / ratio to
  $1$) and the $4vn$ denominator.
- **AEP component (#8)** — `Information/PrescribedComponent`:
  $a>D(\xi\Vert\rho)$ implies $0\le T_n\le 2^{na}\rho^{\otimes n}$ and
  $\lVert T_n-\xi^{\otimes n}\rVert_1\to0$.
- **Base-two rate and inverse (#5)** — `Probability/RateFunctionBaseTwo`,
  `RateFunctionInverse`.
- **Binary entropy inverse (#4)** — `Probability/BinaryEntropyInverse`:
  total inverse `binaryEntropyInv` on $[0,\log 2]$ with both inverse
  identities, strict increase and continuity; `binaryEntropy2` and
  `binaryEntropy2Inv`.
- **Operational MD/LD for the flagged state (✅)** —
  `LOCC/FlaggedDeviationPrinciples`:
  $-\log e_n(b_n)/n\to\mathrm{rateFunction}(p(1-p))\beta$ for
  $b_n/n\to\beta<1$, and
  $-\log e_n(b_n)/(b_n^2/(4p(1-p)n))\to1$ for $b_n/n\to0$, $b_n^2/n\to\infty$,
  with the base-two forms.
- **Operational inverse budget (✅)** — `LOCC/FlaggedInverseBudget`:
  `reliabilityRate (flaggedQutritState p) γ` equals the inverse rate below the
  maximal exponent and $1$ at or above it; the paper's base-two $\gamma$ enters
  as $\gamma\log 2$ because `errExponent` uses natural logarithms.
- **First balanced rate curve (✅)** — `LOCC/FlaggedBalancedRates`:
  $\beta_{\omega_{1/2}}(\gamma)=1-2h_2^{-1}(\max\lbrace 0,1-\gamma/2\rbrace)$.
- **Second balanced rate curve (✅)**. `flaggedFeasible` dephases each
  feasible state locally without increasing its cost or relative entropy.
  `isLeast_flaggedHalf_cost` finds an optimizer over all two-qutrit states.
  For every $γ≥0$, `reliabilityCost_flaggedHalf` gives
  $L_{\omega_{1/2}}(γ)=\tfrac12-h_2^{-1}(\max\lbrace 0,1-γ\rbrace)$.
  `reverseRelativeEntropy_flaggedHalf` proves $E_{\mathrm{rev}}=1$ bit.
- **Operational reliability converse (#25)**. `ReliabilityWinterFree`
  uses a converted preparation sequence and convexity. It includes the
  binary-reference limsup bound for positive exponents. The stronger
  `ReliabilityWinterJoint` result uses approximation by bounded Schmidt
  number to bound the liminf along each sequence.
- **Positive rate at exponential accuracy (#26)**. `ReliabilityConvex`
  proves cost convexity by routing preparations. `ReliabilityFaithfulness`
  proves strict positivity on entangled states. `ReliabilityConvexBounds`
  gives the quantitative inequalities and `ReliabilityFaithfulnessSaturation`
  establishes the saturation criterion without assuming attainment.
- **Entanglement cost (#3)** — `LOCC/EntanglementCost` (preparation error,
  `entanglementCost`), `FlaggedPreparation`, `FlaggedEntanglementCost`
  ($E_{\mathrm C}(\omega_p)\le p$, $E_{\mathrm C}(\omega_0)=0$).
- **Exact flagged cost (#27)** — `LOCC/ReliabilityDistill` proves
  $E_{\mathrm D}\le E_{\mathrm C}$ by composing preparation and distillation.
  Together with the two explicit flagged protocols this yields
  $E_{\mathrm D}(\omega_p)=E_{\mathrm C}(\omega_p)=p$.
- **Icosahedral example (#31)** — `Entanglement/Icosahedral`: explicit
  axes $a_i, b_i$ over $\mathbb{Q}(\sqrt5)$ whose six product vectors
  $a_i\otimes b_i$ have Gram matrix $(6I-J)/5$;
  orthogonal projectors `icoP`, `icoQ` of ranks 4 and 5; `ico_isPPT_sigma`
  (PPT for every $\sigma_p$, $p\in[0,1]$); explicit 60-element rotation data
  over $\mathbb{Z}[\varphi]$ (the matrices $2U_g$; the rotations $U_g$ lie in $`\tfrac12\mathbb{Z}[\varphi]\subset\mathbb{Q}(\sqrt5)`$) closed under
  products and inverses, acting on the
  six axes up to signs, with order counts $1,15,20,24$ and traces $9,1,0,-1$;
  the group average equals the twirl (`icoTwirlLin_eq_twirl`) and is realized
  by an adaptive multi-round LOCC tree with Bell cap 0
  (`icoTwirl_implemented_by_LOCC`); every separable state has $P$-weight
  $\le 8/9$ (`separable_P_weight_le`), `sigmaZero_separable`,
  `sigma89_separable` (overlap $1/45$), hence
  `isSeparable_sigma_iff : QIT.IsSeparable (σ_p) ↔ p ≤ 8/9` for all
  $p\in[0,1]$. Unconditional; the optional remark on $\rho_t$ is not
  formalized.
- **Exact replacement (#28)** — `LOCC/SchmidtNumber` defines
  `schmidtNumber σ` as the least $D$ with `σ.matrix ∈ SchmidtClass D`
  (`schmidtNumber_spec`, `schmidtNumber_le_iff`, positive for states,
  identification with the pure-state decomposition definition
  `schmidtClass_iff_pureDecomposition`) and proves LOCC monotonicity
  `schmidtNumber_realization_applyState_le` and the Bell-pair bound
  `schmidtNumber_bipartiteProd_bellResource_le`. `LOCC/ExactReplacement`
  proves the replacement statement
  `effectiveChannel_map_eq_trace_smul_of_protocolError_eq_zero`; the lower
  bound `schmidtNumber_tensorPowerBipartite_le_two_pow_of_protocolError_eq_zero`;
  the compressed-teleportation achievability
  `exists_compressedTeleportationProtocol` (exact zero-error protocol for any
  `σ` with $SN(\sigma) \le 2^b$, from a pure-state decomposition with
  orthonormal Schmidt supports and an explicit Kraus decoder); and the exact
  budget `exactBellBudget_eq_ceilLog2_schmidtNumber` (least zero-error budget
  $= \lceil \log_2 SN(\rho^{\otimes n})\rceil$ when the support contains a
  product vector). `ExactReplacementBlock` proves the block-repetition inequality
  $b_n^{\mathrm{exact}} \ge n E_C(\rho)$. `ExactInfimum` proves a positive gap for each fixed $n$.
- **Product optimality (#29)**. `ProductGeneral` applies `eqFree_general`
  to the first marginal. The preparation protocol is followed by decoupling
  across the reordered cut with $h=\lceil n^{2/3}\rceil$.
- **Conversion to mixed targets (#30)** — `ConversionColumnProtocol` separates
  $q$ columns in $q-1$ calls. `MixedRepair` constructs the append operations
  and applies the prescribed repair tree. `ConversionCatalystReuse` proves
  $R_{\mathrm{mc}}\le R_{\mathrm m}$ for a distillable source, with correlations
  between old outputs and the catalyst allowed.
  [RepairOracleGeneral](../Decoupling/LOCC/RepairOracleGeneral.lean) proves
  $R=R_{\mathrm m}=R_{\mathrm c}=R_{\mathrm{mc}}$ for every target
  and every source with $E_D>0$. A second proof in
  [RepairReadoutGeneral](../Decoupling/LOCC/RepairReadoutGeneral.lean)
  implements sparse collective measurement on a fixed IID input, allowing
  coherence between measurement sectors. For reversible distillable
  sources the common rate is the ratio of preparation costs.
- **Continuity and attainment** — [CostGeneral](COST.md) proves
  $C_{\mathrm m}=E_{\mathrm C}$ at every state by combining the cost
  envelope with a low-rank approximation to a product of projections.
  It also proves continuity and attainment of the reliability minimum.
