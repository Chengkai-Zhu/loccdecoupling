# Continuity, attainment and physical repair

## Established for all finite bipartite states

[CostGeneral](../Decoupling/LOCC/CostGeneral.lean) proves continuity of the
operational entanglement cost, both in the extended nonnegative reals and
after conversion to real numbers. It has no input about Grover search,
state repair, regularity of the cost, or the existence of an optimizer.

* `marginalPreparationCost_eq_entanglementCost` proves $C_m(σ)=E_C(σ)$.
  [MixedEnvelope](../Decoupling/LOCC/MixedEnvelope.lean) identifies marginal
  cost with the neighborhood liminf of joint cost. Lower semicontinuity
  gives equality also for singular entangled states.
* `reliabilityMinimum_general` and `reliabilityFeasibleAttainment_general`
  give an optimizer on every relative-entropy sublevel set of nonnegative
  radius. These sets contain the reference state and are compact. The
  rate inequality uses the operational exponent $γ\ln 2$ when $γ$ is in bits.
* [CostReciprocal](../Decoupling/LOCC/CostReciprocal.lean) proves both
  reciprocal-rate identities and all four conversion rates from a Bell
  pair to any target. The extended-real inverse covers zero cost.
* [CostReciprocalReversible](../Decoupling/LOCC/CostReciprocalReversible.lean)
  proves equality of all four rates whenever $0<E_D(ρ)=E_C(ρ)$, for
  arbitrary $σ$. The proof uses distillation followed by joint preparation
  for the lower bound, and the marginal cost identity for the upper bound.
  [CostReciprocalBounds](../Decoupling/LOCC/CostReciprocalBounds.lean)
  identifies their common value as $E_C(ρ)/E_C(σ)$. More generally,

  $$
  \frac{E_D(ρ)}{E_C(σ)} ≤ R(ρ→σ) ≤ R_m(ρ→σ) ≤ \frac{E_C(ρ)}{E_C(σ)}.
  $$

  Only the last inequality requires that at least one of the two costs
  be nonzero. The rates use extended nonnegative reals with $0/0=0$.

## Lower semicontinuity

Fix a target $σ$ and write $S$ for its support projection. For a state
$χ$ orthogonal to $σ$, put $τ_p=(1-p)σ+pχ$. It suffices to find arbitrarily
small positive $p$ for which $E_C(σ)≤E_C(τ_p)+ε$. Indeed, the normalized
complement of $S$ provides a fixed noise direction when $S≠I$.
[SupportRepair](../Decoupling/LOCC/SupportRepair.lean) maps an entire
neighborhood of $σ$ to the selected noisy state at a cost tending to zero
with $p$. [CostLower](../Decoupling/LOCC/CostLower.lean) transfers the cost
bound to this neighborhood. At full rank, the direct mixing argument applies.

### One block

Choose an integer $L≥1$ first. The cost loss per original site will be
bounded by $(5+3D+E_C(σ))/L$, where $D=\lceil\log_2|A|\rceil$.
Choose a block size $B≥L$ by
[RepairFilterRank](../Decoupling/LOCC/RepairFilterRank.lean).
The projection $Q=S^{\otimes B}$ is approximated by $0≤R≤I$ with

$$
\lVert Q-R\rVert_\mathrm{op}≤8^{-L},\qquad
R=\sum_{i=1}^{2^e}A_i\otimes B_i,\qquad eL≤B.
$$

A squared Chebyshev polynomial in the number of failed support tests
equals one at zero and is uniformly small on $[1,B]$. At fixed $L$, its
degree is $O_L(\sqrt B)$. Counting products gives a sublinear logarithm
of the number of local product terms. Only after fixing $B$ choose
$p>0$ so that $q=1-(1-p)^B≤4^{-L}$. The grouped input is a mixture of
$σ^{\otimes B}$ with weight $1-q$ and a state supported in $I-Q$ with
weight $q$.

### Repeated blocks

Use $m=Lj$ independent blocks. For a binary string $x$, the ideal operator
$P_x$ uses either $Q$ or $I-Q$ at each block. Expand each factor as its
approximation plus the error and keep at most $j$ errors. The resulting
operator $T_x$ satisfies

$$
\lVert P_x-T_x\rVert_\mathrm{op}≤4^{-m},\qquad
\operatorname{OSR}(T_x)≤2^{(e+2)m+2dj},
$$

where $d=BD$ and OSR counts local product operators. These bounds hold
for every string. See [RepairRankWord](../Decoupling/LOCC/RepairRankWord.lean).

Lift a preparation of the whole input of Schmidt number at most $2^s$
to an approximate amplitude $v$ and an exact purification $u$. The slices
of $v$ have rank at most $2^s$. The error only needs to be small at a fixed
tolerance depending on $L$. The projections resolve the identity, so

$$
\sum_x\lVert P_x(u-v)\rVert_2^2=\lVert u-v\rVert_2^2 .
$$

For $m≥2$ the $2^m$ strings together lose at most $2^{-m}$ mass when
discarding probabilities at most $4^{-m}$. Every string with more than
$j$ failures is below this cutoff. [RepairSelect](../Decoupling/LOCC/RepairSelect.lean)
selects a remaining string with small error relative to the square root
of its probability. On this string, replacing $P_xv$ by $T_xv$ costs at
most another $2^{-m}$ in normalized amplitude.
[RepairPostselect](../Decoupling/LOCC/RepairPostselect.lean) obtains a
normalized low-rank witness for that conditional product state.

The chosen string contains at least $m-j$ good blocks. Discard its known
bad locations and use the finite approximation estimate from
[ReliabilityConvexEstimate](../Decoupling/LOCC/ReliabilityConvexEstimate.lean).
For grouped good and bad states $ρ,ξ$ and their mixture $μ$ this gives

$$
L E_C(ρ) ≤ L E_C(μ) + (e+4)L + 3d + E_C(ρ).
$$

[RepairCostBlock](../Decoupling/LOCC/RepairCostBlock.lean) proves this
inequality. [RepairFilterLimit](../Decoupling/LOCC/RepairFilterLimit.lean)
uses identical-copy additivity and $eL≤B$ to give the claimed per-site loss.
The proof takes a sufficiently large repetition length only after fixing
$L,B,p$ and the preparation tolerance. No uniform speed of convergence
in the target or in the protocol is used.

## Physical conversion for all targets

The branch selection proves existence of a low-rank decomposition.
A conversion protocol receives an unknown input and must handle its
measurement outcomes with a single physical tree and a fixed worst-case
Bell budget. [The oracle notes](ORACLE.md) describe the single-query
implementation and the exact known-count Grover circuit.

### The IID readout theorem

[RepairIID](../Decoupling/LOCC/RepairIID.lean) defines `GroverIIDReadout`.
This is the operational property motivated by
[Schmitt and Sutter, Lemma 3.1](https://arxiv.org/pdf/2610.35722#page=8),
which supplies a measurement step in their Lemma 2.1. The manuscript
cites Lemma 2.1 in `sm:lem:repair`.

Fix a projection $P$ and a Bell rate $g>0$. There must be a threshold
$δ>0$ such that for each $0<p<δ$ and each fixed $ω$ with
$\operatorname{Tr}[(I-P)ω]≤p$, one can choose $B_n=ng+o(n)$ and $ε_n→0$.
For any channels $F_x$ implementable with $k$ Bell pairs each, a single
LOCC channel using at most $B_n+k$ pairs must approximate

$$
\sum_x F_x(P_x ω^{\otimes n}P_x)
$$

on this input within $ε_n$ in trace norm. The product projections $P_x$
use $P$ or its complement at each site. The channel may depend on $ω$ and
the chosen continuations. The stronger worst-case guarantee in
[RepairSparse](../Decoupling/LOCC/RepairSparse.lean) is unnecessary.

[RepairIIDConversion](../Decoupling/LOCC/RepairIIDConversion.lean) derives
`schmittSutterNear_of_iidReadout` and then `mixedConversion_of_iidReadout`
for arbitrary targets and $E_D(ρ)>0$. The proof of their readout input,
`groverIIDReadout`, appears in
[RepairReadoutGeneral](../Decoupling/LOCC/RepairReadoutGeneral.lean).
It yields `mixedConversion_via_readout`. A second proof,
[`mixedConversion_general`](../Decoupling/LOCC/RepairOracleGeneral.lean),
repairs mixtures directly. Both proofs use the same exact single-search
circuit and the same reduction from orthogonal mixtures to nearby inputs.
Neither requires a readout or repair assumption from the caller.

### Why the search works for coherent inputs

1. **Localize the query.** [RepairReadoutRegion](../Decoupling/LOCC/RepairReadoutRegion.lean)
   routes a tuple of $B$ sites within the full $n$-site input. The address
   width depends on $B$. Alice uses a classical record of confirmed marks
   to cancel their signs. The search then sees only outstanding marks.
   [RepairReadoutQuerySearch](../Decoupling/LOCC/RepairReadoutQuerySearch.lean)
   verifies the selected position with a fresh one-site query. Even on a
   region with multiple outstanding marks, only true marks can be added.
2. **Recover good words.** A good word at level zero is a single unmarked
   site. A good word at level $i+1$ consists of $B_i$ rows, all but at most
   one good at level $i$. Read the rows recursively and then search each
   column. Each column now has at most one outstanding mark. The record is
   exact on the whole word. [RepairReadoutCascade](../Decoupling/LOCC/RepairReadoutCascade.lean)
   also permits overlapping end tiles because confirmed marks are retained.
3. **Control coherences.** For a matrix $Z=P_x Z P_y$, a continuation
   compatible with both words must give the common diagonal action if
   $x=y$. When $x≠y$, it suffices to test common action zero.
   [ReadoutPlan](../Decoupling/LOCC/RepairReadoutPlan.lean) preserves these
   tests under adaptive composition. Once the record is exact on good
   words, distinct good words have no common final record. Their cross
   terms therefore vanish. The result on the entire good subspace is the
   ideal continued measurement, including for superpositions.
4. **Pass to the input state.** For a fixed IID state, the diagonal
   probabilities of product projections factor even when $Pω≠ωP$.
   With $m_0=1$ and $m_{i+1}=B_i m_i$, the probability bound $q_i$
   for failure on one tile can be chosen recursively from $B_i^2 q_i^2$.
   For $t$ tiles the excluded weight is at most $δ_n=tq_i$ by the union
   bound. [RepairReadoutGentle](../Decoupling/LOCC/RepairReadoutGentle.lean)
   gives the full trace-norm estimate $2\sqrt{δ_n}+δ_n$.
5. **Fix the order of limits.** First choose the requested Bell rate $g>0$.
   [The schedule](../Decoupling/LOCC/RepairCascadeScheduleCost.lean)
   selects a sufficiently large initial size and a positive density threshold.
   The per-site costs at successive levels sum to at most $g/2$.
   For $n>0$ use the largest level with $m_i^2≤n$ and
   $t=\lfloor n/m_i\rfloor+1$ overlapping tiles. Then $tm_i≤2n$ and
   $tq_i→0$ as $n→∞$. [RepairReadoutCover](../Decoupling/LOCC/RepairReadoutCover.lean)
   pads the search budget to $\lceil gn\rceil$, adds the continuation
   budget separately and handles the empty input.
