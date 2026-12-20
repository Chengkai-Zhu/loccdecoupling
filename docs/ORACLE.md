# LOCC repair and measurement

## Direct repair of orthogonal mixtures

The general repair and conversion proofs are complete in
[`RepairOracleGeneral`](../Decoupling/LOCC/RepairOracleGeneral.lean).
[`RepairOracleFinite`](../Decoupling/LOCC/RepairOracleFinite.lean) gives
a uniform finite-length certificate for orthogonal mixtures.

| Public theorem | Guarantee |
|---|---|
| `oracleRepair_orthogonal ρ σ ho g hg` | For ρσ = 0 and g > 0, one δ > 0 works for every fixed 0 ≤ p ≤ δ. The mixture (1−p)ρ+pσ admits equal-length repair to ρ with Bell slope g and vanishing full trace-norm error. |
| `mixedRayRepair_orthogonal ρ σ ho` | The mixing weight and Bell price can be made simultaneously small along every orthogonal direction. |
| `schmittSutterNear_general σ` | The fixed-length Schmitt–Sutter guarantee holds for every finite-dimensional target, including all singular entangled targets. The radius may depend on σ and the requested price. |
| `mixedRepairNear_general σ` | The equal-length version holds with the uniform input estimate in MixedRepair. |
| `mixedConversion_general ρ σ hED` | The joint, marginal, catalytic and catalytic-marginal rates agree for every target if the source has positive distillable entanglement. |

### Integrated modules

All names are relative to `Decoupling.LOCC`. Each of the 16 modules has a
corresponding `Examples` module.

| Proof component | Modules |
|---|---|
| Error words and stochastic single-search action | `RepairOracleCollision`, `RepairOracleLaw`, `RepairOracleColumn` |
| Local register layouts and parallel channels | `RepairOracleGridLayout`, `RepairOracleGridParallel`, `RepairOracleGrid` |
| Propagation of the whole-block failure bound | `RepairOracleEnsemble`, `RepairOracleBlock`, `RepairOracleLayer` |
| Summable per-site prices and arbitrary lengths | `RepairOracleTail`, `RepairOracleTailIndex`, `RepairOracleTile`, `RepairOracleTileCost`, `RepairOracleIteration` |
| Final conclusions | `RepairOracleGeneral`, `RepairOracleFinite` |

Each module and example passed the shared Lean slot with default heartbeats.
A single further invocation imported all 32 modules together with
`CostGeneral`, `RepairSparseConversion` and `RepairIIDConversion`, checking
85 public declarations in the new modules. All axiom sets were contained
in `propext`, `Classical.choice` and `Quot.sound`. The general examples
unfold the quantifiers of SchmittSutterNear and the four rate equalities.

### Why growing error counts are covered

1. `OracleLaw` describes a finite mixture of words, with a bound on the
   probability of any error in the whole word. Labels may repeat. Even
   outside the single-error promise, `oracleColumn` proves that the
   physical channel outputs another mixture of words.
2. Take B independent copies of the current q-site block as rows.
   Apply one search-and-replace channel to each column. Any surviving
   error requires at least two bad rows. The pair union bound gives
   P′ ≤ B²P², even with correlations inside each row. The Bell cap is
   Bk + qK(B) when the previous block costs k and one column costs K(B).
3. Take Bⱼ = 2^(L+j), Q₀ = 1, Qⱼ₊₁ = QⱼBⱼ. The normalized layer price
   K(B)/B is at most C/B^(1/4). Choose L ≥ 1 so that the sum of all
   layer prices is below g. Then allow any fixed density
   p ≤ 1/(32 B₀⁴), independently of the length. The recursion from
   P₀ = p satisfies Qⱼ₊₁² Pⱼ ≤ 2^(−j−1).
4. For every M > 0 use the largest j with Qⱼ² ≤ M. Repeat the block on
   complete groups of Qⱼ sites and replace the remainder exactly.
   `oracleRepair_finite` gives full trace-norm error ≤ 2^(−j) and cap
   `⌈g*M⌉₊ + repairTailQ L j * repairTeleportationCost a b`.
   Here j tends to infinity and Qⱼ/M tends to zero.
5. The support reduction `schmittSutterNear_of_orthogonal` handles
   arbitrary nearby inputs. For each target and η > 0 the resulting
   radius is fixed before choosing the input and the protocol sequence.

The guarantee is an averaged physical repair on the specified IID mixture.
For fixed positive p, the expected initial count pM grows linearly.
The argument does not assert correction of every adversarial pattern
of that weight, or nondestructive readout for arbitrary coherent inputs.
The separate [collective measurement proof](COST.md#the-iid-readout-theorem)
establishes `GroverIIDReadout` for arbitrary fixed IID inputs, including
coherent ones. The worst-case `GroverSparseReadout` property is unused.

---

## Integration list

Each name is relative to `Decoupling.LOCC`. Each module has a matching
`Examples` regression suite.

| Area | Modules |
|---|---|
| Orthogonal reduction | `MixedRay`, `MixedRayKernel` |
| Cost and attainment | `ReliabilityMinimum`, `ReliabilityLowerOperator`, `RepairPattern`, `RepairString` |
| Physical query | `RepairOracleIndex`, `RepairOracleMove`, `RepairOracleWiring`, `RepairOracleRoute`, `RepairOraclePhase`, `RepairOracleBudget`, `RepairOracle` |
| Action on invariant subspaces | `RepairOracleAction`, `RepairOracleSiteTensor`, `RepairOracleSign`, `RepairOracleCircuit`, `RepairOracleOutput` |
| Single search and correction | `RepairOraclePrepare`, `RepairOracleSearch`, `RepairOracleReadout`, `RepairOracleReplace`, `RepairOracleSingle` |

## Cost conclusions

[CostGeneral](../Decoupling/LOCC/CostGeneral.lean) proves `entanglementCost_continuous`,
`marginalPreparationCost_eq_entanglementCost` for every finite-dimensional
state, and `reliabilityMinimum_general` for every γ ≥ 0.
No Schmitt–Sutter hypothesis or explicit Winter modulus is needed.

- `repairPattern_complete` and `repairPattern_branch` prove resolution of
  the identity and the exact weighted branch state for orthogonal mixtures.
- `repairString_discard` is a free physical conversion retaining all good
  sites of a known pattern. `repairString_cost` gives the required lower
  bound, including zero good sites.
- `reliabilityMinimum_of_lsc` turns lower semicontinuity into attainment
  and the rate inequality. `ReliabilityLowerOperator` is independent
  auxiliary algebra for sums of product operators.

## Coherent query and single search

For n > 0 the address layout is
`(Option (Fin n) × TensorPower a n) × TensorPower b n`.
`repairOracle_realizable hn hP hi` implements the exact unitary channel
of `repairOracleMatrix hn P` for Hermitian P with P² = P. The address
is never measured during routing. Alice sends the address to Bob, who
returns it with the selected B register. Alice acts on the address and
pair, and the routing is reversed. The idle address is identity, while
`some i` applies 1−2P at site i only. See `repairOracleMatrix_none`,
`repairOracleMatrix_off`, `repairOracleMatrix_site`.

The hard budget `repairOracleBudget b n` is
2(⌈log₂(n+1)⌉ + ⌈log₂((n+1) dim B)⌉). Theorems
`repairOracleBudget_le` and `tendsto_repairOracleBudget_queries` give the
logarithmic upper bound and a vanishing per-site cost for O(√n) queries.

In the pattern convention P denotes the **good** projector. The phase
query therefore uses 1−P. `RepairGrover.Uses.physical h hn hp hi`
constructs one unitary M, independent of the unknown word, for a circuit
using q queries. Its Bell cap is q times the query budget. For every x,

```lean
∀ i j, oracleBlock M i j * repairPattern P x =
  F (repairMarked x) i j • repairPattern P x
```

`OracleAction.cross` describes off-diagonal terms. `Uses.initialize`
accepts any Hermitian input supported on the pattern. `repairOracle_search`
returns the marked amplitude and unchanged data for every word of the
prescribed positive weight t ≤ n. `oracleReadout` allows an arbitrary
common-budget continuation after reading Alice's address.

`repairOracle_single hn ρ hp hi hρ` integrates search, readout and local
routing with one fresh teleported copy of ρ. Assuming Pρ = ρ, the same
physical channel exactly repairs every product word with at most one
occurrence of any σ satisfying Pσ = 0. Its budget is
`iterations n 1 * repairOracleBudget b n + repairTeleportationCost a b`.
The empty case also spends the replacement budget.
