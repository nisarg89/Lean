# Balanced Fair Division

Lean 4 formalization of

- [Balanced Fair Division](https://www.cs.toronto.edu/~nisarg/papers/balanced-ef1.pdf) by Benjamin Cookson, Jakob de Raaij, Max Dupré la Tour, and Nisarg Shah. [Lean certificate](../BalancedFairDivision/Certificate.lean)
- [Its AI-written addendum](https://www.cs.toronto.edu/~nisarg/papers/balanced-ef1-addendum.pdf), prepared under the human supervision of the same four authors. [Lean certificate](../BalancedFairDivision/Addendum/Certificate.lean)

## Results formalized

**Model.** For $n\ge1$ agents and $m$ items, write $q=\lceil m/n\rceil$. A **balanced** allocation gives each agent either $\lfloor m/n\rfloor$ or $q$ items. **EF[$k$,$k$]** means that in each pairwise envy comparison one may remove up to $k$ items from each bundle. The agent making the comparison evaluates both remaining bundles. Item valuations may be arbitrary real-valued set functions. [Definitions](../../Library/FairDivision/Definitions.lean)

### Manuscript results

| Result | Statement | Lean source |
| --- | --- | --- |
| Theorem 1 | A balanced EF[1,1] allocation exists for identical valuations when the number of agents is a prime power, for every item count. | [Existence theorems](../BalancedFairDivision/MainTheorems.lean) |
| Theorem 2 | For every positive number of agents with identical valuations and every item count, a balanced EF[1,1] allocation exists. | [Existence theorems](../BalancedFairDivision/MainTheorems.lean) |
| Theorem 3 | For every prime-power number of agents with heterogeneous valuations and every item count, a balanced EF[1,1] allocation exists. | [Existence theorems](../BalancedFairDivision/MainTheorems.lean) |
| Theorem 4 | For $t\ge1$ and equal bundle size $q\le2t$, every equal-size allocation is $t$-swap envy-free. For $q>2t$ and all sufficiently large $n$, a common valuation can rule out $t$-swap envy-freeness for every equal-size allocation. | [Sharp swap threshold](../BalancedFairDivision/Applications/Swap/SwapThreshold.lean) |
| Corollary 1 | If adding an item changes a set function by at most $L$, a balanced partition has value spread at most $2L$, or $L$ when the function is monotone. Both bounds are sharp. | [Partition](../BalancedFairDivision/Applications/NonlinearDiscrepancy.lean) · [Sharpness](../BalancedFairDivision/Applications/DiscrepancySharpness.lean) |
| Theorem 5 | When deleting a vertex lowers an integer graph parameter by at most one and never increases it, every $N$-vertex graph contains $k$ disjoint induced subgraphs of order $\lfloor N/k\rfloor-1$ with equal parameter values, for $1\le k\le N/2$. This includes clique, independence, and chromatic numbers. | [General theorem](../BalancedFairDivision/Applications/EqualParameters.lean) · [Graph parameters](../BalancedFairDivision/Applications/EqualParametersGraphs.lean) |
| Theorem 6 | For every graph order $N$ and every $2\le k\le N$, every graph admits a balanced partition into $k$ parts whose induced-density spread is at most the stated bound, with a sharp example for each $N,k$. | [Partition](../BalancedFairDivision/Applications/DensityExistence.lean) · [Sharpness](../BalancedFairDivision/Applications/DensitySharpness.lean) |

### Addendum results

For ordered items, an interval consists of consecutive items. For cake, balance means each agent receives length $1/n$, and $\varepsilon$-balance means the longest and shortest shares differ in length by at most $\varepsilon$. Cake pieces are identified up to sets of length zero. EF without deletion means exact envy-freeness. [Ordered bundles](../../Library/FairDivision/Finite/OrderedBundles.lean) · [Cake definitions](../../Library/FairDivision/Cake.lean)

| Result | Statement | Lean source |
| --- | --- | --- |
| Theorem 1 | For every $n$, a common valuation continuous in the interval endpoints admits a balanced EF cake division with at most two intervals per agent. | [Cake existence](../BalancedFairDivision/Addendum/Headlines/CakeIdentical.lean) |
| Theorem 2 | For every $n$, a common valuation on ordered items admits a balanced two-interval EF[1,1] allocation. | [Identical valuations](../BalancedFairDivision/Addendum/Headlines/ItemsIdentical.lean) |
| Theorem 3 | For every prime-power $n$, heterogeneous valuations admit a balanced two-interval EF[2,2] allocation. | [Two-interval theorem](../BalancedFairDivision/Addendum/Headlines/ItemsTwo.lean) |
| Theorem 4 | For every prime-power $n$, heterogeneous valuations admit a balanced three-interval EF[1,1] allocation. | [Three-interval theorem](../BalancedFairDivision/Addendum/Headlines/ItemsThree.lean) |
| Theorem 5 | For $n\in\{2,3,4\}$ and every $m$, heterogeneous valuations admit a balanced two-interval EF[1,1] allocation. | [Small-agent theorem](../BalancedFairDivision/Addendum/Headlines/ItemsSmall.lean) |
| Theorem 6 | The common-valuation and two prime-power item guarantees above each use at most $24n^2q^3$ value queries per valuation oracle. All requests are fixed before the answers arrive. | [Joint query bound](../BalancedFairDivision/Addendum/Headlines/QueryUpperComplete.lean) |
| Theorem 7 | For two agents, a deterministic protocol finds a balanced two-interval EF[1,1] allocation using $O(\log(q+1))$ queries in total and polynomial additional work. | [Query count](../BalancedFairDivision/Addendum/Headlines/TwoAgent.lean) · [Additional work](../BalancedFairDivision/Addendum/TwoAgentRuntime.lean) |
| Theorem 8 | For $n\ge2$ and $m>n$ with a common valuation, balanced EF[1,1] requires $\Omega(n\log q)$ queries, even for randomized algorithms under worst-case expected query cost. | [Common lower bound](../BalancedFairDivision/Addendum/Headlines/CommonLower.lean) |
| Theorem 9 | For $n\ge2$, $m=nq$, and $1\le k<q$ with heterogeneous valuations, balanced EF[$k$,$k$] requires $\Omega(n^2(1-k/q)+n\log(q/k))$ deterministic queries in total. For $k=1$, randomized algorithms require $\Omega(n^2+n\log q)$ worst-case expected queries. | [Deterministic and randomized bounds](../BalancedFairDivision/Addendum/Headlines/HeterogeneousLower.lean) |
| Theorem 10 | For a common nonatomic probability valuation and $\varepsilon>0$, $O(n+1/\varepsilon)$ deterministic Robertson–Webb queries suffice for a complete, $\varepsilon$-balanced, two-interval EF division. | [Query-counted upper bound](../BalancedFairDivision/Addendum/Headlines/CakeQueryUpperQueries.lean) |
| Theorem 11 | With 16 heterogeneous nonatomic probability valuations and $0<\varepsilon<1/16$, no deterministic Robertson–Webb protocol that always terminates can guarantee a complete, $\varepsilon$-balanced, two-interval EF division. | [Impossibility theorem](../BalancedFairDivision/Addendum/Headlines/CakeQueryLower.lean) |

Both randomized lower bounds allow adaptive queries and require success probability at least $2/3$ on every instance. The lower bounds already hold on normalized monotone item valuations. The two-agent running-time bound counts operations on item indices and exact value comparisons.

## Reusable models and external results formalized

**Cake-cutting model.** The Robertson–Webb model represents an agent's valuation by a finite atomless measure on the unit interval. It defines evaluation and cut queries, proves that every feasible cut has a truthful answer, and allows the choice among truthful answers to depend on the history. The balanced-division query results use probability valuations. For these proofs the library also supports deterministic protocols that can ask an infeasible cut and receive a distinguished reply. [Shared cake model](../../Library/FairDivision/Cake.lean) · [Interval measures and cuts](../../Library/FairDivision/Cake/Geometry/MeasureIntervals.lean) · [Deterministic protocols](../../Library/FairDivision/Cake/RobertsonWebb.lean)

**Canonical cake-cutting protocols.** The shared Even–Paz protocol returns a connected proportional division for $n$ agents using at most $2n\lceil\log_2 n\rceil$ evaluation and cut queries. For ordinary cake each agent receives at least $1/n$ of her own total value. For burnt cake she incurs at most $1/n$ of her own total cost. The proof works for every legal choice of cut replies, including when an agent values the entire cake at zero. This implementation comes from the companion formalization of *Proportional Cake Cutting in Linear Expected Queries*. [Even–Paz algorithm and bound](../../Library/FairDivision/Cake/Algorithms/EvenPaz.lean) · [Protocol correctness](../../Library/FairDivision/Cake/Algorithms/EvenPazController.lean)

**Constrained necklace splitting.** Lean proves the case of Jojić, Panina, and Živaljević’s Theorem 6.14 used by the addendum, with length as the single measure. For a prime-power number of agents, closed favorite sets that cover the configuration space and respect relabeling admit an equal-length division assigning everyone a favorite. Each share has at most two intervals and the division uses at most $2n-2$ cuts. The library also proves the version for continuous equivariant scores on equal-length configurations. [Lean statement and proof](../../Library/FairDivision/Topology/ConstrainedNecklace/FavoriteMatching.lean) · [JPZ, Theorem 6.14](https://arxiv.org/pdf/1907.09740#page=20)

**Indivisible items and rounding.** The library defines ordered bundles and two-sided deletion fairness EF[$k$,$k$], including explicit witnesses for the deletions. It also rounds balanced fractional allocations subject to inclusion and exclusion constraints and gives conditions under which a family of finite matroids admits a partition into independent sets. [Ordered bundles](../../Library/FairDivision/Finite/OrderedBundles.lean) · [Deletion witnesses](../../Library/FairDivision/Finite/DeletionFairness.lean) · [Fractional rounding](../../Library/FairDivision/Finite/AdmissibleRoundingFlow.lean) · [Matroid partition rounding](../../Library/FairDivision/Matroid/PartitionRounding.lean)

**Equivariant topology.** The library proves connectivity from shellings of chessboard complexes and constructs equivariant maps from compatible local extensions. It also gives zero theorems for prime-power group actions and for a specified action on the three-torus. These theorems can be imported without the allocation proofs that use them. [Chessboard shellings](../../Library/FairDivision/Topology/Chessboard/ShellingTopology.lean) · [Equivariant carrier theorem](../../Library/FairDivision/Topology/EquivariantCarrier.lean) · [Prime-power obstruction](../../Library/FairDivision/Topology/Volovikov/PrimePowerConnectedObstruction.lean) · [Three-torus theorem](../../Library/FairDivision/Topology/ThreeTorusObstruction.lean)

The [shared fair-division library guide](../../Library/FairDivision/README.md) lists further modules and build instructions.

## Build and audit

With Git, Python 3, and [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. The project pins [Lean 4.35.0](../../lean/lean-toolchain) and its [dependencies](../../lean/lake-manifest.json).

```sh
python3 lean/scripts/verify-paper.py BF
python3 lean/scripts/verify-paper.py BFAddendum
```

The manuscript and addendum have independent certificate entry points. The manuscript audit checks its original 47 declarations. The addendum audit checks 23 declarations covering its eleven headline theorems, their individual clauses, and the witnesses needed for the query upper bounds. The permitted transitive axioms for both audits are `propext`, `Classical.choice`, and `Quot.sound`. [Manuscript audit](../BalancedFairDivision/CertificateAudit.lean) · [Addendum audit](../BalancedFairDivision/Addendum/CertificateAudit.lean)

## Restore the compiled proofs

For Linux x86-64 with Lean 4.35.0, check out the source revision attached to the [manuscript and addendum release](https://github.com/nisarg89/Lean/releases/tag/balanced-fair-division-layout-20261202). Download the four Lake cache archives and `SHA256SUMS` into one directory. They contain the pinned vendored topology library, shared fair-division library, original manuscript, and addendum. From `lean/` in a fresh checkout, fetch the cache for Mathlib and the other pinned Git dependencies.

```sh
lake exe cache get
```

From the repository root, set `asset_dir` to the download directory. Verify the checksums before importing the compiled proofs.

```sh
(
set -eu
asset_dir=/absolute/path/to/downloads
(cd "$asset_dir" && sha256sum -c SHA256SUMS)
cd lean
bf_cache_tmp=$(mktemp -d)
export LAKE_ARTIFACT_CACHE=true
export LAKE_CACHE_DIR="$bf_cache_tmp/cache"
mkdir "$bf_cache_tmp/topology"
tar -xf "$asset_dir/dkgm-topology-source-cache-lean-4.35.0.tar" -C "$bf_cache_tmp/topology"
lake cache unstage "$bf_cache_tmp/topology" dkgm_topology_source
for package in fairdivision balanced-fair-division balanced-fair-division-addendum; do
  mkdir "$bf_cache_tmp/$package"
  tar -xf "$asset_dir/$package-cache-lean-4.35.0.tar" -C "$bf_cache_tmp/$package"
  lake cache unstage "$bf_cache_tmp/$package"
done
lake --no-cache --rehash --no-build build @dkgm_topology_source/RequestProject \
  +FairDivision +FairDivision.BF.Certificate +BalancedFairDivision.Addendum.Certificate
python3 scripts/verify-paper.py BF --skip-cache
python3 scripts/verify-paper.py BFAddendum --skip-cache
)
```

The `--no-build` check confirms Lake can use the restored certificates without recompiling them. For an independent source build, use the build-and-audit commands in a fresh checkout.

Original code is licensed under [Apache-2.0](../../LICENSE). See the [third-party credits](../../THIRD_PARTY.md) for reused libraries and proofs.
