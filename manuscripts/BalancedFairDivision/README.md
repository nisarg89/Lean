# Balanced Fair Division

Lean 4 formalization of

- *Balanced Fair Division* by Benjamin Cookson, Jakob de Raaij, Max Dupré la Tour, and Nisarg Shah. [Lean certificate](../BalancedFairDivision/Certificate.lean)
- Its AI-generated addendum, with human supervision by the same four authors. [Lean certificate](../BalancedFairDivision/Addendum/Certificate.lean)

For $n\ge1$ agents and $m$ items, write $q=\lceil m/n\rceil$. A **balanced** allocation gives each agent either $\lfloor m/n\rfloor$ or $q$ items. **EF[$k$,$k$]** means that in each pairwise envy comparison one may remove up to $k$ items from each bundle. The agent making the comparison evaluates both remaining bundles. Item valuations may be arbitrary real-valued set functions. [Definitions](../../Library/FairDivision/Definitions.lean)

## Manuscript

| Manuscript result | What Lean proves | Lean source |
| --- | --- | --- |
| **Main results** | | |
| Identical valuations | A balanced EF[1,1] allocation exists for every positive number of agents and every item count. | [Existence theorems](../BalancedFairDivision/MainTheorems.lean) |
| Heterogeneous valuations | A balanced EF[1,1] allocation exists for every prime-power number of agents and every item count. | [Existence theorems](../BalancedFairDivision/MainTheorems.lean) |
| **Applications** | | |
| Size-preserving swaps | For $t\ge1$ and equal bundle size $q\le2t$, every equal-size allocation is $t$-swap envy-free. For $q>2t$ and all sufficiently large $n$, a common valuation can rule out $t$-swap envy-freeness for every equal-size allocation. | [Sharp swap threshold](../BalancedFairDivision/SwapThreshold.lean) |
| Bounded value spread | If adding an item changes a set function by at most $L$, a balanced partition has value spread at most $2L$, or $L$ when the function is monotone. Both bounds are sharp. | [Partition](../BalancedFairDivision/Applications/NonlinearDiscrepancy.lean) · [Sharpness](../BalancedFairDivision/Applications/DiscrepancySharpness.lean) |
| Induced graph densities | For every graph order $N$ and every $2\le k\le N$, every graph admits a balanced partition into $k$ parts whose induced-density spread is at most the stated bound, with a sharp example for each $N,k$. | [Partition](../BalancedFairDivision/Applications/DensityExistence.lean) · [Sharpness](../BalancedFairDivision/Applications/DensitySharpness.lean) |
| Equal graph parameters | When deleting a vertex lowers an integer graph parameter by at most one and never increases it, every $N$-vertex graph contains $k$ disjoint induced subgraphs of order $\lfloor N/k\rfloor-1$ with equal parameter values, for $1\le k\le N/2$. This includes clique, independence, and chromatic numbers. | [General theorem](../BalancedFairDivision/Applications/EqualParameters.lean) · [Graph parameters](../BalancedFairDivision/Applications/EqualParametersGraphs.lean) |

## Addendum

For ordered items, an interval consists of consecutive items. For cake, balance means each agent receives length $1/n$, and $\varepsilon$-balance means the longest and shortest shares differ in length by at most $\varepsilon$. Cake pieces are identified up to sets of length zero. EF without deletion means exact envy-freeness.

| Addendum result | What Lean proves | Lean source |
| --- | --- | --- |
| Cake with identical valuations | For every $n$, a common valuation continuous in the interval endpoints admits a balanced EF division with at most two intervals per agent. | [Cake existence](../BalancedFairDivision/Addendum/Headlines/CakeIdentical.lean) |
| Items with identical valuations | For every $n$, a common valuation admits a balanced two-interval EF[1,1] allocation. | [Identical valuations](../BalancedFairDivision/Addendum/Headlines/ItemsIdentical.lean) |
| Two intervals at prime powers | For every prime-power $n$, heterogeneous valuations admit a balanced two-interval EF[2,2] allocation. | [Two-interval theorem](../BalancedFairDivision/Addendum/Headlines/ItemsTwo.lean) |
| Three intervals at prime powers | For every prime-power $n$, heterogeneous valuations admit a balanced three-interval EF[1,1] allocation. | [Three-interval theorem](../BalancedFairDivision/Addendum/Headlines/ItemsThree.lean) |
| Two, three, or four agents | For $n\in\{2,3,4\}$ and every $m$, heterogeneous valuations admit a balanced two-interval EF[1,1] allocation. | [Small-agent theorem](../BalancedFairDivision/Addendum/Headlines/ItemsSmall.lean) |
| Nonadaptive item queries | The common-valuation and two prime-power item guarantees above each use at most $24n^2q^3$ value queries per valuation oracle. All requests are fixed before the answers arrive. | [Joint query bound](../BalancedFairDivision/Addendum/Headlines/QueryUpperComplete.lean) |
| Adaptive two-agent protocol | A deterministic protocol finds a balanced two-interval EF[1,1] allocation using $O(\log(q+1))$ queries in total and polynomial additional work. | [Query count](../BalancedFairDivision/Addendum/Headlines/TwoAgent.lean) · [Additional work](../BalancedFairDivision/Addendum/TwoAgentRuntime.lean) |
| Common-valuation query lower bound | For $n\ge2$ and $m>n$, balanced EF[1,1] requires $\Omega(n\log q)$ queries, even for randomized algorithms under worst-case expected query cost. | [Common lower bound](../BalancedFairDivision/Addendum/Headlines/CommonLower.lean) |
| Heterogeneous query lower bounds | For $n\ge2$, $m=nq$, and $1\le k<q$, balanced EF[$k$,$k$] requires $\Omega(n^2(1-k/q)+n\log(q/k))$ deterministic queries in total. For $k=1$, randomized algorithms require $\Omega(n^2+n\log q)$ worst-case expected queries. | [Deterministic and randomized bounds](../BalancedFairDivision/Addendum/Headlines/HeterogeneousLower.lean) |
| Cake query upper bound | For a common nonatomic probability valuation and $\varepsilon>0$, $O(n+1/\varepsilon)$ deterministic Robertson–Webb queries suffice for a complete, $\varepsilon$-balanced, two-interval EF division. | [Query-counted upper bound](../BalancedFairDivision/Addendum/Headlines/CakeQueryUpperQueries.lean) |
| Cake query impossibility | With 16 heterogeneous nonatomic probability valuations and $0<\varepsilon<1/16$, no deterministic Robertson–Webb protocol that always terminates can guarantee a complete, $\varepsilon$-balanced, two-interval EF division. | [Impossibility theorem](../BalancedFairDivision/Addendum/Headlines/CakeQueryLower.lean) |

Both randomized lower bounds allow adaptive queries and require success probability at least $2/3$ on every instance. The lower bounds already hold on normalized monotone item valuations. The two-agent running-time bound counts operations on item indices and exact value comparisons.

The allocation models, query protocols, and prime-power favorite-matching theorem can be imported independently. [Shared fair-division library](../../Library/FairDivision/README.md)

## Build and audit

With Git, Python 3, and [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. The project pins [Lean 4.35.0](../../lean/lean-toolchain) and its [dependencies](../../lean/lake-manifest.json).

```sh
python3 lean/scripts/verify-paper.py BF
python3 lean/scripts/verify-paper.py BFAddendum
```

The manuscript and addendum have independent certificate entry points. The manuscript audit checks its original 47 declarations. The addendum audit checks 23 declarations covering its eleven headline theorems, their individual clauses, and the witnesses needed for the query upper bounds. The permitted transitive axioms for both audits are `propext`, `Classical.choice`, and `Quot.sound`. [Manuscript audit](../BalancedFairDivision/CertificateAudit.lean) · [Addendum audit](../BalancedFairDivision/Addendum/CertificateAudit.lean)

## Restore the compiled proofs

For Linux x86-64 with Lean 4.35.0, check out the source revision attached to the [manuscript and addendum release](https://github.com/nisarg89/Lean/releases/tag/balanced-fair-division-addendum-20261202). Download its three Lake cache archives and `SHA256SUMS` into one directory. The restore requires compiled artifacts for the nine Git packages in the dependency lock, including Mathlib, and for the vendored topology package. From a fresh checkout, run the following from `lean/` to fetch the pinned Mathlib cache and build the vendored topology library.

```sh
lake exe cache get
lake build @dkgm_topology_source/RequestProject
```

The [earlier manuscript release](https://github.com/nisarg89/Lean/releases/tag/balanced-fair-division-932c28c) provides the cache for that earlier source revision.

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
for package in fairdivision balanced-fair-division balanced-fair-division-addendum; do
  mkdir "$bf_cache_tmp/$package"
  tar -xf "$asset_dir/$package-cache-lean-4.35.0.tar" -C "$bf_cache_tmp/$package"
  lake cache unstage "$bf_cache_tmp/$package"
done
lake --no-cache --rehash --no-build build +FairDivision.BF.Certificate +BalancedFairDivision.Addendum.Certificate
python3 scripts/verify-paper.py BF --skip-cache
python3 scripts/verify-paper.py BFAddendum --skip-cache
)
```

The `--no-build` check confirms Lake can use the restored certificates without recompiling them. For an independent source build, use the build-and-audit commands in a fresh checkout.

Original code is licensed under [Apache-2.0](../../LICENSE). See the [third-party credits](../../THIRD_PARTY.md) for reused libraries and proofs.
