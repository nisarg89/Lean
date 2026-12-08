# Proportional Cake Cutting in Linear Expected Queries

Lean 4 formalization of

- [Proportional Cake Cutting in Linear Expected Queries](https://www.cs.toronto.edu/~nisarg/papers/randomized-proportional-cake.pdf) written by GPT-6.2 Astra under the human supervision of Nisarg Shah. [Lean certificate](Certificate.lean)

## Results formalized

**Model.** In the Robertson–Webb model, each evaluation or cut costs one query. Randomized bounds take the expectation over the protocol's private draws and the worst case over profiles and measurable, history-dependent choices of truthful cut replies. [Definitions and theorem statements](SharpBoundsModel.lean)

| Result | Statement | Lean source |
| --- | --- | --- |
| Theorem 1 | For ordinary cake, the optimal expected query count is `Θ(n)`. The protocol always allocates the whole cake in `O(n)` intervals and gives each agent at least her proportional share. | [Lean proof](Upper/LinearUpper.lean) |
| Theorem 2 | For burnt cake, the optimal expected query count is `Θ(n)`. The protocol always allocates the whole cake in `O(n)` intervals and gives each agent at most her proportional share of the cost. | [Lean proof](Upper/LinearUpper.lean) |
| Theorem 3 | For either problem, the optimal expected query count for a complete proportional division with at most one interval per agent is `Θ(n log n)`. | [Lean proof](SharpBounds.lean) |
| Theorem 4 | For either problem, the optimal worst-case query count is `Θ(n log n)`, including when pieces can be disconnected and use arbitrary endpoints. | [Lean proof](SharpBounds.lean) |

## Reusable models and external results formalized

**Cake-cutting model.** Import `FairDivision.Cake` for the Robertson–Webb model with finite nonatomic valuations, evaluation and cut queries, truthful cut replies, and expected query cost. The model defines completeness, connectedness, and proportionality for both ordinary and burnt cake. [Model](../../Library/FairDivision/Cake/Model.lean) · [Shared library guide](../../Library/FairDivision/Cake/README.md)

**Canonical cake-cutting protocols.** The Even–Paz divide-and-conquer protocol and its burnt-cake variant each return a complete, connected, proportional division in `O(n log n)` queries. The guarantee holds for every legal choice among tied cut replies. [Protocol and proof](../../Library/FairDivision/Cake/Algorithms/EvenPazController.lean)

**Weighted division and mixing.** One protocol divides an interval among agents with specified shares. Another combines two interval partitions and gives each agent at least the weighted average of her two values for ordinary cake, or at most the weighted average of her two costs for burnt cake. [Weighted division](../../Library/FairDivision/Cake/Algorithms/WeightedMany.lean) · [Mixing](../../Library/FairDivision/Cake/Algorithms/Combine.lean)

**Randomized protocol analysis.** The library proves that unused random draws remain independent after an observed prefix and bounds expected query cost for adaptive retries. [Random draws](../../Library/FairDivision/Cake/Protocol/FreshTape.lean) · [Retry costs](../../Library/FairDivision/Cake/Probability/RetryCost.lean)

## Build and audit

With Git, Python 3, and elan installed, run the following from the repository root. It builds the pinned sources and checks the transitive axioms of all four theorems and five supporting results. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. [Audit](CertificateAudit.lean)

```sh
python3 lean/scripts/verify-paper.py RandomizedProportionalCake
```

## Restore the compiled proofs

The compiled cache is for Linux x86-64 and Lean 4.35.0. Check out the source revision accompanying the release and download `randomized-proportional-cake-cache-lean-4.35.0-linux-x86_64.tar` and `SHA256SUMS` together. The restore requires the pinned Lake packages and their compiled artifacts under `lean/.lake/packages/`. [RandomizedProportionalCake release](https://github.com/nisarg89/Lean/releases/tag/RandomizedProportionalCake) · [Dependency pins](../../lean/lake-manifest.json)

From the repository root, set `asset_dir` to the absolute download directory and run the following commands.

```sh
asset_dir=/absolute/path/to/downloads
(cd "$asset_dir" && sha256sum -c SHA256SUMS)
cd lean
rpc_cache_tmp=$(mktemp -d)
export LAKE_ARTIFACT_CACHE=true
export LAKE_CACHE_DIR="$rpc_cache_tmp/cache"
mkdir "$rpc_cache_tmp/stage"
tar -xf "$asset_dir/randomized-proportional-cake-cache-lean-4.35.0-linux-x86_64.tar" -C "$rpc_cache_tmp/stage"
lake cache unstage "$rpc_cache_tmp/stage"
lake --no-cache --rehash --no-build build +FairDivision.Cake +RandomizedProportionalCake.Certificate
python3 scripts/verify-paper.py RandomizedProportionalCake --skip-cache
```
