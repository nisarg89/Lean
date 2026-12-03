# Proportional Cake and Burnt Cake Cutting With Linear Cuts and Near-Linear Evaluations

The manuscript reports AI-generated results under the supervision of Nisarg Shah. [Manuscript (PDF)](https://www.cs.toronto.edu/~nisarg/papers/cut-eval-tradeoff.pdf)

Import `CutEvalTradeoff.Certificate` for the five theorems on tradeoffs between cut queries and evaluation queries in the Robertson–Webb model. In a proportional division, each of the $n$ agents receives at least $1/n$ of her total value for ordinary cake, or at most $1/n$ of her total cost for burnt cake. All five theorems cover both problems. [Certificate](Certificate.lean) · [Theorem statements and definitions](Statements.lean)

| Theorem | Result |
| --- | --- |
| 1. Exact proportionality | For every fixed $δ>0$, a deterministic protocol returns a complete, connected, proportional division using $O(n)$ cuts and $O(n^{1+δ})$ evaluations. [Lean proof](Upper/Exact.lean) |
| 2. Approximate proportionality | For fixed $0<ε<1$, a deterministic protocol gives each agent a single interval or an empty piece and allocates the whole cake. It guarantees value at least $(1-ε)/n$ or cost at most $(1+ε)/n$ for normalized measures, using $O(n)$ cuts and $O(n\log n)$ evaluations. Every deterministic protocol achieving the same guarantee with complete divisions and $o(n\log n)$ cuts needs $Ω(n\log n)$ evaluations in the worst case, even with disconnected pieces. [Upper bounds](Upper/Approximate.lean) · [Lower bounds](Lower/Evaluation.lean) |
| 3. Similar measures | Given $K$ and the identities of the $n-b$ similar agents, one deterministic protocol per problem returns a complete proportional division. For fixed $K$ and $b=O(n/\log n)$, it uses $O(n)$ cuts and $O(n\log n\log\log n)$ evaluations. For $b=0$ and $K\leq 1+(\log n)^{-c}$ with fixed $c>0$, it uses $O(n)$ cuts and $O(n\log n)$ evaluations. [Lean proof](Similarity/Upper.lean) |
| 4. Lower bound for similar measures | For every $K>1$, a deterministic protocol that always returns a complete proportional division on $K$-similar profiles requires $Ω(n\log n)$ total queries in the worst case. The asymptotic constant and threshold are independent of $K$, and the protocol may use arbitrary output endpoints. [Lean proof](Lower/NearUniform.lean) |
| 5. Randomized protocols | On hungry measures, a randomized protocol always returns a complete, connected, proportional division. It uses $O(n)$ cuts on every execution and $O(n\log n)$ evaluations in expectation over its private draws. [Lean proof](Upper/Randomized.lean) |

Measures are $K$-similar if each agent measures every measurable piece at most $K$ times as highly as any other agent in the group. A measure is hungry if it assigns positive measure to every interval of positive length.

## Reusable models and external results formalized

**Robertson–Webb queries.** The model counts cuts and evaluations separately on each execution and defines the expected number of evaluations for randomized protocols. Agents may resolve tied cuts by a measurable rule that depends on earlier queries and replies. [Query counts](../../Library/FairDivision/Cake/Protocol/QueryCounts.lean) · [Cake-cutting model](../../Library/FairDivision/Cake/README.md)

**Late–Early completion.** The Late–Early algorithm of Arndt, Im, Moseley, and Pruhs supplies a connected proportional completion using linearly many cuts and quadratically many evaluations. The certificate uses it as a deterministic fallback in the randomized protocol. [Lean formalization](../../Library/FairDivision/Cake/Algorithms/LateEarly.lean) · [Original paper](https://arxiv.org/abs/2606.07238v3)

**Cake-to-burnt-cake reduction.** The copies construction translates prefix queries on a virtual cake made of repeated copies into queries on the original burnt cake. It converts a connected proportional allocation back to a complete, connected division and preserves the two query budgets. [Copies construction](../../Library/FairDivision/Cake/Algorithms/Copies.lean) · [Protocol simulation](../../Library/FairDivision/Cake/Algorithms/CopiesReplay.lean)

**Randomized protocols.** The library implements measurable interval programs driven by a finite random tape and bounds the number of candidates that survive a random pivot in rank selection. [Measurable programs](../../Library/FairDivision/Cake/Protocol/MeasuredIntervalProgram.lean) · [Randomized rank selection](../../Library/FairDivision/Cake/Probability/RandomizedSelection.lean)

## Build and audit

With Git, Python 3, and elan installed, run this command from the repository root. It builds the certificate under Lean 4.35.0, compares the theorem statements and their interpreting definitions with the reference declarations, and checks all five theorems for transitive axioms. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. [Statement comparison](../../lean/ComparatorChallenges/CutEvalTradeoffRegression.json) · [Audit](CertificateAudit.lean) · [Expected endpoints](../../lean/verification/cut-eval-tradeoff-endpoints.json)

```sh
python3 lean/scripts/verify-paper.py CutEvalTradeoff
```

### Restore the compiled certificate

Check out the source revision accompanying the release and download `cut-eval-tradeoff-cache-lean-4.35.0-linux-x86_64.tar` and `SHA256SUMS` together. The archive is for Linux x86-64 and Lean 4.35.0. It requires the pinned Lake packages and their compiled prerequisites, including Mathlib. From `lean/`, run `lake exe cache get` to obtain the dependency cache if needed. [CutEvalTradeoff release](https://github.com/nisarg89/Lean/releases/tag/CutEvalTradeoff) · [Dependency pins](../../lean/lake-manifest.json)

Set `asset_dir` to the download directory and run the following commands from the repository root.

```sh
asset_dir=/absolute/path/to/downloads
(cd "$asset_dir" && sha256sum -c SHA256SUMS)
cd lean
cache_tmp=$(mktemp -d)
export LAKE_ARTIFACT_CACHE=true
export LAKE_CACHE_DIR="$cache_tmp/cache"
mkdir "$cache_tmp/stage"
tar -xf "$asset_dir/cut-eval-tradeoff-cache-lean-4.35.0-linux-x86_64.tar" -C "$cache_tmp/stage"
lake cache unstage "$cache_tmp/stage"
python3 scripts/verify-paper.py CutEvalTradeoff --no-build
```
